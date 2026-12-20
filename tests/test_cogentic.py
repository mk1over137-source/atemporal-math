"""Offline integrity and evidence boundaries for the public Cogentic snapshot."""

import hashlib
import io
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from mathatlas import cogentic as c
from mathatlas.proof_reader import render


class CogenticTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.enterContext(patch.object(c, "CACHE", Path(tmp.name).resolve()))
        self.http = self.enterContext(patch("http.client.HTTPSConnection"))
        self.data, self.files = c.load()
        self.pins = self.data["repositories"]
        self.rows = self.data["records"]
        self.key = self.rows["sample-compression"]["pdf"]
        self.body = b"simulated file"
        self.file = dict(
            self.files[self.key], bytes=len(self.body), sha256=hashlib.sha256(self.body).hexdigest()
        )

    def response(self, data, status=200):
        f = io.BytesIO(data)
        f.status = status
        self.http.return_value.getresponse.return_value = f

    def test_snapshot(self):
        src = {k: c.graph(k, r) for k, r in self.rows.items() if r["formal"]["status"] == "source"}
        self.assertEqual(set(src), {"three-torsion", "five-torsion", "erdos-hajnal"})
        self.assertEqual(sum(r["pages"] for r in self.rows.values()), 481)
        self.assertEqual(sum(len(r["outline"]) for r in self.rows.values()), 64)
        self.assertEqual(sum(g["counts"]["internal_imports"] for g in src.values()), 63328)
        self.assertEqual(sum(g["counts"]["modules"] for g in src.values()), 4837)
        for key, g in src.items():
            self.assertEqual(len(self.rows[key]["formal"]["libraries"]), 9)
            challenge = {t["module"] for t in g["targets"] if t["role"] == "challenge"}
            self.assertEqual({n for n, r in g["modules"].items() if r.get("markers")}, challenge)
        self.assertEqual(len(self.files), 69)
        self.assertEqual(len(self.data["bibliography_only"]), 3)
        self.http.assert_not_called()

    def test_guide(self):
        src = {k: c.graph(k, r) for k, r in self.rows.items() if r["formal"]["status"] == "source"}
        html = render(self.data, c.read(c.DATA / "references.json"), src)
        self.assertIn("<title>Atemporal Math · ", html)
        self.assertEqual(html.count("data:image/png;base64,"), 1)
        self.assertEqual(html.count("data:image/svg+xml;base64,"), 1)
        for key, r in self.rows.items():
            self.assertIn(f'id="{key}"', html)
            self.assertIn(r["pdf"] + "#page=", html)
        self.assertIn("Cl3SecondMoment.cl3_second_moment_upper", html)
        self.assertNotIn("<script", html)
        self.assertNotIn("https://", html)
        self.http.assert_not_called()

    def test_reader_distinguishes_sample_compression_editions(self):
        row = self.rows["sample-compression"]
        html = render(self.data, c.read(c.DATA / "references.json"), {}, prefix="offline/")
        article = html.split('<article id="sample-compression">')[1].split("</article>")[0]
        for field, label in (
            ("pdf", "arXiv edition"),
            ("alternate", "Google edition"),
            ("attribution", "Google edition attribution and terms"),
        ):
            self.assertIn(f'<a href="offline/{row[field]}">{label}</a>', article)
        self.assertIn(row["license"], article)
        self.assertIn(f'href="offline/{row["pdf"]}#page=', article)
        self.assertNotIn(row["alternate"] + "#page=", article)

    def test_reader_requires_pinned_alternate(self):
        read = c.read

        def edited(path):
            data = read(path)
            if path.name == "collection.json":
                data["records"]["sample-compression"]["alternate"] = "other.pdf"
            return data

        with patch.object(c, "read", side_effect=edited):
            with self.assertRaisesRegex(ValueError, "Missing alternate edition"):
                c.load()

    def test_reader_requires_all_downloads(self):
        path = c.local(self.key)
        path.parent.mkdir(parents=True)
        path.write_bytes(self.body)
        files = {**self.files, self.key: self.file}
        with (
            patch.object(c, "load", return_value=(self.data, files)),
            patch("sys.argv", ["cogentic", "reader"]),
        ):
            with self.assertRaisesRegex(SystemExit, "Missing or altered file"):
                c.main()
        self.assertFalse(c.local("index.html").exists())
        self.http.assert_not_called()

    def test_download(self):
        self.response(self.body)
        c.fetch(self.key, self.file, self.pins)
        c.fetch(self.key, self.file, self.pins)
        self.http.assert_called_once()
        headers = self.http.return_value.request.call_args.kwargs["headers"]
        self.assertTrue(headers["User-Agent"].startswith("atemporal-math/"))
        path = c.local(self.key)
        self.assertEqual(path.read_bytes(), self.body)
        path.write_bytes(b"x" * len(self.body))
        with self.assertRaises(ValueError):
            c.fetch(self.key, self.file, self.pins)
        self.http.assert_called_once()

    def test_reject_redirect_and_drift(self):
        for body, status in [
            (self.body, 302),
            (self.body + b"!", 200),
            (b"wrong", 200),
            (self.body[::-1], 200),
        ]:
            self.response(body, status)
            with self.assertRaises(ValueError):
                c.fetch(self.key, self.file, self.pins)
            self.assertFalse(c.local(self.key).exists())

    def test_reject_unpinned_and_unsafe(self):
        for key, file in [
            ("../bad", self.file),
            ("arxiv/2611.25011.pdf", self.file),
            (self.key, dict(self.file, url="https://example.org/file.pdf")),
        ]:
            with self.assertRaises(ValueError):
                c.fetch(key, file, self.pins)
        (c.CACHE / "arxiv").symlink_to(c.CACHE.parent, target_is_directory=True)
        with self.assertRaises(ValueError):
            c.fetch(self.key, self.file, self.pins)
        self.http.assert_not_called()
