"""Offline checks for public source discovery and download integrity."""

import hashlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import sources


class SourceTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.enterContext(patch.object(sources, "CACHE", self.root / "cache"))
        self.connection = self.enterContext(patch("http.client.HTTPSConnection"))
        self.entries = sources.load(sources.MANIFEST)
        self.data = b"simulated archive"
        self.row = dict(
            self.entries["rh"],
            bytes=len(self.data),
            sha256=hashlib.sha256(self.data).hexdigest(),
        )

    def respond(self, data, status=200):
        response = io.BytesIO(data)
        response.status = status
        self.connection.return_value.getresponse.return_value = response

    def prepare_supplement(self):
        path = self.root / "2026-12-20" / "manifest.json"
        path.parent.mkdir()
        self.enterContext(patch.object(sources, "MANIFESTS", (sources.MANIFEST, path)))
        row = dict(
            self.row,
            id="new-archive",
            page=f"https://github.com/example/project/tree/{'a' * 40}",
            related=["rh"],
        )
        row["url"] = sources.archive_url(row)
        return path, row

    def cli(self, *args):
        with patch("sys.argv", ["sources.py", *args]), patch("sys.stdout", io.StringIO()) as output:
            sources.main()
            return output.getvalue()

    def test_offline_records(self):
        self.assertEqual(
            {r["id"] for r in self.entries.values() if r["kind"] == "statement"},
            {"bsd", "hodge", "navier-stokes", "p-vs-np", "poincare", "riemann", "yang-mills"},
        )
        self.assertEqual(len(self.entries["rh"]["related"]), 11)
        self.connection.assert_not_called()

    def test_combined_ledger_and_cache(self):
        path, row = self.prepare_supplement()
        path.write_text(json.dumps({"schema_version": 1, "as_of": "2026-12-20", "records": [row]}))
        self.assertEqual(sources.load(), {**self.entries, row["id"]: row})
        listing = self.cli("list")
        self.assertIn("new-archive", listing)
        self.assertIn("training-mathlib", listing)
        self.assertEqual(json.loads(self.cli("show", row["id"])), row)
        self.connection.assert_not_called()
        self.respond(self.data)
        cached = Path(self.cli("fetch", row["id"]).strip())
        self.assertEqual(cached.read_bytes(), self.data)
        self.assertIn("Verified new-archive", self.cli("verify", row["id"]))
        self.assertIn(f"{len(self.entries) + 1} records and 1 cached", self.cli("verify"))
        self.connection.assert_called_once_with("codeload.github.com", timeout=60)

    def test_reject_missing_or_misdated_supplement(self):
        path, row = self.prepare_supplement()
        with self.assertRaises(FileNotFoundError):
            sources.load()
        path.write_text(json.dumps({"schema_version": 1, "as_of": "2026-12-19", "records": [row]}))
        with self.assertRaisesRegex(ValueError, "date"):
            sources.load()

    def test_reject_conflicts_between_releases(self):
        path, row = self.prepare_supplement()
        duplicate_revision = {
            "kind": "revision",
            "id": "old-commit",
            "title": "Existing revision",
            "scope": "Alias of an existing project",
            "page": self.row["page"].replace("leanprover-community", "LeanProver-Community"),
        }
        for entry, error in (
            (dict(row, id="rh"), "Duplicate source ID"),
            (dict(self.row, id="alias"), "Duplicate source"),
            (duplicate_revision, "Duplicate source"),
            (dict(row, related=["missing"]), "Unknown link"),
            (dict(row, related="rh"), "Invalid related list"),
        ):
            with self.subTest(entry=entry):
                path.write_text(
                    json.dumps({"schema_version": 1, "as_of": "2026-12-20", "records": [entry]})
                )
                with self.assertRaisesRegex(ValueError, error):
                    sources.load()
        self.connection.assert_not_called()

    def test_reject_invalid_ledger(self):
        path = self.root / "bad.json"
        for change in (
            {"id": "../x"},
            {"url": "https://example.org/download"},
            {"page": self.row["page"].rsplit("/", 1)[0] + "/main"},
            {"sha256": "0"},
            {"bytes": -1},
            {"related": ["missing"]},
        ):
            with self.subTest(change=change):
                row = {**self.row, "related": [], **change}
                path.write_text(
                    json.dumps({"schema_version": 1, "as_of": "2026-12-17", "records": [row]})
                )
                with self.assertRaises(ValueError):
                    sources.load(path)

    def test_download_one_archive_and_reuse_verified_cache(self):
        self.respond(self.data)
        path = sources.fetch(self.row)
        self.assertEqual(path.read_bytes(), self.data)
        self.assertEqual(path, sources.fetch(self.row))
        self.connection.assert_called_once_with("codeload.github.com", timeout=60)
        self.connection.return_value.request.assert_called_once_with(
            "GET", self.row["url"].removeprefix("https://codeload.github.com")
        )
        path.write_bytes(b"!" * len(self.data))
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            sources.fetch(self.row)
        self.assertEqual(path.read_bytes(), b"!" * len(self.data))
        self.assertEqual(self.connection.call_count, 1)

    def test_reject_reference_downloads(self):
        for key in ("palomar", "riemann", "training-mathlib"):
            with self.assertRaises(ValueError):
                sources.fetch(self.entries[key])
        self.connection.assert_not_called()

    def test_reject_redirect_corruption_and_size_mismatch(self):
        for data, status in (
            (self.data, 302),
            (self.data + b"!", 200),
            (self.data[:-1], 200),
            (b"!" * len(self.data), 200),
        ):
            with self.subTest(status=status, data=data):
                self.respond(data, status)
                with self.assertRaises(ValueError):
                    sources.fetch(self.row)
                self.assertEqual(list(sources.CACHE.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
