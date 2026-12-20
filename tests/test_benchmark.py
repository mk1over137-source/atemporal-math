"""Fast tests run without the release files or network."""

import io
import json
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

from mathatlas import ROOT
from mathatlas.assets import FILES, MANIFEST, TRAIN, fetch
from mathatlas.benchmark import (
    check_archive,
    id_for,
    load,
    saved_rows,
    score,
    traverse,
    verify_report,
)


class BenchmarkTests(unittest.TestCase):
    def test_historical_snapshot(self):
        report = verify_report()
        self.assertEqual(report["results"]["rh"]["controls"]["hybrid"]["top10"], 5)
        self.assertEqual(report["results"]["grh"]["controls"]["popular"]["top50"], 49)
        self.assertEqual(len(saved_rows()), 350)

    def test_rejects_changed_training_and_archive_counts(self):
        report = load("results.json")
        files = {"results.json": report, "predictions.json": load("predictions.json")}
        control = report["results"]["grh"]["controls"]["hybrid"]
        with patch("mathatlas.benchmark.load", side_effect=files.__getitem__):
            for obj, key, message in (
                (report, "training", "Training theorem count"),
                (control, "archive_top50", "Archive top 50"),
                (control, "n", "Ranking length"),
            ):
                with self.subTest(key=key), patch.dict(obj, {key: obj[key] + 1}):
                    with self.assertRaisesRegex(ValueError, message):
                        verify_report()

    def test_archive_includes_unreachable_values_and_checks_individual_flags(self):
        graph = {
            "root": [(["type-only"], ["x", "root", "unknown"])],
            "unreachable": [([], ["x"]), ([], ["y"])],
        }
        known = {"x", "y", "type-only", "root"}
        rows = [{"name": "y", "in_archive": True}, {"name": "type-only", "in_archive": False}]
        report = {"results": {"rh": {"archive_all": 2}, "grh": {"archive_all": 2}}}
        check_archive(graph, known, rows, report)
        with patch.dict(report["results"]["rh"], archive_all=1):
            with self.assertRaisesRegex(ValueError, "Archive count: rh"):
                check_archive(graph, known, rows, report)
        # Swapping flags preserves the total but changes which entries match.
        rows[0]["in_archive"], rows[1]["in_archive"] = False, True
        with self.assertRaisesRegex(ValueError, "Archive membership: y"):
            check_archive(graph, known, rows, report)

    def test_traversal_includes_types_but_final_link_requires_value(self):
        graph = {
            "root": [(["via-type", "type-only"], ["helper"])],
            "helper": [([], ["root", "x"])],
            "via-type": [([], ["y"])],
            "unreachable": [([], ["z"])],
        }
        known = {"type-only", "x", "y", "z", "helper"}
        distances, hits = traverse(graph, "root", known)
        self.assertEqual(distances, {"root": 0, "helper": 1, "via-type": 1})
        self.assertEqual(hits, {"x", "y"})
        self.assertEqual(traverse(graph, "root", known, value_only=True)[1], {"x"})

    def test_duplicate_helpers_and_cutoffs(self):
        graph = {"root": [([], ["x"]), ([], ["y", "x"])]}
        self.assertEqual(traverse(graph, "root", {"x", "y"})[1], {"x", "y"})
        self.assertEqual(score(list(range(60)), {9, 10, 49, 50}), {"top10": 1, "top50": 3})

    def test_sample_is_closed_and_separate(self):
        base = ROOT / "data/sample"
        rows = json.loads((base / "graph.json").read_bytes())
        labels = json.loads((base / "labels.json").read_bytes())
        self.assertEqual({r["id"] for r in rows}, set(labels))
        for row in rows:
            self.assertEqual(set(row), {"id", "uses"})
            self.assertEqual(row["id"], id_for(labels[row["id"]]))
            self.assertTrue(set(row["uses"]) <= labels.keys())


class Response(io.BytesIO):
    def geturl(self):
        return "https://example.org/release"


class DownloadTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        entry = {"bytes": 4, "sha256": sha256(b"good").hexdigest()}
        override = patch.dict(FILES, {TRAIN: entry})
        override.start()
        self.addCleanup(override.stop)

    @patch("urllib.request.urlopen")
    def test_only_complete_files_are_visible(self, request):
        for value in (b"x", b"oops", b"oversized"):
            request.return_value = Response(value)
            with self.assertRaises(ValueError):
                fetch(self.folder, TRAIN)
            self.assertFalse(list(self.folder.iterdir()))

    @patch("urllib.request.urlopen")
    def test_cache_reuse_and_local_changes(self, request):
        request.return_value = Response(b"good")
        path = fetch(self.folder, TRAIN)
        self.assertEqual(fetch(self.folder, TRAIN), path)
        path.write_bytes(b"edit")
        with self.assertRaises(ValueError):
            fetch(self.folder, TRAIN)
        self.assertEqual(path.read_bytes(), b"edit")
        request.assert_called_once()
        self.assertEqual(
            request.call_args.args[0],
            "https://github.com/mk1over137-source/atemporal-math/releases/download/"
            f"{MANIFEST['release']}/{TRAIN}",
        )
