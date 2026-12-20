"""Offline integrity checks for the December 20 research supplement."""

import copy
import hashlib
import tempfile
import unittest
from pathlib import Path

from scripts import research, sources


class ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = sources.load()
        cls.release = research.read("releases.json")
        cls.trees = research.read("files.json")["projects"]

    def check_digest(self, item):
        self.assertGreater(item["bytes"], 0)
        self.assertRegex(item["sha256"], r"^[a-f0-9]{64}$")
        self.assertTrue(item["url"].startswith("https://"))

    def test_papers_and_methods(self):
        papers = self.release["papers"]
        methods = self.release["methods"]
        self.assertEqual(len(papers), 17)
        self.assertEqual(sum(len(r["outline"]) for r in papers.values()), 63)
        self.assertEqual(set(methods), {"claude-conjectures", "claude-conjecture-01"})
        self.assertTrue(methods.keys().isdisjoint(papers))
        self.assertFalse(methods["claude-conjecture-01"]["proof_replayed"])
        for card in papers.values():
            self.assertTrue(card["authors"] and card["limits"] and card["evidence"])
            self.assertTrue(card["source"].startswith("https://"))
            if "project" in card:
                self.assertIn(card["project"], self.release["projects"])
            for step in card["outline"]:
                self.assertTrue(1 <= step["page"] <= card["pages"])
            for fmt in ("pdf", "tex", "reference_package"):
                if fmt in card:
                    self.check_digest(card[fmt])
            for item in card.get("supplements", []):
                self.check_digest(item)

    def test_projects(self):
        projects = self.release["projects"]
        for project in projects.values():
            deps = project["dependency_ids"]
            self.assertEqual(len(deps), len(set(deps)))
            self.assertTrue(set(deps) <= self.sources.keys())
            if "source_id" in project:
                self.assertEqual(set(self.sources[project["source_id"]]["related"]), set(deps))
            else:
                group = self.trees[project["file_group"]]
                expected = f"https://github.com/{group['repository']}/tree/{group['revision']}/{group['subtree']}"
                self.assertEqual(project["source_tree"], expected)
        oa = projects["openai-386"]
        self.assertEqual(len(oa["dependency_ids"]), 59)
        self.assertEqual(oa["review"], "unchecked")
        papers = [p for p in self.release["papers"].values() if p.get("project") == "openai-386"]
        self.assertEqual(len(papers), 4)
        self.assertEqual(sum(p["pages"] for p in papers), 2569)
        self.assertEqual(
            {c["challenge"] for c in oa["comparators"]},
            {k for p in papers for k in p["comparators"]},
        )

    def test_statement_history(self):
        registry = research.read("registry.json")
        snapshots = registry["snapshots"]
        for r in snapshots + registry["registrations"]:
            self.assertIn(r["source_id"], self.sources)
            self.assertTrue(set(r["dependency_ids"]) <= self.sources.keys())
        previous = "conjectures"
        count = 6027
        for view in snapshots:
            self.assertEqual(view["previous_source_id"], previous)
            previous = view["source_id"]
            count += view["changes"]["added"] - view["changes"].get("removed", 0)
            self.assertEqual(count, view["claims"])
            self.assertEqual(count, sum(view["labels"].values()))
        self.assertEqual(count, 6200)
        self.assertEqual(sum(len(r["claim_urls"]) for r in registry["registrations"]), 116)
        self.assertEqual(len(registry["registrations"]), 30)

    def test_reviewed_tree_files(self):
        entries = [r for group in self.trees.values() for _, r in research.tree_files(group)]
        self.assertEqual(len(entries), 424)
        for item in entries:
            self.check_digest(item)

    def test_tree_check_is_local_and_rejects_changes_and_unsafe_paths(self):
        group = copy.deepcopy(self.trees["cycles"])
        entry = group["files"][0]
        group["files"] = [entry]
        payload = b"test source"
        entry.update(bytes=len(payload), sha256=hashlib.sha256(payload).hexdigest())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            file = root / "README.md"
            file.write_bytes(payload)
            self.assertEqual(research.check_tree(group, root), 1)
            file.write_bytes(payload.upper())
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                research.check_tree(group, root)
            entry["path"] = "collatz_mcycles/../README.md"
            with self.assertRaisesRegex(ValueError, "Invalid source path"):
                research.check_tree(group, root)
