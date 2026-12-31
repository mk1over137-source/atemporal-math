"""Offline integrity checks for the dated research supplements."""

import copy
import hashlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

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

    def cli(self, *args):
        with patch("sys.argv", ["research.py", *args]), patch("sys.stdout", io.StringIO()) as out:
            research.main()
            return out.getvalue()

    def test_combined_releases(self):
        cards, papers, projects = research.load_releases()
        latest = json.loads(research.RELEASES[-1].read_text(encoding="utf-8"))
        self.assertEqual(latest["as_of"], "2026-12-29")
        self.assertEqual(len(latest["papers"]), 30)
        self.assertEqual(len(papers), 47)
        self.assertEqual(papers, {**self.release["papers"], **latest["papers"]})
        self.assertEqual(cards, {**papers, **self.release["methods"], **latest["updates"]})
        self.assertEqual(projects, {**self.release["projects"], **latest["projects"]})
        self.assertEqual([line.split()[0] for line in self.cli("list").splitlines()], list(cards))
        for slug in (*latest["papers"], *latest["updates"]):
            card = cards[slug]
            with self.subTest(slug=slug):
                self.assertTrue(card["title"].strip() and card["scope"].strip())
                self.assertTrue(card["source"].startswith("https://"))
                if "source_id" in card:
                    self.assertEqual(self.sources[card["source_id"]]["kind"], "archive")
                if "project" in card:
                    self.assertIn(card["project"], projects)
                if slug in papers:
                    self.check_digest(card["pdf"])
                    if card.get("project") == "openai-387":
                        self.check_digest(card["tex"])

    def test_show_project_and_direct_archive(self):
        cards, papers, projects = research.load_releases()
        for key, expected_count in (("openai-386", 4), ("openai-387", 9)):
            slugs = [k for k, p in papers.items() if p.get("project") == key]
            self.assertEqual(len(slugs), expected_count)
            result = json.loads(self.cli("show", slugs[0]))
            project = projects[key]
            self.assertEqual(result["project"], project)
            archive = self.sources[project["source_id"]]
            self.assertEqual(result["archive"], archive)
            deps = project["dependency_ids"]
            self.assertEqual(len(deps), len(set(deps)))
            self.assertEqual(set(archive["related"]), set(deps))
            self.assertEqual(result["dependencies"], [self.sources[k] for k in deps])
        slug = next(k for k, card in cards.items() if "source_id" in card)
        result = json.loads(self.cli("show", slug))
        self.assertEqual(result["record"], cards[slug])
        self.assertEqual(result["archive"], self.sources[cards[slug]["source_id"]])

    def test_december_29_evidence(self):
        cards, _, projects = research.load_releases()
        targets = projects["openai-387"]["targets"]
        self.assertEqual(len(targets), 11)
        self.assertEqual(sum(t["passed"] for t in targets.values()), 88)
        original = {k for k, t in targets.items() if t["version"] == "original"}
        self.assertEqual(original, {"EllipticCurveRiemannHypothesis", "MonodromyIndependence"})
        self.assertTrue(
            all(
                t["version"] == "both author patches"
                for k, t in targets.items()
                if k not in original
            )
        )
        for fix in cards["bsd-checks-387"]["patches"]:
            self.check_digest(fix)
        packages = [c for k, c in cards.items() if k.startswith("gdm-")]
        self.assertEqual(sum(c["evidence"] == "Formalization added" for c in packages), 3)
        self.assertEqual(sum(c["evidence"] == "Formalization updated" for c in packages), 11)
        self.assertEqual(sum(c["package"]["lean_files"] for c in packages), 214)
        for c in packages:
            archive = self.sources[c["source_id"]]
            self.assertEqual(c["source"], archive["page"] + "/" + c["path"])
            self.assertEqual(len(c["package"]["pins"]), 13)

    def test_december_29_registry(self):
        registry = research.RELEASES[-1].with_name("registry.json")
        data = json.loads(registry.read_text(encoding="utf-8"))
        before, after = data["snapshots"]
        self.assertEqual(after["previous"], before["revision"])
        for view in (before, after):
            self.assertEqual(self.sources[view["source_id"]]["page"], view["source"])
            self.assertEqual(view["claims"], sum(view["labels"].values()))
        delta = after["changes"]
        self.assertEqual(
            before["claims"] + delta["added"] - delta.get("removed", 0), after["claims"]
        )
        solved = data["newly_labeled_solved"]
        self.assertEqual(len(solved), 25)
        self.assertEqual(sum(s["inline_placeholder"] for s in solved), 24)
        citations = data["citations"]
        self.assertEqual(len(citations), 111)
        self.assertEqual(len({(c["id"], c["version"]) for c in citations}), 63)
        self.assertEqual(sum(not c["name_match"] for c in citations), 31)

    def test_duplicate_ids(self):
        first = research.RELEASES[0]
        with self.assertRaisesRegex(ValueError, "Duplicate research ID"):
            research.load_releases((first, first))
        release = dict(self.release, papers={}, methods={})
        with patch.object(Path, "read_text", return_value=json.dumps(release)):
            with self.assertRaisesRegex(ValueError, "Duplicate project ID"):
                research.load_releases((first, first))
        with patch.object(Path, "read_text", return_value='{"papers":{"id":{},"id":{}}}'):
            with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                research.load_releases((first,))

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
