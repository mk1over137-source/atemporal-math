"""No network, downloaded proof files or Lean runtime required."""

import hashlib
import io
import json
import tarfile
import tempfile
import unittest
from pathlib import Path

from mathatlas.lean_sources import build_graph


class LeanSourcesTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.directory = self.root / "example"
        self.directory.mkdir()
        self.package = {
            "name": "mathlib",
            "url": "https://github.com/leanprover-community/mathlib4",
            "rev": "a" * 40,
        }
        self.files = {
            "lake-manifest.json": json.dumps({"packages": [self.package]}),
            "lean-toolchain": "leanprover/lean4:v4.33.1\n",
            "comparator.json": json.dumps(
                {
                    "theorem_names": ["Example.answer"],
                    "challenge_module": "Test.Problem",
                    "solution_module": "Test.Solution",
                }
            ),
            "Test/Problem.lean": "namespace Example\ntheorem answer : True := by sorry\nend Example",
            "Test/Defs.lean": "import Mathlib\n",
            "Test/Proof.lean": (
                "/- /- nested -/\nimport Fake\naxiom unused : False -/\n"
                "import Test.Defs -- sorry\n"
                'def text := "admit /- -- sorry"\n'
                "namespace Example\n"
                "theorem answer : True := by trivial\nend Example\n"
            ),
            "Test/Solution.lean": "import Test.Proof\n",
        }

    def directory_graph(self):
        for name, text in self.files.items():
            file = self.directory / name
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_text(text, encoding="utf-8")
        return build_graph(self.directory)

    def archive_graph(self, extra=None):
        path = self.root / "example.tar.gz"
        with tarfile.open(path, "w:gz") as tar:
            for name, text in reversed(list(self.files.items())):
                data = text.encode()
                row = tarfile.TarInfo("project/" + name)
                row.size = len(data)
                tar.addfile(row, io.BytesIO(data))
            if extra:
                tar.addfile(extra)
        return build_graph(path)

    def test_reexport_and_challenge_are_distinct(self):
        graph = self.archive_graph()
        self.assertEqual(list(self.directory.iterdir()), [])
        self.assertEqual(self.directory_graph(), graph)
        self.assertEqual(graph["packages"], [self.package])
        self.assertEqual(graph["package_source"], "lake-manifest.json")
        self.assertEqual(
            graph["counts"],
            dict(modules=4, internal_imports=2, external_imports=1, external_modules=1),
        )
        problem, proof = graph["targets"]
        self.assertEqual(problem["role"], "challenge")
        self.assertEqual(problem["module"], "Test.Problem")
        self.assertEqual(
            proof,
            dict(
                name="Example.answer",
                role="solution",
                module="Test.Proof",
                entry="Test.Solution",
                line=7,
                reachable_modules=2,
            ),
        )
        modules = graph["modules"]
        self.assertEqual(modules["Test.Problem"]["markers"], [{"line": 2, "token": "sorry"}])
        self.assertNotIn("markers", modules["Test.Proof"])
        self.assertEqual(modules["Test.Proof"]["imports"], ["Test.Defs"])
        data = self.files["Test/Proof.lean"].encode()
        self.assertEqual(modules["Test.Proof"]["sha256"], hashlib.sha256(data).hexdigest())

    def test_direct_pin_and_axiom_audit(self):
        for name in ("lake-manifest.json", "comparator.json", "Test/Problem.lean"):
            del self.files[name]
        self.files["lakefile.toml"] = (
            '[[require]]\nname="mathlib"\ngit="{url}"\nrev="{rev}"'.format(**self.package)
        )
        self.files["check_axioms.lean"] = "import Test.Proof\n#print axioms Example.answer"
        graph = self.archive_graph()
        self.assertEqual(graph["package_source"], "lakefile.toml")
        self.assertEqual(graph["packages"], [self.package])
        self.assertEqual(graph["targets"][0]["role"], "audit")
        self.assertEqual(graph["targets"][0]["module"], "Test.Proof")

    def test_incomplete_and_cyclic_projects_fail(self):
        for name, invalid in [
            ("Test/Defs.lean", "import Test.Missing\n"),
            ("Test/Defs.lean", "import Test.Proof\n"),
            ("Test/Solution.lean", "import Test.Problem\n"),
            ("Test/Solution.lean", "import Mathlib\n"),
            ("Test/Defs.lean", "/- unclosed"),
            ("Test/Defs.lean", 'def x := "unclosed'),
            ("lake-manifest.json", self.files["lake-manifest.json"].replace("a" * 40, "main")),
        ]:
            with self.subTest(file=name, contents=invalid):
                old = self.files[name]
                self.files[name] = invalid
                with self.assertRaises(ValueError):
                    self.archive_graph()
                self.files[name] = old

    def test_reject_unsafe_or_duplicate_archive_members(self):
        link = tarfile.TarInfo("project/link")
        link.type = tarfile.SYMTYPE
        link.linkname = "Test/Proof.lean"
        for extra in [
            link,
            tarfile.TarInfo("/abs.lean"),
            tarfile.TarInfo("project/../escape.lean"),
            tarfile.TarInfo("project/Test/Solution.lean"),
            tarfile.TarInfo("second/Test.lean"),
        ]:
            with self.subTest(path=extra.name):
                with self.assertRaises(ValueError):
                    self.archive_graph(extra)
        self.assertFalse((self.root / "escape.lean").exists())
