"""Test page and citation indexing without needing Poppler or a network."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.paper_references import _index, reference_index


class ReferenceTests(unittest.TestCase):
    def test_physical_pages_and_duplicate_mentions(self):
        text = (
            "Theorem 1.1. By [1, Lemma 4]. See Lemmas 2.1, 2.2 and 2.3. See Theorem 1.1.\f\f"
            "Proof of Theorem 1.1. Corollaries A.2 and A.3.\f"
        )
        result = _index(text)
        self.assertEqual(result["pages"], 3)
        self.assertEqual(result["labels"]["Theorem 1.1"], [1, 3])
        self.assertEqual(result["labels"]["Lemma 2.3"], [1])
        self.assertEqual(result["labels"]["Corollary A.3"], [3])
        self.assertNotIn("Proof", json.dumps(result))

    def test_match_only_known_bibliography_keys(self):
        result = _index(
            "See [1, Theorem 9.9] and [1, AB23]. Ignore [0, 1], [17], G[1].\f"
            "References\n[1] Anonymous. Lemma 3.4.\n[AB23] A. B. Title.\f"
            "A   Technical Lemmas\nLemma A.2. By [1].\f"
        )
        self.assertEqual(result["labels"], {"Lemma A.2": [3]})
        self.assertEqual(result["bibliography"], {"1": 2, "AB23": 2})
        self.assertEqual(result["citations"], {"1": [1, 3], "AB23": [1]})

    @patch("scripts.paper_references.subprocess.run")
    def test_local_file_only(self, command):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "-input.pdf"
            path.write_bytes(b"wrong")
            with self.assertRaises(ValueError):
                reference_index(path)
            command.assert_not_called()
            path.write_bytes(b"%PDF-1.7")
            command.return_value.stdout = b"\f"
            with self.assertRaises(ValueError):
                reference_index(path)
            command.return_value.stdout = b"Claim 5\f"
            self.assertEqual(reference_index(path)["labels"], {"Claim 5": [1]})
            self.assertEqual(command.call_args.args[0][-2:], ["-", "-"])
