"""The single-file viewer must match every row of the published answer key."""

import base64
import json
import unittest

from scripts import build_demo


class DemoTests(unittest.TestCase):
    def setUp(self):
        self.page = build_demo.PAGE.read_text(encoding="utf-8")
        self.summary = json.loads((build_demo.SOURCE / "results.json").read_text(encoding="utf-8"))
        with (build_demo.SOURCE / "rankings.jsonl").open(encoding="utf-8") as f:
            self.rows = list(map(json.loads, f))

    @staticmethod
    def snapshot(page):
        return json.loads(page.split(build_demo.BEGIN)[1].split(build_demo.END)[0])

    def test_page_is_current_and_matches_public_paths(self):
        self.assertEqual(self.page, build_demo.build())
        data = self.snapshot(self.page)
        for row in self.rows:
            key = data["rankings"][row["method"]][row["rank"] - 1]
            self.assertEqual(key, row["id"])
            self.assertEqual(data["labels"][key], row["name"])
            for target in ("rh", "grh"):
                witness = data["witnesses"][key].get(target)
                route = row[target]
                if not route:
                    self.assertIsNone(witness)
                    continue
                self.assertEqual([data["labels"][node] for node in witness["path"]], route["chain"])
                self.assertEqual(witness["callers"], route["direct_callers"])
                self.assertEqual(witness["module"], route["caller_module"])
                self.assertEqual(witness["line"], route["caller_line"])

    def test_standalone_embeds_original_artwork_once_and_keeps_rankings(self):
        export = build_demo.standalone(self.page)
        self.assertEqual(self.snapshot(export), self.snapshot(self.page))
        for name, mime in (("mark.png", "png"), ("favicon.svg", "svg+xml")):
            prefix = f"data:image/{mime};base64,"
            self.assertEqual(export.count(prefix), 1)
            payload = export.split(prefix, 1)[1].split('"', 1)[0]
            self.assertEqual(
                base64.b64decode(payload), build_demo.PAGE.with_name(name).read_bytes()
            )

    def test_displayed_example_and_headline(self):
        data = self.snapshot(self.page)
        sample = data["witnesses"][data["rankings"]["hybrid"][1]]["rh"]
        self.assertEqual(len(sample["path"]), 3)
        self.assertEqual(data["labels"][sample["path"][1]], "New.zeta_zeros_on_line")
        for target in ("rh", "grh"):
            controls = self.summary["results"][target]["controls"]
            self.assertEqual(controls["hybrid"]["top10"], 5)
            self.assertEqual(controls["popular"]["top10"], 10)

    def test_rejects_missing_rank_and_changed_score(self):
        with self.assertRaisesRegex(ValueError, "expected 50 ranks"):
            build_demo.project(self.summary, self.rows[1:])
        self.summary["results"]["grh"]["controls"]["near"]["top50"] += 1
        with self.assertRaisesRegex(ValueError, "score mismatch"):
            build_demo.project(self.summary, self.rows)

    def test_identifiers_cannot_escape_json_block(self):
        example = {"name": "</script><div>example</div>"}
        page = build_demo.embed(self.page, example)
        self.assertNotIn(example["name"], page)
        self.assertEqual(self.snapshot(page), example)


if __name__ == "__main__":
    unittest.main()
