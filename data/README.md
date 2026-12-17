# Data contract · version 1

[manifest.json](manifest.json) fixes the GitHub release, the two source revisions and the byte count, record count and SHA-256 digests of each asset. Each is UTF-8 JSON Lines compressed with gzip. Each record is one JSON object. A file can have a different gzip encoding yet identical decoded bytes. The `--rebuilt` option checks the latter.

| File | Rows | Fields |
| --- | ---: | --- |
| train.jsonl.gz | 313,107 | `id`, `kind`, `symbols` (type references), `uses` (theorem value references) |
| labels.jsonl.gz | 313,107 | `id`, Lean `name`, source `path`, one-based `line` |
| rh-terms.jsonl.gz | 61,518 | `module`, `name`, `kind`, nullable `line` and `span`, `type_refs`, `value_refs` |

Training IDs are the first 16 hexadecimal characters of SHA-256 over UTF-8 `lean4:` followed by the Lean name. Both training files use the same ascending ID order. IDs are reproducible and can be guessed. They are unsuitable for anonymizing sensitive data. Verify unique IDs before adding any new snapshot.

Edges point from a declaration to the constants it references. A training row keeps the distinct in-scope constants in its type. Only theorem values supply training proof links, and only to other retained theorem IDs. Self links and omitted constants are absent. These sets discard order, syntax and frequency. The earlier Mathlib proposition `RiemannHypothesis` is withheld.

The RH export keeps type and value references by Lean name, including helpers and references outside the project. A span contains start line, start column, end line and end column. Lines count from one and columns from zero. Multiple modules may emit the same name. The scorer traverses the union of their references. A boundary reference has no corresponding local declaration, so traversal stops there. See the [experiment design](../experiments/riemann/README.md).

## Try another ranking

1. Download just the input with `python3 -m mathatlas fetch --blind`. Give the ranking code only `.cache/v0.1.0/train.jsonl.gz` and [target.json](../experiments/riemann/target.json). Copy them into an isolated workspace. The release directory can already contain other files. The CLI does not sandbox untrusted code.
2. Produce a JSON array of 50 distinct theorem IDs ordered by decreasing preference. Save it as `my-ranking.json`. Record the ranking, code, data digest and evaluation plan before reading the labels or scores.
3. Reveal and evaluate with the commands below. The answers to this public task can be read in the repository, so describe new runs as exploratory unless you independently protected the holdout.

```sh
python3 -m mathatlas fetch
python3 -m mathatlas score my-ranking.json
```

To exercise the interface using the existing ranking, run

```sh
python3 -m mathatlas predict > rankings.json
python3 -c 'import json; print(json.dumps(json.load(open("rankings.json"))["hybrid"]))' > my-ranking.json
python3 -m mathatlas score my-ranking.json
```

Expect `{"top10": 5, "top50": 23}`. The `predict` command rechecks the historical predictions. Your own predictor should be a separate program. Keep the frozen files unchanged.

## Small sample

[sample/graph.json](sample/graph.json) takes the union of three zeta theorem IDs and their immediate theorem dependencies. It keeps only edges whose endpoints both belong to that set. The [labels](sample/labels.json) are separate. An empty list can mean all outgoing references were omitted. Regenerate with `python3 scripts/sample.py .cache/v0.1.0` after a verified fetch.

For attribution and licensing, see [NOTICE](../NOTICE). The original source trees and compiler binaries are excluded from the downloads.
