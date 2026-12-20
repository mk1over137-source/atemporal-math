# Research sources · 20 December 2026

[Read the paper guide](guide.md) · [Find a source archive](manifest.json) · [Inspect the registry](registry.json) · [Earlier Gemini collection](../cogentic/README.md)

The guide links 17 papers and reports, with page references for 63 selected steps. It includes recent releases and earlier work found through their citations. The papers, proof projects and dependency archives stay with their publishers. This supplement records how to locate and check them. It includes no new mathematical claims by this project.

## Choose a starting point

| Area | What to inspect | Scope |
| --- | --- | --- |
| [OpenAI · December 19](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md#december-19-2026) | [Four manuscripts](guide.md#openai) and [Lean coverage](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) | The publisher lists the review as unchecked. Five comparison configurations share 19,775 distinct solution modules and 59 package pins. Three papers have catalog entries. |
| [Anthropic and Claude](guide.md#anthropic-and-claude) | [Fermat](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2), [zeta zeros](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) and [invariant subspaces](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) | These sources include a formalization of a known theorem and two preprints. The Fermat project specifies Lean 4.33.1. Its Mathlib package declares 4.33.0. Both pins are preserved. |
| [Google Research and DeepMind](guide.md#google-research-and-deepmind) | Seven Cogentic papers, two Collatz-related papers and a passive quantum memory preprint | The cycle bound depends on finite convergence and reported native checks. The earlier [Gemini collection](../cogentic/README.md) still lacks the announced Lean projects for Nash, edge reconstruction and log-rank. |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/eba4bb653e77d345ced35adab1a25d20ca460701) | [December 18 and 20 snapshots](registry.json), 116 links to 30 Palomar registrations | The newest snapshot has 6,200 statements. Upstream labels 3,842 solved. Of all statements, 5,982 contain an inline placeholder. Each of the four new solved labels still has one. |

The [rank paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) concerns elliptic curves over the rationals. The general leading coefficient over the rationals is outside its scope. The function-field comparison includes that coefficient. The elliptic Riemann hypothesis appears inside the rank argument. Higher symmetric powers are outside the formalization. These research releases have no role in the [historical Riemann experiment](../../experiments/riemann/README.md).

## Inspect a paper or proof

From the repository root, these commands work offline with Python 3.11 or later.

```sh
python3 scripts/research.py list
python3 scripts/research.py show bsd-rank
python3 scripts/research.py show invariant
python3 scripts/sources.py show fc-2026-12-20
python3 scripts/sources.py verify
```

The [release index](releases.json) connects a paper ID to the authors, edition, manuscript digest, reading notes and available Lean targets. The `show` command resolves the project's dependency IDs against the [combined ledger](../README.md). In the [registry index](registry.json), use each registration’s `source_id`, `solution` and `dependency_ids` to locate the source archive, file within that revision and package archives. A matching name or upstream status alone does not establish that two statements agree.

Only `scripts/sources.py fetch` downloads anything. Each call retrieves one archive, checks the compressed bytes and leaves the file unopened. For example, run the following to get the December 20 Formal Conjectures snapshot.

```sh
python3 scripts/sources.py fetch fc-2026-12-20
python3 scripts/sources.py verify fc-2026-12-20
```

Use `oai-math-20261219` for OpenAI’s complete 1.08 GB snapshot or `claude-fermat` for the 272 MB Fermat archive. The earlier `oai-math` and `flt` IDs still refer to their original projects. The new OpenAI repository has 756 PDF entries, including all 752 earlier papers. Shared dependencies reuse the same archive ID. Consult upstream license files before redistribution, particularly where no top-level license was identified.

For individual files, first obtain the relevant edition from its public link. For GitHub files use the original file bytes, avoiding the HTML preview. The [file index](files.json) lists 424 files in three selected project directories with revision-specific URLs and SHA-256 digests. The paths below are examples. Point the checker at the directory itself. It checks listed files only and refuses symlinks inside the directory.

```sh
python3 scripts/research.py verify-paper bsd-rank /path/to/paper.pdf
python3 scripts/research.py verify-paper bsd-rank /path/to/build/main.tex --tex
python3 scripts/research.py verify-tree zeta23 /path/to/zeta23
python3 scripts/research.py verify-tree invariant /path/to/isp-hilbert-spaces
python3 scripts/research.py verify-tree cycles /path/to/collatz_mcycles
```

## Methods and evidence

[Claude Conjectures](https://www.anthropic.com/conjectures) is a hypothesis catalog. [Tuomo Kiiskinen’s independent study](https://github.com/yuj1r0/claude-conjecture-01/tree/4c1f1f8d73685f159d9fd786f3e6343d20bd5bce) shows consistency with a particular encoding. The list of admitted refutations is empty. The study supplies no experimental validation. The methods records contain citations and metadata only.

These AI-assisted notes summarize what the cited authors report. The checks covered file identity, static imports, package revisions and selected source locations. No downloaded build or proof code ran. The collection makes no independent kernel verification, originality or prize claim. Readers should credit each original publication and consult its current corrections and license.
