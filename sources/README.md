# Public source ledger

[manifest.json](manifest.json) records the sources used for the **17 December 2026** snapshot. Use the source IDs to distinguish the training library, the proof revision, and the later reference collection. Keep this ledger out of blinded predictor inputs because the names, dates and links reveal the holdout.

The separate [18 December Cogentic collection](cogentic/README.md) has its own versioned file ledger, import graphs and reader. The [December 20 research guide](2026-12-20/README.md) adds 17 papers and reports, two methods records and 146 archive records. The source commands below read the original and dated manifests together. The independent Cogentic CLI still uses its own ledger.

The [December 29 guide](2026-12-29/README.md) adds 30 paper editions and 20 pinned archives. Use `python3 scripts/research.py show bsd-checks-387` for the external check results and `python3 scripts/research.py show fc-dec29` for the registry update.

## Millennium Prize status

On December 29, 2026, [Clay’s index](https://www.claymath.org/millennium-problems/) grouped the seven problems as follows.

| Clay classification | Problems |
| --- | --- |
| Active | Birch and Swinnerton-Dyer, Navier–Stokes, Riemann Hypothesis |
| Unsolved | Hodge, P vs NP, Yang–Mills and the mass gap |
| Solved | Poincaré |

[Clay’s December 23 update](https://www.claymath.org/news/millennium-prize-problems-update-2/) discusses the announced Riemann proof and the December 19 BSD proposal. The [December 25 release](2026-12-29/README.md) goes beyond the earlier rank statement to address the leading coefficient. The [Navier–Stokes construction](https://openai.com/index/navier-stokes-solution/) uses an external force. The unforced regularity question remains separate.

The [prize rules](https://www.claymath.org/millennium-problems/rules/) require publication in a qualifying outlet, at least two years from that publication and general acceptance by the mathematical community. Announcement dates alone cannot establish eligibility.

## Find a source

Run from the repository root with Python 3.11 or later. These commands work offline.

```sh
python3 scripts/sources.py list
python3 scripts/sources.py show rh
python3 scripts/sources.py verify
```

The list shows ID, kind, bytes and title. `verify` checks the ledger and any cached archives for the listed revisions. With an empty cache it checks metadata only.

To download the single pinned Riemann source archive and check it locally, run

```sh
python3 scripts/sources.py fetch rh
python3 scripts/sources.py verify rh
```

Only `fetch` uses the network. It contacts GitHub’s archive host over HTTPS for one explicit ID, refuses redirects, checks size and SHA-256, and places the verified file under `.cache/sources/`. It never extracts files, executes source code or follows dependency links. Check the byte count before fetching large sources such as `oai-math`. If your network blocks direct HTTPS, use the source record to obtain a copy independently. To check a copy already on disk, use `python3 scripts/sources.py verify rh --file /path/to/archive.tar.gz`.

## Choose the right revision

| ID | Evidence and purpose |
| --- | --- |
| `training-mathlib` | [August training commit](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The training checkout was archived locally, so this record identifies a Git tree without claiming a GitHub archive digest. |
| `rh` | [Community RH and Dirichlet GRH source](https://github.com/leanprover-community/riemann-hypothesis/tree/6825a87285a4e3f7504c68d78a5963a2c93ed67c). Its eleven related records cover the package revisions in the Lake manifest, including `rh-mathlib`. |
| `mathlib`, `conjectures`, `conjectures-mathlib` | December library and research statement sources. Formal Conjectures pins its own Mathlib revision. Its labels can accompany incomplete proof bodies. |
| `palomar` | [Public registry index](https://data.palomar-registry.org/browse/index.json). The digest describes the index response at collection time. Individual records and their licenses can be found through the [registry](https://palomar-registry.org/). |
| `navier`, `oai-math`, `erdos-straus`, `pnt`, `packing`, `pfr`, `flt` | Seven independent Lean projects. Inspect each scope note before interpreting a theorem or counting a result. Some developments are unfinished. |

In the December 17 snapshot, the seven `statement` records link to [Clay’s official Millennium problems](https://www.claymath.org/millennium-problems/). The five `paper` records point to Perelman’s three papers and the Navier–Stokes and Euler manuscripts. These links preserve attribution and let you check existing copies with `verify ID --file PATH`. Only records with kind `archive` support automatic downloads. Check upstream terms before sharing any source.

## Maintain the ledger

Each record has a stable ID, kind, title, scope and public page. File records include an HTTPS URL, exact byte count and lowercase SHA-256 digest. Optional `related` links connect records by ID. A file digest confirms byte identity. A declaration’s mathematical status, independent kernel replay, and prize recognition require separate evidence.

1. Add each new dated manifest to `MANIFESTS` in `scripts/sources.py`. Resolve shared dependencies by their existing IDs. Preserve released snapshots and the frozen experiment. Use a new ID for a distinct revision when the earlier one is still needed.
2. For GitHub archives, check the repository and full 40-character commit against upstream. Record the exact codeload URL, byte count and digest of the compressed response.
3. If an archive fails verification, check the revision, response format and upstream history. GitHub can regenerate compressed archives. Document the cause before proposing a digest change.
4. Run `python3 scripts/sources.py verify` and `python3 -m unittest discover -s tests -p test_sources.py`. Keep downloaded files out of commits.
