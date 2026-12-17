# A holdout for theorem retrieval

**Question.** Can the structure of an earlier library predict which existing theorems appear in a later proof?

The [protocol](protocol.md), [prediction code](predict.py), [input](target.json) and [predictions](predictions.json) were hashed together before this proof archive was retrieved. The [freeze record](FROZEN.sha256) is local evidence dated 17 December 2026, not an independently timestamped public registration. The researchers already knew about the announcement. Only the deterministic predictor saw isolated, masked inputs.

## Input and ranking

We selected the [August Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and unfolded the proposition once. Fifteen constants survived the export. Nine contributed positive feature weight. The ranker uses squared log inverse document frequency in a weighted cosine, ignoring theorem features and symbols occurring in more than 2,000 theorem types. Its first list ranks statements. Its second list votes for references used by the 20 closest statements. Hybrid alternates those lists, skipping duplicates. Ties use the opaque identifier.

The zeta popularity control counts theorem references in earlier proofs whose types mention the designated zeta ID. The hash baseline takes the smallest 50 IDs. It is a single deterministic ordering. The filtered hybrid removes candidates mentioning zeta in their own type.

## Reveal and scoring

The [held-out community build](https://github.com/leanprover-community/riemann-hypothesis/tree/6825a87285a4e3f7504c68d78a5963a2c93ed67c) supplies two roots. From each, follow references in types and values inside the project. Count an earlier theorem as a target only when a reachable value directly names it at the project boundary. Exact name matches across versions do not certify equality of propositions. References hidden inside TauCeti and Mathlib are beyond this boundary.

| Root | Reachable names | Eligible hits | With value-only traversal |
| --- | ---: | ---: | ---: |
| `riemannHypothesis` | 50,399 | 16,886 | 16,884 |
| `LFunction_eq_zero_re` | 50,397 | 16,886 | 16,884 |

The roots share 50,396 internal names and all 16,886 eligible external targets. The value-only sensitivity analysis changes none of the top-10 or top-50 totals. [results.json](results.json) stores the totals. [rankings.jsonl](rankings.jsonl) records one row per method and rank with the ID, revealed name, archive membership and a shortest witness for each hit. A missing caller line means the compiled helper has no source position.

## Read a path

The second hybrid prediction matched an arithmetic instance through this path.

```text
riemannHypothesis
  → New.zeta_zeros_on_line
    → Nat.instAtLeastTwoHAddOfNat
```

That instance has 2,891 reachable callers. It is useful to Lean but says little about the central insight. Contrast it with the path from [Dirichlet nonvanishing](https://github.com/leanprover-community/riemann-hypothesis/blob/6825a87285a4e3f7504c68d78a5963a2c93ed67c/src/New/Reduction/OneSidedBound.lean#L174) to a [comparison of lattice covolume bounds](https://github.com/leanprover-community/riemann-hypothesis/blob/6825a87285a4e3f7504c68d78a5963a2c93ed67c/src/New/Reduction/MainInequality.lean#L135). Those internal constructions were outside the original candidate set. The ranking task cannot measure invention of new lemmas.

The [source-line diagnostic](source-lines.json) compares single declaration lines for the first ten primary suggestions across revisions. It is a separate post-reveal check. Possible follow-ups include several unrelated holdouts and frequency-matched controls for rare dependencies.

## Reproduction

Use the [top-level instructions](../../README.md#reproduce-the-benchmark). The original `freeze.sh`, `prepare.py` and `Query.lean` are archived verbatim to preserve their digests and refer to the original preparation layout. For a portable rebuild use [extract/](../../extract/README.md). Download the large training stream via the CLI. The verified rerun executes the frozen ranker in a temporary directory and normalizes CRLF to LF on Windows.
