# Linking number, signature and writhe of random two-component two-bridge links

Lean 4 formalization and programs · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · Version 1.0.0 · 2026-12-25 · [doi:10.5281/zenodo.25642616](https://doi.org/10.5281/zenodo.25642616)

This archive accompanies the paper of the same title. The paper proves a joint local limit theorem for the linking number, the signature and the signed sum of self-crossings of a uniformly random two-component two-bridge link with a given number of crossings.

## What Lean proves

| Paper | Declaration |
| --- | --- |
| Theorem 1: joint local limit and convergence in law | [`joint_local_limit`](lean/WritheTheorems.lean), [`joint_convergence`](lean/WritheLaw.lean) |
| Corollary 2: signature, linking number and average signature | [`signature_local_limit`, `linking_local_limit`, `average_local_limit`](lean/WritheCorollaries.lean) |
| Proposition 7: the generating function | [`generating_function`](lean/WritheSeries.lean) |
| Proposition 8: the variances | [`selfSum_variance`, `average_variance`, `linking_variance`, `signature_variance`](lean/WritheVariance.lean), [`variances_links`](lean/WritheLaw.lean) |
| Theorem 10: the averaged predicted writhe | [`score_variance`](lean/WritheVariance.lean), [`score_local_limit`, `score_zero`](lean/WritheCorollaries.lean) |

**Not proved here.** The theorems are about a combinatorial model. A link is a word in two letters up to Schubert's condition on $(p,q)$, and the signature is defined by Traczyk's expression in a diagram. The theorems of Schubert, of Kauffman, Murasugi and Thistlethwaite and of Traczyk connect this model with links in space. They are cited in the paper and are not proved here. The same holds for the flype theorem, the identification of a closed word with $S(p,q)$, the reading of the drawings and the fact that the diagrams are alternating and reduced. The proof of the limit differs from the one in the paper. The [guide to the proof](lean/README.md) explains the definitions and lists every correspondence with the paper.

## Reproduce the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. Extract the ZIP into an empty directory and run

```sh
sh verify.sh
```

The script checks the hashes, lets Lake fetch the pinned Mathlib and its compiled files, which needs network access and several gigabytes, and runs the [verifier](verify_lean.py). The verifier compiles the 17 modules in a new temporary directory with warnings as errors, prints the axioms of every theorem and replays every module with LeanChecker. It permits only `propext`, `Classical.choice` and `Quot.sound`, and it trusts the compiled Mathlib that Lake supplies. The [reference log](lean/verification.log) records its output with the hash of each module.

[Lean 4.33.1](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) are pinned.

## Programs

The programs in [checks](checks/) compare the word rules with facts about links that do not use the diagrams, and test the numbers in the paper. They need only Python 3.11 or later. In this folder,

```sh
for name in check fluctuations diagram_check links; do
  python3 -I -B "checks/$name.py" | diff "checks/$name.txt" -
done
```

prints nothing if the output agrees. The first lines of each file say what it tests.

## Credit and licensing

Use [CITATION.cff](CITATION.cff) for this version. The [Apache License 2.0](LICENSE) covers the software. The paper is distributed separately. See [NOTICE](NOTICE).

Mohan Kolli directed the work. Anthropic's Claude generated the proofs. Claude and OpenAI Codex generated the programs and the verification scripts. No human specialist has reviewed them.
