# Contributing

A small, independently checkable contribution is welcome. Good starting points include testing another platform, reporting a stale reference or explaining a path that helped you understand a proof. Open an issue before proposing a large data addition.

## Run the checks

Use Python 3.11 or later from the root of the checkout.

```sh
python3 -m unittest discover -v
python3 -m mathatlas verify
python3 scripts/build_demo.py --check
python3 scripts/sources.py verify
python3 -m mathatlas.cogentic verify
```

These checks need neither a token nor a network connection. For a change to traversal, evaluation or extraction, also run the [full benchmark](README.md#reproduce-the-benchmark). If you edit the viewer template, run `python3 scripts/build_demo.py` and test both targets in your browser. Optional formatting uses Ruff with the checked-in configuration. Never run formatting tools on the frozen experiment files.

## Submit a focused pull request

1. Create a short-lived branch from main. Describe the question, evidence and any uncertainty.
2. Add a regression test for a bug. For a source, supply its public archive, full revision, digest, licensing information, evidence type and a way to check it. Keep external repositories, proofs, credentials, cached artifacts and unpublished material out of Git.
3. Keep new prediction methods in a separate module. Preserve the historical rankings. A new benchmark needs a new dated directory, eligibility rule, input hashes, target definition, negative controls and an explicit account of what the predictor could see.
4. Include exact commands and results. State whether you checked a source, a compiled reference, a proof replay or a numerical example. Explain failures as carefully as successes.

Review mathematical claims on their evidence. Credit original authors and disclose material machine assistance, including which steps a person checked. Be constructive, respect privacy, and avoid treating a leaderboard result as proof of mathematical priority.

By submitting original work, you agree to license it under the repository's Apache 2.0 license. Identify any third-party material and its applicable terms separately.
