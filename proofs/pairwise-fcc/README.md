# Pairwise FCC crystallization for localized radial interactions

Lean 4 companion · version 21 · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org/)

[Statement](lean/FccClaim.lean) · [Main proof](lean/FccFull.lean) · [Lean reading guide](lean/README.md) · [P01–P42](review/matrix.md) · [Reproduce the checks](checks/REPRODUCTION.md) · [Credits and changes](lean/PROVENANCE.md)

## Scope

Theorems 1 and 2, Proposition 12.1 and the separated-set estimate P37 have Lean proofs. The crystallization theorem concerns the modified P01 class in three dimensions. The well is extremely narrow. P01 allows an infinite tail, and the smooth example in P06 has value −dα/r⁸ from radius three onward. The result concerns free finite sets, the bulk limit and periodic equality at zero temperature. It does not identify every finite minimizer.

[The final theorem](lean/FccFull.lean#L25) has no remaining geometric hypotheses. The [frozen specifications](versions/02/spec/) describe several routes toward it. Of 36 intermediate targets, 35 have terms, including applications assembled in the [signature queries](logs/CheckTargets.lean). The unused `areaClaim` would justify a Hausdorff-measure route. A direct counting proof supplies `surfaceClaim`. P05 is a historical comparison. The first bump example in P06 and the common-refinement explanation in P41 are paper arguments. The formal periodic theorem quantifies directly over every permitted presentation.

## Check the evidence

Run the following from the extracted companion with Python 3.11 or later. The final two commands check the recorded run offline and test rejection of altered transcripts.

```sh
shasum -a 256 -c SHA256SUMS --quiet
python3 -IB checks/inventory.py | cmp - logs/inventory.json
python3 -IB checks/test_inventory.py
```

The [transcript](logs/check.log), [standard error](logs/check-errors.log), [exit code](logs/check.status) and [inventory](logs/inventory.json) belong to a single clean invocation using four workers. The inventory checks the record against these sources. Use [the full procedure](checks/REPRODUCTION.md) to run Lean independently. [License](lean/LICENSE) and [notices](lean/NOTICE) apply to the Lean companion.
