import Mathlib

/- This file is derived from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE` and `LICENSE`).
Modified for the rigidity project:
* 2026-10-02 (port to Mathlib v4.34.1): module names `DeGiorgi.*` -> `Sobolev.DeGiorgi.*`.
-/

/-!
# Common Prelude

This module is the shared prelude for the De Giorgi development.

Policy:

- imports come directly from `Mathlib`;
- declarations in this directory live under `DeGiorgi`;
- shared opens and scoped notations live here so the theorem files stay small.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DeGiorgi

end DeGiorgi
