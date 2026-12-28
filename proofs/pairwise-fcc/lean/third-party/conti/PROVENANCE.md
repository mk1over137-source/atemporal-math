# Provenance of the Lean code

This file records which parts of this repository are derived from the Lean project
**DeGiorgi** by Scott Armstrong and Julia Kempe
(<https://github.com/scottnarmstrong/DeGiorgi>, arXiv:2604.05984, Apache License 2.0,
"Copyright 2026 Scott Armstrong and Julia Kempe"), and which parts are new.

**Audit state:** 2026-11-28, against upstream commit `4c1b307` (2026-04-08, "Add the citation
for the arXiv paper", Lean/Mathlib `v4.29.0-rc6`), which is the current upstream `HEAD` and the
version that was vendored. The only earlier upstream commit with code, `6614c52`, has the same
`.lean` files.

**Method:** every `.lean` file of this repository was compared against all `.lean` files of the
upstream tree by (i) identical lines longer than 40 characters, (ii) shared windows of 20 tokens
(comments removed, short identifiers normalized, so renamings such as `R` -> `r` are detected), and
(iii) for the vendored files, a `diff` against the upstream file after undoing the module renaming
and removing the modification notice. Calling or importing a library lemma is *not* counted as
derivation.

## (a) License obligations (Apache-2.0, §4)

| Obligation | Status |
|---|---|
| (a) give recipients a copy of the License | `LICENSE` (top level) and `Sobolev/DeGiorgi/LICENSE` (byte-identical to the upstream `LICENSE`, including its copyright line). |
| (b) modified files carry prominent notices that they were changed | Every vendored `.lean` file has a comment after its imports listing its modifications; `Sobolev/DeGiorgi/NOTICE` summarizes them. Derived code outside `Sobolev/DeGiorgi/` is marked in the module docstrings of `Sobolev/Scaling.lean` and `Sobolev/ZeroSetP.lean`. |
| (c) retain copyright and attribution notices | Upstream has no file headers; its copyright notice is the line "Copyright 2026 Scott Armstrong and Julia Kempe" in `LICENSE`, retained in `Sobolev/DeGiorgi/LICENSE`. Attribution is also kept in `Sobolev/DeGiorgi/CITATION.cff` (identical to upstream), `Sobolev/DeGiorgi/NOTICE`, the top-level `NOTICE`, and the headers of `Sobolev/Scaling.lean` and `Sobolev/ZeroSetP.lean`, which name Scott Armstrong and Julia Kempe as copyright holders and authors. |
| (d) propagate the upstream NOTICE file | Not applicable (upstream has no NOTICE file). Our `NOTICE` files are additions. |

Other remarks:
* The vendored files keep their upstream form, without a copyright header (no header is added in
  the name of the upstream authors). They are built as a separate Lake library
  (`DeGiorgiVendored` in `lakefile.toml`) for which Mathlib's style linters (including
  `linter.style.header`) and a few default linters are switched off, so that their upstream style
  produces no warnings; no vendored file was edited for this. All other `.lean` files carry the
  header `Copyright (c) 2026 Sergio Conti. ... Released under Apache 2.0 license ...` and are
  checked by the full Mathlib linter set.
* Namespaces: declarations of the vendored library live in `DeGiorgi`, those of `Sobolev/*.lean`
  (new and adapted code alike) in `Sobolev` (which opens `DeGiorgi`), those of `Rigidity/*.lean`
  in `Rigidity.*`.

## (b) Vendored files `Sobolev/DeGiorgi/`

Changes common to all files: module paths `DeGiorgi.*` -> `Sobolev.DeGiorgi.*` in `import`
lines (the Lean namespace `DeGiorgi` is unchanged), and the modification notice after the imports.
"Verbatim-port" below means identical to upstream apart from these two changes. "Modified" means
proof/statement edits; the number counts `diff` lines (+/-) against upstream, after undoing the
two common changes. Port to Mathlib v4.34.1: 2026-10-02; `p ≥ 1` generalization: 2026-10-03;
port to Mathlib v4.36.0: 2026-11-28 (proof-only changes: `NullMeasurableSet` arguments, renamed
lemmas, tactic fixes; "+n" counts the `diff` lines of this port, an upper bound for the increase
of the count against upstream). The directory has not been changed since.

| Upstream `DeGiorgi/...` | Status | Notes |
|---|---|---|
| `BallExtension.lean` | modified (86) | proof of `aestronglyMeasurable_unitBallExtension` moved into a new lemma in `RoughInput.lean` |
| `BallExtension/ApproximationControl.lean` | modified (4) | `simpa [Function.comp_def]` |
| `BallExtension/Core.lean` | verbatim-port | |
| `BallExtension/Geometry.lean` | modified (3) | v4.36.0: `rw [Set.ofPred_and]` in three shell lemmas |
| `BallExtension/RoughInput.lean` | modified (245, +6) | added hyp. `hf : AEStronglyMeasurable f μ` to `lintegral_rpow_norm_eq_eLpNorm_pow`, `eLpNorm_le_of_lintegral_rpow_ofReal_le_generic`; new lemma `aestronglyMeasurable_unitBallExtension_of_aesm` (proof moved from `BallExtension.lean`); `eLpNorm_unitBallExtension_sub_le_local` moved below it; callers adapted to `1 ≤ p`; v4.36.0: `NullMeasurableSet` arguments; renamed lemma |
| `BallExtension/SmoothApproximation.lean` | modified (68, +8) | added hyp. `hF` (a.e.-strong measurability) to `eLpNorm_indicator_le_of_norm_le`; callers adapted to `1 ≤ p`; v4.36.0: `NullMeasurableSet` arguments |
| `BallExtension/SmoothCore.lean` | modified (8) | tactic fixes |
| `BallExtensionEstimates.lean` | modified (95, +4) | measurability side goals; callers adapted to `1 ≤ p`; v4.36.0: renamed lemmas |
| `Common.lean` | verbatim-port | |
| `Foundations.lean` | verbatim-port | |
| `LpFunctionToolkit.lean` | modified (40) | measurability side goals |
| `Poincare.lean` | modified (56, +12) | added hyp. `hf` to `lintegral_rpow_norm_eq_eLpNorm_pow'`; new helper `continuous_smoothGradNorm`; v4.36.0: tactic fixes, renamed lemmas |
| `PositivePart.lean` | modified (79) | added hyps. `hf`, `hg` to `eLpNorm_positivePart_sub_le`, `tendsto_eLpNorm_positivePart_sub` |
| `SobolevChainRule.lean` | modified (49, +22) | measurability side goals; v4.36.0: renamed lemmas |
| `SobolevPoincare.lean` | modified (72, +6) | measurability side goals; callers adapted to `1 ≤ p`; v4.36.0: renamed lemmas |
| `SobolevSpace.lean` | verbatim-port | |
| `SobolevSpace/Approximation.lean` | modified (267, +24) | tactic fixes; `1 < p` relaxed to `1 ≤ p` in the mollifier/approximation theorems; several private lemmas made public; v4.36.0: `NullMeasurableSet` arguments |
| `SobolevSpace/PositivePartPrelude.lean` | modified (2) | v4.36.0: `Measurable.piecewise` -> `Measurable.ite` |
| `SobolevSpace/WeakDerivatives.lean` | modified (122, +2) | tactic fixes; `HasWeakPartialDeriv.of_eLpNormApprox_p` generalized from `1 < p` to `1 ≤ p` (new private Hölder lemma); v4.36.0: renamed lemmas |
| `SobolevSpace/Witnesses.lean` | modified (16) | tactic fixes |
| `StampacchiaTruncation.lean` | modified (20, +8) | tactic fixes; `exists_smooth_trunc` made public; v4.36.0: renamed lemmas |
| `UnitBallApproximation.lean` | verbatim-port | |
| `UnitBallApproximationCore.lean` | verbatim-port | |
| `UnitBallApproximationCore/Approximation.lean` | modified (61, +20) | measurability side goals; callers adapted to `1 ≤ p`; v4.36.0: `NullMeasurableSet` arguments; renamed lemmas |
| `UnitBallApproximationCore/Dilation.lean` | modified (14) | tactic fixes |
| `UnitBallApproximationCore/Profiles.lean` | modified (8, +4) | tactic fixes; v4.36.0: renamed lemma; `contrapose!` -> `contrapose` |
| `UnitBallApproximationCore/Rescaling.lean` | modified (14) | new helper `unitBallDilate_eq`; `Measure.map_smul` call fixes |
| `WholeSpaceSobolev.lean` | modified (44) | measurability side goals |
| `LICENSE`, `CITATION.cff` (top level) | verbatim | |
| — `NOTICE` | new | attribution and summary of modifications |

No declaration was removed from a vendored file. Apart from the hypothesis additions listed, the
relaxations `1 < p` -> `1 ≤ p` (which generalize the statements) and the change from private to
public, statements are unchanged.

**Upstream files not vendored** (the elliptic / De Giorgi–Nash–Moser part, 64 files under
`DeGiorgi/`, plus the root module): `DeGiorgi.lean` (root), `BallScaling.lean`, `Crossover.lean`
and `Crossover/*`, `DeGiorgiIteration.lean` and `DeGiorgiIteration/*`, `DeGiorgiTheory.lean`,
`EllipticCoefficients.lean`, `FiniteCover.lean`, `Harnack.lean`, `Holder.lean` and `Holder/*`,
`Localization.lean`, `MoserIteration.lean` and `MoserIteration/*`, `Oscillation.lean` and
`Oscillation/*`, `ScaledBallEstimates.lean`, `Supersolutions.lean` and `Supersolutions/*`,
`Support/IterationConstants.lean`, `Support/MeasureBounds.lean`, `WeakFormulation.lean` and
`WeakFormulation/*`, `WeakHarnack.lean`; and the non-Lean files `README.md`,
`DeGiorgi_Lean_to_Tex.tex`, `manifest.json`, `lakefile.lean`, `lake-manifest.json`,
`lean-toolchain`.

## (c) All other files

| File | Provenance |
|---|---|
| `Sobolev/Scaling.lean` | **contains adapted code, marked in the module docstring**, from `UnitBallApproximationCore/Rescaling.lean`: `HasWeakPartialDeriv.comp_affine` is a near-verbatim copy of the private lemma `weakPartialDeriv_rescale_to_unitBall` (ball `B(x₀,R)` generalized to an arbitrary set `Ω`, `R` -> `r`, helper `rescale_cov_helper` replaced by `setIntegral_comp_affMap`); `affMap_measurableEmbedding`, `affMap_map_volume` (term/rewrite chain from `rescale_memLp_helper` / `eLpNorm_rescale_to_unitBall`); `MemLp.comp_affMap` (adapted from `rescale_memLp_helper`); `eLpNorm_comp_affine` (adapted from `eLpNorm_rescale_to_unitBall`); `MemW1pWitness.comp_affine` (adapted from `MemW1pWitness.rescale_to_unitBall`). New: `affMap`, `affMap_preimage_ball` (rewritten proof), `setIntegral_comp_affMap`, `HasWeakGrad.comp_affine`, `MemW1p.comp_affine`, `average_comp_affMap_ball`, `poincare_ball_W1p`, `poincare_ball_W1p_integral`, `poincare_ball_W1p_exists_const`. (About 45% of the file's tokens are shared with upstream.) |
| `Sobolev/ZeroSetP.lean` | **contains adapted code, marked in the module docstring**: `exists_smooth_approx_univ` (follows `exists_smooth_compactSupport_W1p_approx_univ` in `SobolevSpace/Approximation.lean`), `ae_eq_zero_on_zeroSet_univ` (follows `weakGrad_integral_test_eq_zero` in `StampacchiaTruncation.lean`). New: `eventually_integrable_sub`, `chain_rule_univ`, the localization lemmas, `weakGrad_ae_eq_zero_on_zeroSet_of_locallyIntegrableOn`, `weakGrad_ae_eq_zero_on_zeroSet_of_memLp`. (About 14% of the file's tokens are shared with upstream.) |
| `Sobolev/SecondOrder.lean` | **contains adapted code, marked in the module docstring and at the declarations**, from `SobolevSpace/Approximation.lean`: the proof of `pdC_convolution_left` follows a step of the proof of `exists_smooth_compactSupport_W1p_approx_univ`; the proofs of `MemW2p.tendsto_mollify`, `tendsto_eLpNorm_mollify_sub_restrict`, `HasWeakHessian.tendsto_mollify_restrict`, `MemW2pLoc.tendsto_mollify_restrict` follow the argument of `tendsto_eLpNorm_normedConvolution_sub`. The other declarations (second weak derivatives, Leibniz rule, `W^{2,p}`) are new. (About 17% of the file's tokens are shared with upstream.) |
| `Sobolev.lean`, `Sobolev/Main.lean` | new (import lists / stub) |
| all other `Sobolev/*.lean` (`ChainBound`, `ChartCoordinates`, `LipschitzSet`, `LipschitzWeak`, `MeyersSerrin`, `PartitionOfUnity`, `Poincare1D`, `GagliardoNirenberg`, `ThicknessAverage`, `PoincareBox`, `PoincareBoxSobolev`, `WeightedPoincare`, `WeightedPoincareBoundary`, `WeightedPoincareLocal`, `WeightedPoincareSobolev`, `WeightedPoincareVector`) | new (they use the library; only boilerplate lines and isolated one- or two-line tactic idioms coincide with upstream) |
| `Rigidity.lean` and all `Rigidity/*.lean` | new (no shared declaration names; at most a few coincident idiom lines) |
| `Showcase.lean`, `Showcase/*.lean` | new (`Statements.lean` imports only Mathlib) |
| `MainResults.lean` | new; it restates, among others, the definition `HasWeakPartialDeriv` of `SobolevSpace/WeakDerivatives.lean` verbatim (with an `rfl` check that it coincides with the library definition) |

Overlaps found outside the three files above (2026-11-28): `Rigidity/WeakClassical.lean` 15% of
tokens (longest run 36 tokens: a cutoff construction `hK.exists_cthickening_subset_open ...` and
a rewrite chain with `setIntegral_eq_integral_of_forall_compl_eq_zero`), `Rigidity/BabyKorn.lean`
3.3% (longest run 46 tokens, a hypothesis list `∀ n, ContDiff ℝ ⊤ (φ n)`, `HasCompactSupport`,
`tsupport ⊆ Ω`), `Rigidity/LaminateSmooth.lean` 1.9% (longest run 45 tokens), `MainResults.lean`
2.8% (the restated definition), all other files below 3% with runs of at most 35 tokens. These were inspected and
judged to be standard Mathlib usage, not derivation. Similarity to code written independently in
the same style cannot be excluded by this method, but no proof-length passage was found.

## (d) Keeping this up to date

1. **When copying or adapting code from DeGiorgi into a non-vendored file**, put a comment directly
   above each such declaration (or section), e.g.
   `-- Adapted from DeGiorgi (Armstrong–Kempe, Apache-2.0), DeGiorgi/<path>.lean, <upstream name>.`,
   mention it in the module docstring, and add Scott Armstrong and Julia Kempe to the copyright
   and `Authors` lines of the file header. Prefer making the library lemma public in
   `Sobolev/DeGiorgi/` over copying it.
2. **When editing a file in `Sobolev/DeGiorgi/`**, extend the modification notice after the
   imports of that file and, if the change is of a new kind (e.g. making private lemmas public,
   new lemmas, changed statements), the "Modifications" paragraph of `Sobolev/DeGiorgi/NOTICE`.
3. **Update this file**: the status/notes column in table (b), and the row in table (c) for any
   affected file. Re-run the comparison before releases and update the audit state at the top.
4. **When re-syncing with a newer upstream**, record the upstream commit hash here and in
   `Sobolev/DeGiorgi/NOTICE`.
