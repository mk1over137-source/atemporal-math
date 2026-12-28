module

public import FccHales
public import FccStarGrow
public import FccGrowFit
public import FccGrowRigid
public import FccContinuum

/-! The finite, thermodynamic and periodic conclusions from two sphere
packing theorems and two ball inequalities. These inputs are hypotheses. -/

public section

namespace Fcc

/-- P11. The quantitative upgrade has no external hypothesis. -/
theorem upgradeProof : upgradeClaim :=
  upgradeOfGrowth triangleStability seedCell starGrow

/-- P09–P14. No quantitative form of the kissing or star results is needed. -/
theorem patchOfPacking
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hh : Goel.Hales12) : patchClaim :=
  patchOfMatching (degreeOfKissing hk) (rawPatchOfClassification hk (classifiedOfHales hh))
    upgradeProof

/-- Theorem 1 conditional on the exact three-dimensional kissing bound,
Hales's all-sites star classification, and the two continuum estimates
for balls. No extra FCC estimate is assumed. -/
theorem mainOfFourInputs
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hh : Goel.Hales12) (hf : geometricRigidity) (hb : ballPoincare) : mainClaim :=
  mainOfRigidity hk (rawPatchOfClassification hk (classifiedOfHales hh)) upgradeProof hf hb

end Fcc
