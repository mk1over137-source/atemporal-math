/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon
public import Thermal.LeadingFillProduct

@[expose] public section

/-!
# A product bound independent of the reference pole

The exponent stays in a compact subinterval of the positive half-line.
All dependence on the pole is then carried by the Jacobian.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {g : ℝ}

private theorem compact_density (n : ℕ) (hg : 0 < g) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ ∈ Icc (g / 2) 1, ∀ y, Sharp.P n γ y ≤ B := by
  let S := Icc (g / 2) 1 ×ˢ (univ : Set (Fin n → Circle))
  have hc : ContinuousOn (fun p : ℝ × (Fin n → Circle) => Sharp.P n p.1 p.2) S := by
    intro p hp
    have hγ := (half_pos hg).trans_le hp.1.1
    have ha : ContinuousAt (fun q : ℝ × (Fin n → Circle) => angleCost n q.1) p :=
      (angleCost_continuousAt n hγ.le).comp (f := Prod.fst) continuousAt_fst
    have hd : Continuous (fun y : Fin n → Circle => chordProduct y) := by
      simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
        (Weighted.continuous_weight (n := n) one_half_pos.le)
    have hr : ContinuousAt (fun q : ℝ × (Fin n → Circle) =>
        exp (-angleCost n q.1) / ((2 * π) ^ (1 - q.1)) ^ n) p := by
      fun_prop (disch := positivity)
    have hs : ContinuousAt (fun q : ℝ × (Fin n → Circle) => chordProduct q.2 ^ (2 * q.1)) p :=
      (hd.continuousAt.comp continuousAt_snd).rpow (by fun_prop) (Or.inr (mul_pos two_pos hγ))
    exact (hr.mul hs).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max B 1, by positivity, fun γ hγ y => ?_⟩
  have h := hB (γ, y) ⟨hγ, mem_univ y⟩
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

theorem uniform_bound (n : ℕ) (hg : 0 < g) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ ∈ Icc (g / 2) 1, ∀ {a : ℂ} (ha : ‖a‖ < 1) (y : Fin n → Circle),
      ensembleAt n γ ha y ≤ B * prodLaw (poissonP a) y := by
  obtain ⟨C, hC, hc⟩ := compact_density n hg
  refine ⟨(2 * π) ^ n * C, by positivity, ?_⟩
  intro γ hγ a ha y
  rw [ensembleAt, prodLaw, mul_right_comm ((2 * π) ^ n), ← jac_as_product]
  exact mul_le_mul_of_nonneg_left (hc γ hγ _) (jac_pos ha y).le

end Thermal.Stability.Rate.Leading.Fill
