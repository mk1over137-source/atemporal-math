/-
Authors: Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
AI-assisted proof development and formalisation by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Gibbs reduction for probability densities

This proves the entropy comparison in Section 5, with no strict positivity
assumption away from the support of the joint density. Integrability of the
logarithms is required only after multiplication by the joint density.
-/

open MeasureTheory Filter Real InformationTheory

namespace Thermal

private theorem gibbs_pointwise {p w z : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hz : 0 < z)
    (hs : 0 < p → 0 < w) :
    let r := p * log p + p * log z - p * log w + w / z - p
    0 ≤ r ∧ (r = 0 ↔ p = w / z) := by
  dsimp only
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simp only [zero_mul, add_zero, sub_zero, zero_add]
    exact ⟨div_nonneg hw hz.le, eq_comm⟩
  have hq := div_pos (hs hp) hz
  have hr := div_pos hp hq
  have he : p * log p + p * log z - p * log w + w / z - p =
      w / z * klFun (p / (w / z)) := by
    rw [klFun_apply, log_div hp.ne' hq.ne', log_div (hs hp).ne' hz.ne']
    rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ p hq.ne']
    ring
  rw [he, mul_eq_zero, or_iff_right hq.ne', klFun_eq_zero_iff hr.le, div_eq_one_iff_eq hq.ne']
  exact ⟨mul_nonneg hq.le (klFun_nonneg hr.le), Iff.rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P W : Ω → ℝ}

/-- Under support domination, a nonnegative integrable weight has positive mass. -/
theorem mass_pos_of_support (hW : Integrable W μ)
    (hp : 0 ≤ᵐ[μ] P) (hw : 0 ≤ᵐ[μ] W) (h1 : ∫ x, P x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 < P x → 0 < W x) : 0 < ∫ x, W x ∂μ := by
  refine (integral_nonneg_of_ae hw).lt_of_ne ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hw hW).mp he.symm
  have hz' : P =ᵐ[μ] 0 := by
    filter_upwards [hz, hp, hs] with x hx hx' hx''
    exact le_antisymm (le_of_not_gt fun h ↦ (hx'' h).ne' hx) hx'
  have h0 : (∫ x, P x ∂μ) = 0 := (integral_congr_ae hz').trans (integral_zero _ _)
  exact zero_ne_one (h0.symm.trans h1)

/-- Gibbs' inequality for an unnormalised reference weight, with its exact equality case. -/
theorem gibbs (hP : Integrable P μ) (hW : Integrable W μ)
    (hp : 0 ≤ᵐ[μ] P) (hw : 0 ≤ᵐ[μ] W) (h1 : ∫ x, P x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 < P x → 0 < W x)
    (hE : Integrable (fun x ↦ P x * log (P x)) μ)
    (hL : Integrable (fun x ↦ P x * log (W x)) μ) :
    let z := ∫ x, W x ∂μ
    let gap := (∫ x, P x * log (P x) ∂μ) + log z - ∫ x, P x * log (W x) ∂μ
    0 ≤ gap ∧ (gap = 0 ↔ P =ᵐ[μ] fun x ↦ W x / z) := by
  let z := ∫ x, W x ∂μ
  have hz : 0 < z := mass_pos_of_support hW hp hw h1 hs
  let r x := P x * log (P x) + P x * log z - P x * log (W x) + W x / z - P x
  have hpt : ∀ᵐ x ∂μ, 0 ≤ r x ∧ (r x = 0 ↔ P x = W x / z) := by
    filter_upwards [hp, hw, hs] with x a b c using gibbs_pointwise a b hz c
  have hr : 0 ≤ᵐ[μ] r := hpt.mono fun _ h ↦ h.1
  have hA : Integrable (fun x ↦ P x * log (P x) + P x * log z) μ :=
    hE.add (hP.mul_const (log z))
  have hB : Integrable (fun x ↦ P x * log (P x) + P x * log z - P x * log (W x) +
      W x / z) μ := (hA.sub hL).add (hW.div_const z)
  have hi : Integrable r μ := hB.sub hP
  have he : (∫ x, r x ∂μ) =
      (∫ x, P x * log (P x) ∂μ) + log z - ∫ x, P x * log (W x) ∂μ := by
    unfold r
    rw [integral_sub hB hP, integral_add (hA.sub' hL) (hW.div_const z),
      integral_sub hA hL, integral_add hE (hP.mul_const (log z)), integral_div,
      integral_mul_const, h1, one_mul, div_self hz.ne', add_sub_cancel_right]
  refine ⟨he ▸ integral_nonneg_of_ae hr, ?_⟩
  rw [← he, integral_eq_zero_iff_of_nonneg_ae hr hi]
  exact ⟨fun h ↦ (h.and hpt).mono fun _ a ↦ a.2.2.mp a.1,
    fun h ↦ (h.and hpt).mono fun _ a ↦ a.2.2.mpr a.1⟩

/-- The exact Gibbs criterion for the free energy. The constant `C` includes the
angle measure conversion and the logarithm of the Dyson normalisation. -/
theorem freeEnergy_of_dual {γ H D S C : ℝ} {N : ℕ}
    (hP : Integrable P μ) (hW : Integrable W μ)
    (hp : 0 ≤ᵐ[μ] P) (hw : 0 ≤ᵐ[μ] W) (h1 : ∫ x, P x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 < P x → 0 < W x)
    (hE : Integrable (fun x ↦ P x * log (P x)) μ)
    (hL : Integrable (fun x ↦ P x * log (W x)) μ)
    (hpair : (∫ x, P x * log (W x) ∂μ) =
      -(2 * γ) * H + 2 * γ * D + (1 - γ) * (S - N * log N))
    (hdual : log (∫ x, W x ∂μ) ≤ C + γ * D) :
    let lhs := 2 * γ * H + ∫ x, P x * log (P x) ∂μ
    let rhs := γ * D + (1 - γ) * S - (C + (1 - γ) * N * log N)
    rhs ≤ lhs ∧ (rhs = lhs ↔
      log (∫ x, W x ∂μ) = C + γ * D ∧ P =ᵐ[μ] fun x ↦ W x / ∫ y, W y ∂μ) := by
  obtain ⟨hineq, heq⟩ := gibbs hP hW hp hw h1 hs hE hL
  dsimp only
  refine ⟨by linarith, ?_⟩
  rw [← heq]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ ↦ by linarith⟩

end Thermal
