/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceData

@[expose] public section

/-!
# Support after conditioning, including the null case
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {γ p : ℝ} {P : (Fin n → Circle) → ℝ}
    {u v ρ : Circle → ℝ} {E : Set (Fin n → Circle)}

theorem null_support (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = 0) :
    ∀ᵐ x ∂configBase ν n, P x ≠ 0 → x ∈ Eᶜ := by
  have hi : Integrable P (configBase ν n) := Integrable.of_integral_ne_zero
    (d.h1.trans_ne one_ne_zero)
  have h : ∀ᵐ x ∂(configBase ν n).restrict E, P x = 0 :=
    (integral_eq_zero_iff_of_nonneg (show 0 ≤ P from d.hp) hi.integrableOn).mp he
  filter_upwards [(ae_restrict_iff' hm).mp h] with x hx
  exact fun hne hin => hne (hx hin)

/-- If E is null, preserve P itself. -/
def retained (p : ℝ) (E : Set (Fin n → Circle)) (P : (Fin n → Circle) → ℝ) :=
  if p = 0 then P else fun x => (1 - p)⁻¹ * Eᶜ.indicator P x

theorem retained_support (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) :
    ∀ᵐ x ∂configBase ν n, retained p E P x ≠ 0 → x ∈ Eᶜ := by
  by_cases h : p = 0
  · rw [retained, ite_eq_left h]
    exact null_support d hm (he.trans h)
  rw [retained, ite_eq_right h]
  refine ae_of_all _ fun x hx => ?_
  by_contra hn
  simp [hn] at hx

end Thermal.Stability.Rate
