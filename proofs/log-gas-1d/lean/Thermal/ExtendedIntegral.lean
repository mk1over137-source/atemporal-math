/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.EReal.Operations

/-!
# Extended integrals of functions bounded below in L¹

In the free energy, either of the two positive parts may diverge.
For both integrands the negative part will be proved integrable.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thermal.Extended

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- Extended real integral by positive and negative parts. Used under an
integrable negative part, so subtraction never encounters two infinities. -/
def integral (μ : Measure X) (f : X → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ) : EReal)

private theorem finite_part (hi : Integrable (fun x => max (f x) 0) μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ := by
  have h := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun _ => le_max_right _ _)).mpr hi
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using h

theorem integral_eq (hf : Integrable f μ) :
    integral μ f = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  rw [integral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal (finite_part hf.pos_part),
    EReal.coe_ennreal_toReal (finite_part (f := fun x => -f x) hf.neg_part)]

theorem integral_top (hf : Measurable f) (hn : Integrable (fun x => max (-f x) 0) μ)
    (hi : ¬Integrable f μ) : integral μ f = ⊤ := by
  have ht : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∞ := by
    by_contra h
    have hp : Integrable (fun x => max (f x) 0) μ := by
      apply (lintegral_ofReal_ne_top_iff_integrable
        (hf.max measurable_const).aestronglyMeasurable (ae_of_all _ fun _ => le_max_right _ _)).mp
      change (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ) ≠ ∞
      simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using h
    exact hi ((hp.sub hn).congr (ae_of_all _ fun x => posPart_sub_negPart (f x)))
  rw [integral, ht, EReal.coe_ennreal_top,
    ← EReal.coe_ennreal_toReal (finite_part (f := fun x => -f x) hn), EReal.top_sub_coe]

theorem neg_integrable (hf : Measurable f) (hg : Integrable g μ) (h : g ≤ᵐ[μ] f) :
    Integrable (fun x => max (-f x) 0) μ := by
  apply hg.neg_part.mono' (hf.neg.max measurable_const).aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max (neg_le_neg hx) le_rfl

/-- Lift a bound proved when both integrals are finite, with a strictly
positive coefficient on the interaction and unit weight on the entropy. -/
theorem lift_bound {c A : ℝ} (hc : 0 < c) (hf : Measurable f) (hg : Measurable g)
    (hn : Integrable (fun x => max (-f x) 0) μ)
    (hm : Integrable (fun x => max (-g x) 0) μ)
    (hfin : Integrable g μ → Integrable f μ →
      A ≤ c * (∫ x, f x ∂μ) + ∫ x, g x ∂μ) :
    (A : EReal) ≤ (c : EReal) * integral μ f + integral μ g := by
  by_cases h1 : Integrable f μ
  · rw [integral_eq h1, ← EReal.coe_mul]
    by_cases h2 : Integrable g μ
    · rw [integral_eq h2, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hfin h2 h1
    · rw [integral_top hg hm h2, EReal.coe_add_top]
      exact le_top
  · rw [integral_top hf hn h1, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    by_cases h2 : Integrable g μ
    · rw [integral_eq h2, EReal.top_add_coe]
      exact le_top
    · rw [integral_top hg hm h2, EReal.top_add_top]
      exact le_top

end Thermal.Extended
