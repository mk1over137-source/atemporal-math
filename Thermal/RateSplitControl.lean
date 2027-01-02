/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitMass

@[expose] public section

/-!
# Uniform forgotten labels attain the logarithmic loss

Each labelled sector can contribute a constant fraction of the
same density after the labels have been aligned.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : X → ℝ}

theorem uniform_labels (d : BlockLaw μ q) (ι : Type*) [Fintype ι] [Nonempty ι] :
    let n := (Fintype.card ι : ℝ)
    let p x := n⁻¹ * q x
    (∀ x, (∑ _ : ι, p x) = q x) ∧ Integrable (fun x => p x * log (p x)) μ ∧
      ent μ q = (∑ _ : ι, ent μ p) + log n := by
  intro n p
  have hn : 0 < n := by unfold n; positivity
  have he (x : X) : n * p x = q x := mul_inv_cancel_left₀ hn.ne' _
  refine ⟨fun x => ?_, scaled_entropy d.nn d.integrable d.ent (inv_pos.mpr hn), ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact he x
  have h (x : X) : n * (p x * log (p x)) = q x * log (q x) - q x * log n := by
    rw [← mul_assoc, he]
    rcases (d.nn x).eq_or_lt with hz | hp
    · simp [← hz]
    unfold p
    rw [log_mul (inv_pos.mpr hn).ne' hp.ne', log_inv]
    ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold ent
  rw [← integral_const_mul]
  change _ = (∫ x, n * (p x * log (p x)) ∂μ) + log n
  simp_rw [h]
  rw [integral_sub d.ent (d.integrable.mul_const _), integral_mul_const, d.one, one_mul,
    sub_add_cancel]
end Thermal.Stability.Rate
