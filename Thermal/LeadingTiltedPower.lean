/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingPartition

@[expose] public section

/-!
# Two pointwise bounds for a competing tilt
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {γ x a ε : ℝ} {ν : Measure Circle} {s : Circle → ℝ}

theorem small_product_price (m : ℕ) (ha : 0 < a) (he : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ {γ x : ℝ} {ν : Measure Circle} {s : Circle → ℝ}, a ≤ γ → γ ≤ 1 →
      (∀ z, 0 ≤ s z) → ∀ y, balancedW ν m γ x s y ≤
        A * unitW ν m x y + ε * ∏ i, s (y i) := by
  obtain ⟨D, hD, d⟩ := tiltFactor_bound (m + 1)
  obtain ⟨A, hA, k⟩ := varying_young ha hD he
  refine ⟨A, hA, ?_⟩
  intro γ x ν s hγ hg hs y
  rw [balancedW_power ν m γ x hs]
  have hy := unitW_nonneg ν m x y
  have hz := Finset.prod_nonneg (s := Finset.univ) fun i _ => hs (y i)
  exact (mul_le_mul_of_nonneg_right (d γ ⟨ha.le.trans hγ, hg⟩)
    (by positivity)).trans (k hγ hg hy hz)

theorem pointwise_tilt {K : ℝ} (hk : 1 ≤ K) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) {y : Fin (m + 1) → Circle}
    (hy : ∀ i, s (y i) ≤ K * balancedPool m x (y i)) :
    balancedW ν m γ x s y ≤ K ^ (m + 1) * balancedW ν m γ x (balancedPool m x) y := by
  have hs' := fun z => (balancedPool_pos m hx z).le
  have hk' := zero_le_one.trans hk
  have h₁ : weight ν γ (balancedPool m x) s y ≤ weight ν γ (balancedPool m x)
      (fun z => K * balancedPool m x z) y := by
    unfold weight
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (exp_pos _).le (rpow_nonneg (chordProduct_nonneg y) _))
    exact Finset.prod_le_prod₀ (fun i _ =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (hs _) _)) fun i _ =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow (hs _) (hy i) (sub_nonneg.mpr hg)) (exp_pos _).le
  rw [weight_scale _ _ _ hs' hk'] at h₁
  have h₂ := pow_le_pow_left₀ (rpow_nonneg hk' _)
    (rpow_le_self_of_one_le hk (sub_le_self _ hγ)) (m + 1)
  unfold balancedW
  rw [mul_left_comm (K ^ _)]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right h₂
    (weight_nonneg _ _ _ hs' _))) (exp_pos _).le

end Thermal.Stability.Rate.Leading
