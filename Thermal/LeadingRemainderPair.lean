/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRemainderProduct

@[expose] public section

/-!
# Negligible mass of two belt coordinates at a fixed aperture
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {x δ b : ℝ}

private theorem independent_dominated (hm : 0 < m) (hx : 0 ≤ x)
    (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    independent i (poleAt x) (-poleAt x) y ≤ ∏ k, balancedPool m x (y k) := by
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  refine Finset.prod_le_prod₀ (fun j _ => (poissonP_pos (labelled_inside ha hb i j) (y j)).le) ?_
  intro j _
  rw [balancedPool, pool_eq, labelled]
  have hu := (poissonP_pos hb (y j)).le
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hu)
  exact (le_mul_of_one_le_left hu (by exact_mod_cast hm : (1 : ℝ) ≤ m)).trans
    (le_add_of_nonneg_left (poissonP_pos ha _).le)

variable [ν.IsHaarMeasure]

theorem paired_unit (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : 0 < δ) :
    Tendsto (fun x => unitMass ν m x (twoMarks (m + 1) (beltG δ)) / width x)
      atTop (𝓝 0) := by
  obtain ⟨D, hD, hu⟩ := unit_cap hν m
  have h := (paired_pool_decay hν m hδ).const_mul D
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun x => div_nonneg (unitMass_nn ν m x _)
    (exp_pos _).le) ?_ h
  filter_upwards [eventually_ge_atTop 0] with x hx
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have hf : Integrable (fun y => ∏ k, balancedPool m x (y k)) (configBase ν (m + 1)) :=
    Integrable.fintype_prod (fun _ => (balanced_profile ν m hx).mass)
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (exp_pos _).le
  refine setIntegral_mono_on (unitW_int ν m hx).integrableOn (hf.const_mul D).integrableOn
    (twoMarks_meas _ (measurable_beltG δ)) ?_
  intro y _
  obtain ⟨i, hi⟩ := hu _ _ ha hb y
  exact hi.trans (mul_le_mul_of_nonneg_left (independent_dominated hm hx i y) hD.le)

theorem paired_matched (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : 0 < δ)
    (hb : 0 < b) (hb' : b ≤ 1) :
    Tendsto (fun x => (∫ y in twoMarks (m + 1) (beltG δ),
      balancedW ν m b x (balancedPool m x) y ∂configBase ν (m + 1)) / width x)
      atTop (𝓝 0) := by
  obtain ⟨A, -, cost⟩ := small_product_price m hb zero_lt_one
  have h := ((paired_unit hν hm hδ).const_mul A).add (paired_pool_decay hν m hδ)
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (integral_nonneg (balancedW_nn ν m b x (balanced_profile ν m hx).nn))
      (exp_pos _).le
  filter_upwards [eventually_ge_atTop 0] with x hx
  have d := balanced_profile ν m hx
  have ht := tilted_product_bound d hx hb.le hb' (twoMarks_meas _ (measurable_beltG δ))
    (cost le_rfl hb' d.nn)
  rw [one_mul] at ht
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ht (exp_pos _).le

end Thermal.Stability.Rate.Leading
