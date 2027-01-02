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
# Mass of an opposite cap under a labelled Poisson product
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {x δ : ℝ}

private theorem opposite_small (hw : width x ≤ 1 / 2) (hδ : δ ≤ 1)
    {i j : Fin (m + 1)} {z : Circle} (hz : z ∈ oppositeCap δ i j) :
    poissonP (labelled i (poleAt x) (-poleAt x) j) z ≤ 3 * width x := by
  have hd : 0 < width x := exp_pos _
  by_cases hj : j = i
  · rw [oppositeCap, ite_eq_left hj, Metric.mem_ball] at hz
    have hu := (away_from_one_pole z).resolve_right (hz.trans_le hδ).not_ge
    rw [labelled, ite_eq_left hj, ← nominal_left]
    exact (north_majorants hd hw (dist_pos.mp (zero_lt_one.trans_le hu))).1.trans
      (div_le_self (by positivity) (one_le_pow₀ hu))
  rw [oppositeCap, ite_eq_right hj, Metric.mem_ball] at hz
  have hu := (away_from_one_pole z).resolve_left (hz.trans_le hδ).not_ge
  rw [labelled, ite_eq_right hj]
  exact (south_majorants hd hw (dist_pos.mp (zero_lt_one.trans_le hu))).1.trans
    (div_le_self (by positivity) (one_le_pow₀ hu))

private theorem opposite_mass [IsFiniteMeasure ν] (hw : width x ≤ 1 / 2) (hδ : δ ≤ 1)
    (i j : Fin (m + 1)) :
    (∫ z in oppositeCap δ i j, poissonP (labelled i (poleAt x) (-poleAt x) j) z ∂ν) ≤
      capRemainder ν 0 δ * width x := by
  have hb : ‖-poleAt x‖ < 1 :=
    south_interior (show 0 < width x from exp_pos _) (hw.trans (by norm_num))
  have ha : ‖poleAt x‖ < 1 := by rwa [norm_neg] at hb
  have hsub : oppositeCap δ i j ⊆ (beltG δ)ᶜ := by
    rw [beltG, compl_compl, oppositeCap]
    split
    · exact subset_union_right
    exact subset_union_left
  refine (setIntegral_mono_on (poissonP_int (labelled_inside ha hb i j)).integrableOn
    (integrable_const _).integrableOn (oppositeCap_meas δ i j)
    (fun _ hz => opposite_small hw hδ hz)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (measureReal_mono hsub) (by
    exact mul_nonneg (by norm_num) (exp_pos _).le)).trans_eq ?_
  simp [capRemainder]
  ring

variable [ν.IsHaarMeasure]

private theorem sparse_product (hν : ν.real univ = 2 * π)
    (hw : width x ≤ 1 / 2) (hδ : δ ≤ 1) (i : Fin (m + 1)) :
    (∫ y in sparseRemainder m δ, independent i (poleAt x) (-poleAt x) y
      ∂configBase ν (m + 1)) ≤ ((m + 1 : ℕ) : ℝ) * (capRemainder ν 0 δ * width x) := by
  have hb : ‖-poleAt x‖ < 1 :=
    south_interior (show 0 < width x from exp_pos _) (hw.trans (by norm_num))
  have ha : ‖poleAt x‖ < 1 := by rwa [norm_neg] at hb
  have h := miss_integral (I := oppositeCap δ i)
    (f := fun j => poissonP (labelled i (poleAt x) (-poleAt x) j))
    (sparseRemainder_meas m δ) (fun _ hy => sparse_opposite hy i)
    (oppositeCap_meas δ i) (fun j z => (poissonP_pos (labelled_inside ha hb i j) z).le)
    (fun j => poissonP_int (labelled_inside ha hb i j))
    (fun j => (poissonP_mass ν hν (labelled_inside ha hb i j)).le)
    (opposite_mass hw hδ i)
  rw [one_pow, mul_one] at h
  exact h

theorem sparse_unit (hν : ν.real univ = 2 * π) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ x in atTop,
      unitMass ν m x (sparseRemainder m δ) ≤ ε * width x := by
  obtain ⟨D, hD, hu⟩ := unit_cap hν m
  have : NullSingletonClass ν := Weighted.haar_nullSingleton ν
  have h := (capRemainder_zero ν 0).const_mul (D * ((m + 1 : ℕ) : ℝ) ^ 2)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with δ hδ h1
  filter_upwards [eventually_ge_atTop 0, width_zero.eventually_lt_const one_half_pos]
    with x hx hw
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  let f := fun i : Fin (m + 1) => independent i (poleAt x) (-poleAt x)
  have hf (i) : Integrable (f i) (configBase ν (m + 1)) :=
    (independent_continuous i ha hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (y) : unitW ν m x y ≤ D * ∑ i, f i y := by
    obtain ⟨i, hi⟩ := hu _ _ ha hb y
    exact hi.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => (independent_pos j ha hb y).le) (Finset.mem_univ i)) hD.le)
  have hi := integrable_finsetSum Finset.univ (fun i _ => hf i)
  refine (setIntegral_mono_on (unitW_int ν m hx).integrableOn (hi.const_mul D).integrableOn
    (sparseRemainder_meas m δ) (fun y _ => he y)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hf i).integrableOn]
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => sparse_product (m := m) hν hw.le h1.le i)
  refine (mul_le_mul_of_nonneg_left ht hD.le).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hδ.le (exp_pos _).le)
  ring

end Thermal.Stability.Rate.Leading
