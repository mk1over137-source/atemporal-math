/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRemainderPair
public import Thermal.LeadingRemainderSparse

@[expose] public section

/-!
# Residual mass under the balanced reference intensity
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {b g ε : ℝ}

/-- The complement of all assigned narrow cores with the single belt event removed. -/
def capResidual (m : ℕ) (δ : ℝ) : Set (Fin (m + 1) → Circle) :=
  (⋃ i, narrowCap δ i)ᶜ \ beltE m δ

theorem capResidual_meas (m : ℕ) (δ : ℝ) : MeasurableSet (capResidual m δ) :=
  ((MeasurableSet.iUnion (fun i => narrowCap_measurable δ i)).compl).diff
    (trialBelt_meas m δ)

theorem residual_unit (hν : ν.real univ = 2 * π) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ x in atTop, unitMass ν m x (capResidual m δ) ≤ ε * width x := by
  filter_upwards [sparse_unit hν m (half_pos hε), self_mem_nhdsWithin] with δ hs hδ
  filter_upwards [hs, (paired_unit hν hm hδ).eventually_lt_const (half_pos hε),
    eventually_ge_atTop 0] with x hs' hp hx
  have hd : 0 < width x := exp_pos _
  refine (remainder_split (capResidual m δ) (twoMarks_meas _ (measurable_beltG δ))
    (unitW_int ν m hx) (unitW_nonneg ν m x)).trans ?_
  refine (add_le_add ((div_lt_iff₀ hd).mp hp).le hs').trans_eq ?_
  ring

private theorem sparse_fixed_price (hν : ν.real univ = 2 * π) (m : ℕ)
    (hb : 1 / 2 < b) (hb' : b ≤ 1) :
    ∃ K > (0 : ℝ), ∀ᶠ x in atTop, ∀ δ ≤ (1 : ℝ),
      (∫ y in sparseRemainder m δ, balancedW ν m b x (balancedPool m x) y
        ∂configBase ν (m + 1)) ≤ K * width x := by
  obtain ⟨C, hC, cost⟩ := fixed_cap_price hν m hb hb'
  refine ⟨exp (threshold (m + 1) b) * C, by positivity, ?_⟩
  filter_upwards [cost, eventually_ge_atTop 0] with x h hx δ hδ
  have d := balanced_profile ν m hx
  have hi := balancedW_int m hx (one_half_pos.trans hb).le hb' d.meas d.nn d.mass
  refine (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ (balancedW_nn ν m b x d.nn)) (ae_of_all _ (sparse_bad m hδ))).trans ?_
  unfold balancedW
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h 1 (by constructor <;> norm_num)) (exp_pos _).le

theorem residual_fixed_price (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hb : 1 / 2 < b) (hb' : b ≤ 1) :
    ∃ K > (0 : ℝ), ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ x in atTop,
      (∫ y in capResidual m δ, balancedW ν m b x (balancedPool m x) y
        ∂configBase ν (m + 1)) ≤ K * width x := by
  obtain ⟨C, hC, cost⟩ := sparse_fixed_price hν m hb hb'
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hpos := one_half_pos.trans hb
  have hp := paired_matched hν hm hδ.1 hpos hb'
  filter_upwards [cost, hp.eventually_lt_const zero_lt_one,
    eventually_ge_atTop 0] with x h hp' hx
  have d := balanced_profile ν m hx
  have hi := balancedW_int m hx hpos.le hb' d.meas d.nn d.mass
  refine (remainder_split (capResidual m δ) (twoMarks_meas _ (measurable_beltG δ))
    hi (balancedW_nn ν m b x d.nn)).trans ?_
  rw [add_mul]
  exact add_le_add ((div_lt_iff₀ (show 0 < width x from exp_pos _)).mp hp').le (h δ hδ.2.le)

theorem residual_matched (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 1 / 2 < g) (hg' : g < 1) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ x in atTop, ∀ γ ∈ Icc g 1,
      (∫ y in capResidual m δ, balancedW ν m γ x (balancedPool m x) y
        ∂configBase ν (m + 1)) ≤ ε * width x := by
  obtain ⟨b, hb, hbg⟩ := exists_between hg
  have hb0 := (one_half_pos.trans hb).le
  obtain ⟨K, hK, fixed⟩ := residual_fixed_price hν hm hb (hbg.trans hg').le
  have he := div_pos (half_pos hε) hK
  obtain ⟨A, hA, cmp⟩ := compare_exponents m hb0 hbg hg' he
  filter_upwards [fixed, residual_unit hν hm (div_pos (half_pos hε) hA)] with δ h hu
  filter_upwards [h, hu, eventually_ge_atTop 0] with x h' hu' hx
  rintro γ ⟨hl, hh⟩
  have d := balanced_profile ν m hx
  refine (integrated_comparison (capResidual_meas m δ) d hx hb0 (hbg.le.trans hl) hh
    (cmp hl hh d.nn)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hu' hA.le)
    (mul_le_mul_of_nonneg_left h' he.le)).trans_eq ?_
  field_simp
  ring

end Thermal.Stability.Rate.Leading
