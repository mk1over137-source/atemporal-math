/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialCaps
public import Thermal.LeadingTrialSelect

@[expose] public section

/-!
# The truncated core loses only the belt mass and a vanishing aperture error
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {x δ : ℝ} {m : ℕ}

/-- Total loss after projecting the separate coordinate penalties. -/
def capCharge (m : ℕ) (x δ : ℝ) (z : Circle) : ℝ :=
  balancedA x z * capPenalty m δ 1 z + balancedC m x z * capPenalty 1 δ (-1) z

/-- The residual cap error only uses their Haar mass. -/
def capRemainder (ν : Measure Circle) (m : ℕ) (δ : ℝ) : ℝ :=
  3 * (2 * m + 1 : ℝ) * ν.real (beltG δ)ᶜ

/-- The nominal intensity outside both caps. -/
def beltPool (ν : Measure Circle) (m : ℕ) (x δ : ℝ) : ℝ :=
  ∫ z in beltG δ, balancedPool m x z ∂ν

/-- Sharp upper bound for the mass lost by the restricted trial. -/
def coreSlack (ν : Measure Circle) (m : ℕ) (x δ : ℝ) : ℝ :=
  beltPool ν m x δ + capRemainder ν m δ * width x

theorem measurable_beltG (δ : ℝ) : MeasurableSet (beltG δ) :=
  (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet.compl

private theorem radius_squared_bounds (hx : width x ≤ 1 / 2) (m : ℕ) (z : Circle) :
    balancedA x z * dist z 1 ^ 2 ≤ 3 * width x ∧
      balancedC m x z * dist z (-1) ^ 2 ≤ m * (3 * width x) := by
  have hd : 0 < width x := exp_pos _
  constructor
  · by_cases h : z = 1
    · rw [h, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      positivity
    have hh := (north_majorants hd hx h).1
    rw [show -south (width x) = poleAt x by simp only [south, neg_neg, poleAt]] at hh
    exact (le_div_iff₀ (sq_pos_of_pos (dist_pos.mpr h))).mp hh
  rw [balancedC, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases h : z = -1
  · rw [h, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  exact (le_div_iff₀ (sq_pos_of_pos (dist_pos.mpr h))).mp (south_majorants hd hx h).1

private theorem capCharge_inside (hx : 0 ≤ x) (hw : width x ≤ 1 / 2) (hδ : δ ≤ 1)
    {z : Circle} (hz : z ∉ beltG δ) :
    capCharge m x δ z ≤ 3 * (2 * m + 1 : ℝ) * width x := by
  have hd : 0 < width x := exp_pos _
  have ha : 0 ≤ balancedA x z := (poissonP_pos (poleAt_internal hx) z).le
  have hb : 0 ≤ balancedC m x z := mul_nonneg (Nat.cast_nonneg _)
    (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) _).le
  obtain ⟨hl, hr⟩ := radius_squared_bounds hw m z
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)
  have hs := away_from_one_pole z
  rw [beltG, mem_compl_iff, not_not, mem_union, Metric.mem_ball, Metric.mem_ball] at hz
  rw [capCharge, capPenalty, capPenalty, Nat.cast_one, one_mul]
  rcases hz with h | h
  · have hi := hs.resolve_left (not_le.mpr (h.trans_le hδ))
    rw [ite_eq_left h, ite_eq_right (not_lt.mpr (hδ.trans hi)), mul_one]
    have hu := le_mul_of_one_le_right hb (one_le_pow₀ hi (n := 2))
    linarith only [ht, hu, hr, hd]
  have hi := hs.resolve_right (not_le.mpr (h.trans_le hδ))
  rw [ite_eq_right (not_lt.mpr (hδ.trans hi)), ite_eq_left h, mul_one]
  have hu := le_mul_of_one_le_right ha (one_le_pow₀ hi (n := 2))
  linarith only [hl, hu, hr, mul_nonneg (Nat.cast_nonneg m) hd.le]

theorem capCharge_integrable [IsFiniteMeasure ν] (hx : 0 ≤ x) (m : ℕ) (δ : ℝ) :
    Integrable (capCharge m x δ) ν := by
  have ha := poissonP_continuous (poleAt_internal hx)
  have hb : Continuous (balancedC m x) :=
    continuous_const.mul (poissonP_continuous (by rw [norm_neg]; exact poleAt_internal hx))
  exact (compact_mul_int ha (capPenalty_integrable m δ 1)).add
    (compact_mul_int hb (capPenalty_integrable 1 δ (-1)))

theorem capCharge_mass [IsFiniteMeasure ν] (m : ℕ) (hx : 0 ≤ x)
    (hw : width x ≤ 1 / 2) (hδ : δ ≤ 1) :
    (∫ z, capCharge m x δ z ∂ν) ≤ coreSlack ν m x δ := by
  let c := 3 * (2 * m + 1 : ℝ) * width x
  have hG := measurable_beltG δ
  have hi := ((balancedPool_continuous m hx).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)).indicator hG
  have hj := (integrable_const (μ := ν) c).indicator hG.compl
  have he (z : Circle) : capCharge m x δ z ≤
      (beltG δ).indicator (balancedPool m x) z + (beltG δ)ᶜ.indicator (fun _ => c) z := by
    by_cases hz : z ∈ beltG δ
    · rw [indicator_of_mem hz, indicator_of_notMem (notMem_compl_iff.mpr hz), add_zero]
      have hp : ¬dist z 1 < δ := fun h => hz (Or.inl h)
      have hq : ¬dist z (-1) < δ := fun h => hz (Or.inr h)
      rw [capCharge, capPenalty, capPenalty, ite_eq_right hp, ite_eq_right hq,
        mul_one, mul_one, balancedPool, pool_eq]
      exact le_rfl
    rw [indicator_of_notMem hz, indicator_of_mem (mem_compl hz), zero_add]
    exact capCharge_inside hx hw hδ hz
  refine (integral_mono (capCharge_integrable hx m δ) (hi.add hj) he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_indicator hG, integral_indicator hG.compl,
    setIntegral_const, smul_eq_mul, coreSlack, beltPool, capRemainder]
  unfold c
  ring

theorem capRemainder_zero (ν : Measure Circle) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (m : ℕ) : Tendsto (capRemainder ν m) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun δ : ℝ => ν.real (beltG δ)ᶜ) (𝓝[>] 0) (𝓝 0) := by
    have he (δ : ℝ) := integral_indicator_one (μ := ν) (measurable_beltG δ).compl
    simp_rw [← he]
    conv_rhs => rw [show (0 : ℝ) = ∫ _z : Circle, (0 : ℝ) ∂ν by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun δ =>
        (measurable_one.indicator (measurable_beltG δ).compl).aestronglyMeasurable
    · exact Eventually.of_forall fun δ => ae_of_all _ fun z => by
        by_cases hz : z ∈ (beltG δ)ᶜ <;> simp [hz]
    filter_upwards [ν.ae_ne 1, ν.ae_ne (-1)] with z hp hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hp)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hq))] with δ h₁ h₂
    have hG : z ∈ beltG δ := fun h =>
      h.elim (not_lt.mpr h₁.le) (not_lt.mpr h₂.le)
    exact (indicator_of_notMem (notMem_compl_iff.mpr hG) _).symm
  have hu := hh.const_mul (3 * (2 * m + 1 : ℝ))
  rw [mul_zero] at hu
  exact hu

/-- A finite constant for the nominal contribution at fixed aperture. -/
def beltBound (ν : Measure Circle) (m : ℕ) (δ : ℝ) : ℝ :=
  ν.real (beltG δ) * (3 * (m + 1 : ℝ) / δ ^ 2)

theorem beltPool_nonneg (ν : Measure Circle) (m : ℕ) (hx : 0 ≤ x) (δ : ℝ) :
    0 ≤ beltPool ν m x δ :=
  integral_nonneg fun z => (balancedPool_pos m hx z).le

theorem beltPool_bound [IsFiniteMeasure ν] (m : ℕ) (hx : 0 ≤ x)
    (hw : width x ≤ 1 / 2) (hδ : 0 < δ) :
    beltPool ν m x δ ≤ beltBound ν m δ * width x := by
  have hi := (balancedPool_continuous m hx).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  let c := 3 * (m + 1 : ℝ) / δ ^ 2 * width x
  have he (z : Circle) (hz : z ∈ beltG δ) : balancedPool m x z ≤ c := by
    have hp : δ ≤ dist z 1 := le_of_not_gt fun h => hz (Or.inl h)
    have hq : δ ≤ dist z (-1) := le_of_not_gt fun h => hz (Or.inr h)
    have ha : 0 ≤ balancedA x z := (poissonP_pos (poleAt_internal hx) z).le
    have hb : 0 ≤ balancedC m x z := mul_nonneg (Nat.cast_nonneg _)
      (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) _).le
    obtain ⟨hl, hr⟩ := radius_squared_bounds hw m z
    have h₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hp 2) ha).trans hl
    have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hq 2) hb).trans hr
    unfold c
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change pool m (poleAt x) (-poleAt x) z * _ ≤ _
    rw [pool_eq]
    unfold balancedA at h₁
    unfold balancedC at h₂
    linarith only [h₁, h₂]
  refine (setIntegral_mono_on hi.integrableOn (integrable_const c).integrableOn
    (measurable_beltG δ) he).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, beltBound, mul_assoc]

theorem coreSlack_bound [IsFiniteMeasure ν] (m : ℕ) (hx : 0 ≤ x)
    (hw : width x ≤ 1 / 2) (hδ : 0 < δ) :
    coreSlack ν m x δ ≤ (beltBound ν m δ + capRemainder ν m δ) * width x := by
  rw [coreSlack, add_mul]
  exact add_le_add (beltPool_bound m hx hw hδ) le_rfl

theorem width_mul_zero : Tendsto (fun x => width x * x) atTop (𝓝 0) := by
  simpa only [scale, ite_eq_right (by norm_num : ¬(1 : ℝ) < 1 / 2),
    ite_eq_right (by norm_num : ¬(1 : ℝ) = 1 / 2)] using scale_decay one_pos

theorem coreSlack_mul_zero (ν : Measure Circle) [IsFiniteMeasure ν] (m : ℕ) (hδ : 0 < δ) :
    Tendsto (fun x => coreSlack ν m x δ * x) atTop (𝓝 0) := by
  have h := width_mul_zero.const_mul (beltBound ν m δ + capRemainder ν m δ)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (add_nonneg (beltPool_nonneg ν m hx δ)
      (mul_nonneg (by unfold capRemainder; positivity) (exp_pos _).le)) hx
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    width_zero.eventually_lt_const one_half_pos] with x hx hw
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coreSlack_bound m hx hw.le hδ) hx

end Thermal.Stability.Rate.Leading
