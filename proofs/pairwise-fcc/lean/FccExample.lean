module

public import FccEstimates
import FccPacking
import FccSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! P06. A smooth interaction with a supporting quadratic, a shoulder and an exact tail. -/

public section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

noncomputable section

namespace Fcc

/-- The tail profile before multiplication by the common negative coefficient. -/
private def exampleTail (r : ℝ) : ℝ :=
  smoothTransition (r - 2) * (r ^ 8)⁻¹

private theorem exampleTail_zero {r : ℝ} (hr : r ≤ 2) : exampleTail r = 0 := by
  rw [exampleTail, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr), zero_mul]

private theorem exampleTail_exact {r : ℝ} (hr : 3 ≤ r) : exampleTail r = (r ^ 8)⁻¹ := by
  rw [exampleTail, smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem exampleTail_smooth : ContDiff ℝ ∞ exampleTail := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
    exact exampleTail_zero hx.le
  · unfold exampleTail
    fun_prop (disch := positivity)

/-- Beyond the transition both derivatives are exact integer powers. -/
private theorem exampleTail_powers {r : ℝ} (hr : 3 < r) :
    deriv exampleTail r = -8 * (r ^ 9)⁻¹ ∧
      deriv (deriv exampleTail) r = 72 * (r ^ 10)⁻¹ := by
  have he : exampleTail =ᶠ[𝓝 r] fun x => x ^ (-8 : ℤ) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [exampleTail_exact hx.le]
    norm_num
  rw [he.deriv_eq, he.deriv.deriv_eq, deriv_zpow', deriv_const_mul_field, deriv_zpow]
  norm_num
  ring

/-- Bound the two weighted derivatives simultaneously. This uses a compact
interval only for the cutoff region. -/
private theorem exampleTail_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r →
      |deriv exampleTail r| * r ^ 9 ≤ B ∧ |deriv (deriv exampleTail) r| * r ^ 10 ≤ B := by
  let g := fun r : ℝ =>
    |deriv exampleTail r| * r ^ 9 + |deriv (deriv exampleTail) r| * r ^ 10
  have h₁ := (contDiff_infty_iff_deriv.mp exampleTail_smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hg : Continuous g := (h₁.continuous.abs.mul (continuous_id.pow 9)).add
    (h₂.continuous.abs.mul (continuous_id.pow 10))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (1 : ℝ) 3))
  refine ⟨max 80 C, by positivity, ?_⟩
  intro r hr
  have hr0 := zero_lt_one.trans_le hr
  have h : g r ≤ max 80 C := by
    rcases le_or_gt r 3 with h | h
    · exact (le_abs_self _).trans ((hC r ⟨hr, h⟩).trans (le_max_right _ _))
    · obtain ⟨hd, hd'⟩ := exampleTail_powers h
      refine le_trans ?_ (le_max_left _ _)
      unfold g
      rw [hd, hd', abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 9)⁻¹),
        abs_of_pos (by positivity : 0 < (r ^ 10)⁻¹), mul_assoc, mul_assoc (|72|),
        inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ (by positivity)]
      norm_num
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) h,
    le_trans (le_add_of_nonneg_left (by positivity)) h⟩

/-- The stationarity correction involves only one fixed absolutely convergent sum. -/
private theorem exampleTail_sum :
    ∃ S : ℝ, HasSum (fun v : Vec => ‖v.val‖ * deriv exampleTail ‖v.val‖) S := by
  obtain ⟨B, _, hB⟩ := exampleTail_bound
  obtain ⟨_, _, hg⟩ := packingProof.2 8 (by norm_num)
  let i : Vec → {x : Point // x ∈ lattice ∧ 1 ≤ dist x 0} :=
    fun v => ⟨v.val, v.property.1, by simpa using norm_vec_ge_one v⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hs : Summable (fun v : Vec => (‖v.val‖ ^ 8)⁻¹) := by
    simpa only [Function.comp_def, i, dist_zero_right, Real.rpow_neg (norm_nonneg _),
      Real.rpow_ofNat] using (hg lattice latticeSpaced 0 1 le_rfl).1.comp_injective hi
  change Summable _
  apply Summable.of_norm_bounded (hs.mul_left B)
  intro v
  have hr := norm_vec_ge_one v
  have hr0 := zero_lt_one.trans_le hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), le_mul_inv_iff₀ (by positivity),
    mul_comm ‖v.val‖, mul_assoc, ← pow_succ']
  exact (hB _ hr).1

/-- A fixed shoulder supported between the second and third shells. -/
private def exampleShoulder (r : ℝ) : ℝ :=
  smoothTransition (20 * (r - 3 / 2)) * smoothTransition (20 * (17 / 10 - r))

private theorem exampleShoulder_zero {r : ℝ} (hr : r ≤ 3 / 2 ∨ 17 / 10 ≤ r) :
    exampleShoulder r = 0 := by
  unfold exampleShoulder
  rcases hr with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := 20 * (17 / 10 - r)) (by linarith), mul_zero]

private theorem exampleShoulder_one : exampleShoulder (√(8 / 3)) = 1 := by
  have h1 : 31 / 20 ≤ √(8 / 3) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : √(8 / 3) ≤ 33 / 20 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [exampleShoulder, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem exampleShoulder_smooth : ContDiff ℝ ∞ exampleShoulder := by
  unfold exampleShoulder
  fun_prop

private theorem exampleShoulder_bound :
    ∃ H : ℝ, ∀ r ∈ Icc (1 : ℝ) 2, |deriv (deriv exampleShoulder) r| ≤ H := by
  have h := (contDiff_infty_iff_deriv.mp exampleShoulder_smooth).2
  have hd := (contDiff_infty_iff_deriv.mp h).2.continuous
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn (s := Icc (1 : ℝ) 2))

/-- Near t = 0 the polynomial is exact. Away from zero, the cutoff raises its
negative values and the nonnegative core rises on the left. -/
private def exampleWell (κ α p t : ℝ) : ℝ :=
  α⁻¹ * smoothTransition (-2 - 4 * (t / α)) +
    (-1 + p * t + κ * t ^ 2) *
      (smoothTransition (2 + 4 * (t / α)) * smoothTransition (2 - 4 * (t / α)))

private theorem exampleWell_core {κ α p t : ℝ} (hα : 0 < α) (ht : t ≤ -α) :
    exampleWell κ α p t = α⁻¹ := by
  have h : t / α ≤ -1 := (div_le_iff₀ hα).mpr (by linarith)
  rw [exampleWell, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero, add_zero, mul_one]

private theorem exampleWell_zero {κ α p t : ℝ} (hα : 0 < α) (ht : α / 2 ≤ t) :
    exampleWell κ α p t = 0 := by
  have h : 1 / 2 ≤ t / α := (le_div_iff₀ hα).mpr (by linarith)
  rw [exampleWell, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (x := 2 - 4 * (t / α)) (by linarith)]
  ring

private theorem exampleWell_near {κ α p t : ℝ} (ht : |t / α| ≤ 1 / 4) :
    exampleWell κ α p t = -1 + p * t + κ * t ^ 2 := by
  obtain ⟨h, h'⟩ := abs_le.mp ht
  rw [exampleWell, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem exampleWell_lower {κ α w t : ℝ} (hsmall : (|w| + |κ|) * α ^ 2 ≤ 1)
    (ht : |t| ≤ α) : -1 + w * α * t + κ * t ^ 2 ≤ exampleWell κ α (w * α) t := by
  have hα := (abs_nonneg _).trans ht
  have h₁ : w * α * t ≤ |w| * α ^ 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hα, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h₂ : κ * t ^ 2 ≤ |κ| * α ^ 2 :=
    mul_le_mul (le_abs_self κ) (sq_le_sq.mpr (by rwa [abs_of_nonneg hα]))
      (sq_nonneg _) (abs_nonneg _)
  have hn : -1 + w * α * t + κ * t ^ 2 ≤ 0 := by linarith only [h₁, h₂, hsmall]
  unfold exampleWell
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (smoothTransition.nonneg _))
  refine le_trans (mul_one _).symm.le (mul_le_mul_of_nonpos_left ?_ hn)
  exact (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
    (smoothTransition.le_one _)

private theorem exampleWell_smooth (κ α p : ℝ) : ContDiff ℝ ∞ (exampleWell κ α p) := by
  unfold exampleWell
  fun_prop

/-- Parameters κ and α are as in P01. The slope is wα and the tail coefficient d
is chosen once, independently of α. -/
private def examplePotential (κ α d w r : ℝ) : ℝ :=
  exampleWell κ α (w * α) (r - 1) + √α * exampleShoulder r + (-d * α) * exampleTail r

private theorem examplePotential_smooth (κ α d w : ℝ) :
    ContDiff ℝ ∞ (examplePotential κ α d w) :=
  (((exampleWell_smooth κ α (w * α)).comp (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul exampleShoulder_smooth)).add (contDiff_const.mul exampleTail_smooth)

private theorem examplePotential_left {κ α d w r : ℝ} (hr : r ≤ 3 / 2) :
    examplePotential κ α d w r = exampleWell κ α (w * α) (r - 1) := by
  rw [examplePotential, exampleShoulder_zero (.inl hr), exampleTail_zero (by linarith)]
  ring

/-- The cutoff equals one on an open interval about the unit shell. -/
private theorem examplePotential_unit {κ α d w : ℝ} :
    examplePotential κ α d w 1 = -1 ∧ deriv (examplePotential κ α d w) 1 = w * α := by
  let f (r : ℝ) := -1 + w * α * (r - 1) + κ * (r - 1) ^ 2
  have he : examplePotential κ α d w =ᶠ[𝓝 1] f := by
    have hc : Continuous (fun x : ℝ => |(x - 1) / α|) := by fun_prop
    have hn := hc.continuousAt (x := 1) |>.tendsto.eventually_lt_const
      (by norm_num : |((1 : ℝ) - 1) / α| < 1 / 4)
    filter_upwards [gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2), hn] with r hr ht
    rw [examplePotential_left hr.le, exampleWell_near ht.le]
  have h : HasDerivAt f (w * α) 1 := by
    have h' := (hasDerivAt_id' (1 : ℝ)).sub_const 1
    simpa using! (((h'.const_mul (w * α)).const_add (-1)).add ((h'.pow 2).const_mul κ))
  rw [he.eq_of_nhds, he.deriv_eq, h.deriv]
  simp [f]

private theorem examplePotential_middle {κ α d w r : ℝ} (hα : 0 < α)
    (hr : 1 + α / 2 < r) (hr' : r < 2) :
    examplePotential κ α d w =ᶠ[𝓝 r] fun x => √α * exampleShoulder x := by
  filter_upwards [lt_mem_nhds hr, gt_mem_nhds hr'] with x hx hx'
  rw [examplePotential, exampleWell_zero hα (by linarith), exampleTail_zero hx'.le]
  ring

private theorem examplePotential_outer {κ α d w r : ℝ} (hα : 0 < α)
    (hr : 1 + α / 2 < r) (h : r < 3 / 2 ∨ 17 / 10 < r) :
    examplePotential κ α d w =ᶠ[𝓝 r] fun x => -d * α * exampleTail x := by
  have h' : ∀ᶠ x in 𝓝 r, x ≤ 3 / 2 ∨ 17 / 10 ≤ x := by
    rcases h with h | h
    · exact (gt_mem_nhds h).mono fun _ hx => Or.inl hx.le
    · exact (lt_mem_nhds h).mono fun _ hx => Or.inr hx.le
  filter_upwards [lt_mem_nhds hr, h'] with x hx hx'
  rw [examplePotential, exampleWell_zero hα (by linarith), exampleShoulder_zero hx']
  ring

private theorem examplePotential_exact {κ α d w r : ℝ} (hα : 0 < α) (ha : α < 1 / 10)
    (hr : 3 ≤ r) : examplePotential κ α d w r = -d * α * (r ^ 8)⁻¹ := by
  have h := examplePotential_outer (κ := κ) (d := d) (w := w) (r := r)
    hα (by linarith) (Or.inr (by linarith))
  rw [h.eq_of_nhds, exampleTail_exact hr]

private theorem examplePotential_gap {κ α d w : ℝ} (hα : 0 < α) (ha : α < 1 / 10) :
    √α = examplePotential κ α d w (√(8 / 3)) - 3 * examplePotential κ α d w (√3) := by
  have hs : 3 / 2 < √(8 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs' : √(8 / 3) < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h3 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3' : √3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h := @examplePotential_middle κ α d w
  rw [(h hα (by linarith : 1 + α / 2 < √(8 / 3)) hs').eq_of_nhds,
    (h hα (by linarith : 1 + α / 2 < √3) h3').eq_of_nhds,
    exampleShoulder_one, exampleShoulder_zero (Or.inr h3.le)]
  ring

/-- Integral squared radii exclude the shoulder and separate the nonunit shells
from the supporting well. -/
private theorem exampleShell (v : Vec) (hv : 1 < ‖v.val‖) :
    7 / 5 < ‖v.val‖ ∧ (‖v.val‖ < 3 / 2 ∨ 17 / 10 < ‖v.val‖) := by
  obtain ⟨n, hn⟩ := norm_sq_nat v.val v.property.1
  have h : (1 : ℝ) < n := by nlinarith
  have hn' : 1 < n := by exact_mod_cast h
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn') with ht | ht
  · have h₂ : (n : ℝ) = 2 := by exact_mod_cast ht.symm
    exact ⟨by nlinarith, Or.inl (by nlinarith)⟩
  · have h₃ : (3 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt ht
    exact ⟨by nlinarith, Or.inr (by nlinarith)⟩

private theorem exampleStationary {κ α d S : ℝ} (hα : 0 < α) (ha : α < 1 / 10)
    (hS : HasSum (fun v : Vec => ‖v.val‖ * deriv exampleTail ‖v.val‖) S) :
    HasSum (fun v : Vec =>
      ‖v.val‖ * deriv (examplePotential κ α d (d * S / 12)) ‖v.val‖) 0 := by
  let w := d * S / 12
  have ht : exampleTail =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with x hx
    exact exampleTail_zero hx.le
  have hsum := (hasSum_unitShell (w * α)).add (hS.mul_left (-d * α))
  rw [show 12 * (w * α) + -d * α * S = 0 by unfold w; ring] at hsum
  apply hsum.congr_fun
  intro v
  rcases (norm_vec_ge_one v).eq_or_lt with h | h
  · rw [← h, (@examplePotential_unit κ α d w).2, ht.deriv_eq]
    simp
  · obtain ⟨hr, hr'⟩ := exampleShell v h
    have he := @examplePotential_outer κ α d w ‖v.val‖ hα (by linarith) hr'
    rw [he.deriv_eq, deriv_const_mul_field, ite_eq_right h.ne']
    ring

/-- At the middle scale only the shoulder contributes to curvature. -/
private theorem exampleMiddleCurvature {κ α d w H r : ℝ} (hα : 0 < α)
    (hH : |deriv (deriv exampleShoulder) r| ≤ H)
    (hs : α ^ ((1 : ℝ) / 4) * H ≤ 1) (hr : r ∈ Icc (1 + α) (√(7 / 2))) :
    |deriv (deriv (examplePotential κ α d w)) r| ≤ α ^ ((1 : ℝ) / 4) := by
  have h₁ := hr.1
  have h₂ : r < 2 := hr.2.trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have he := @examplePotential_middle κ α d w r hα (by linarith) h₂
  rw [he.deriv.deriv_eq, deriv_const_mul_field', deriv_const_mul_field, abs_mul,
    abs_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow, show (1 : ℝ) / 2 = 1 / 4 + 1 / 4 by norm_num,
    Real.rpow_add hα, mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_mul_of_nonneg_left hH (by positivity)).trans hs

/-- The tail scale d = B⁻¹ absorbs the weighted curvature bound. -/
private theorem exampleOuterCurvature {κ α B w r : ℝ} (hα : 0 < α) (ha : α < 1 / 10)
    (h : |deriv (deriv exampleTail) r| * r ^ 10 ≤ B) (hr : √(7 / 2) ≤ r) :
    |deriv (deriv (examplePotential κ α B⁻¹ w)) r| ≤ α * (r ^ 10)⁻¹ := by
  have hr' : 17 / 10 < r :=
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (17 / 10 : ℝ) ^ 2 < 7 / 2)).trans_le hr
  have hr0 : 0 < r := by linarith
  have hB : 0 ≤ B := le_trans (by positivity) h
  have he := @examplePotential_outer κ α B⁻¹ w r hα (by linarith) (.inr hr')
  rw [he.deriv.deriv_eq, deriv_const_mul_field', deriv_const_mul_field, abs_mul,
    abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hB), abs_of_pos hα,
    le_mul_inv_iff₀ (by positivity), mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B⁻¹ * α)).trans ?_
  rw [mul_comm _ B, ← mul_assoc]
  exact mul_le_of_le_one_left hα.le mul_inv_le_one

/-- Pick one positive threshold for the two smallness requirements. -/
private theorem exampleThreshold (κ w H : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, |α| < a →
      (|w| + |κ|) * α ^ 2 ≤ 1 ∧ α ^ ((1 : ℝ) / 4) * H ≤ 1 := by
  have h₁ : Continuous (fun x : ℝ => (|w| + |κ|) * x ^ 2) := by fun_prop
  have h₂ := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).mul
    (continuous_const (y := H))
  have h := (h₁.continuousAt (x := 0) |>.tendsto.eventually_lt_const
    (by norm_num : (|w| + |κ|) * (0 : ℝ) ^ 2 < 1)).and
    (h₂.continuousAt (x := 0) |>.tendsto.eventually_lt_const
      (by norm_num : (0 : ℝ) ^ ((1 : ℝ) / 4) * H < 1))
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨a, ha, ?_⟩
  intro α hlt
  obtain ⟨hp, hq⟩ := hsmall (y := α) (by rwa [Real.dist_eq, sub_zero])
  exact ⟨hp.le, hq.le⟩

/-- P06. Smooth admissible potentials exist with a common positive coefficient
for the exact negative inverse eighth power starting at radius three. -/
theorem nonemptyProof : nonemptyClaim := by
  intro κ _
  obtain ⟨B, hB, htail⟩ := exampleTail_bound
  obtain ⟨S, hS⟩ := exampleTail_sum
  obtain ⟨H, hH⟩ := exampleShoulder_bound
  let w := B⁻¹ * S / 12
  obtain ⟨a, ha, hsmall⟩ := exampleThreshold κ w H
  refine ⟨a, B⁻¹, ha, by positivity, ?_⟩
  intro α hα hlt
  obtain ⟨ha', hten⟩ := lt_min_iff.mp hlt
  obtain ⟨hp, hq⟩ := hsmall α (by rwa [abs_of_pos hα])
  let V := examplePotential κ α B⁻¹ w
  have hc : ContDiff ℝ ∞ V := examplePotential_smooth _ _ _ _
  have he (r : ℝ) (hr : 3 ≤ r) : V r = -B⁻¹ * α * (r ^ 8)⁻¹ :=
    examplePotential_exact hα hten hr
  obtain ⟨hv, hd⟩ := @examplePotential_unit κ α B⁻¹ w
  refine ⟨V, ?_, contDiff_infty.mp hc, he⟩
  refine ⟨(hc.of_le (by decide)).contDiffOn, ?_, hv, ?_, ?_, ?_, ?_, ?_,
    (examplePotential_gap hα hten).le, exampleStationary hα hten hS⟩
  · intro b _
    have h := (contDiff_infty_iff_deriv.mp hc).2
    exact (h.of_le (by decide)).contDiffOn.absolutelyContinuousOnInterval
  · have h := (tendsto_pow_atTop (α := ℝ) (by decide : 8 ≠ 0)).inv_tendsto_atTop
    have ht : Tendsto (fun r : ℝ => -B⁻¹ * α * (r ^ 8)⁻¹) atTop (𝓝 0) := by
      simpa using (h.const_mul (-B⁻¹ * α))
    exact ht.congr' ((eventually_ge_atTop 3).mono fun r hr => (he r hr).symm)
  · rintro r ⟨_, hr⟩
    unfold V
    rw [examplePotential_left (by linarith), exampleWell_core hα (by linarith)]
  · intro t ht
    have hu := (abs_le.mp ht).2
    unfold V
    rw [hd, examplePotential_left (by linarith), add_sub_cancel_left]
    exact exampleWell_lower hp ht
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hlow : 1 ≤ r := (le_add_of_nonneg_right hα.le).trans hr.1
    have hhigh : r ≤ 2 := hr.2.trans (Real.sqrt_le_iff.mpr (by norm_num))
    exact exampleMiddleCurvature hα (hH r ⟨hlow, hhigh⟩) hq hr
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr' : 1 ≤ r := (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 7 / 2)).trans hr
    exact exampleOuterCurvature hα hten (htail r hr').2 hr

end Fcc
