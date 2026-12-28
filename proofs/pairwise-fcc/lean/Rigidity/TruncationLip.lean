/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.TruncationDefs

/-!
# Lipschitz truncation: `u` is Lipschitz off the bad set

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

/-! ### Lebesgue differentiation along cubes -/

lemma measureReal_cube (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube x r) = (2 * r) ^ n := by
  rw [measureReal_def, volume_cube_toReal x hr]

lemma volume_cube_lt_top (x : E n) (r : ℝ) : volume (cube x r) < ⊤ := by
  rw [volume_cube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

lemma closedBall_subset_cube [NeZero n] (x : E n) {ρ : ℝ} (hρ : 0 < ρ) :
    closedBall x (n * ρ) ⊆ cube x (2 * n * ρ) := by
  intro y hy i
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have h1 := abs_apply_sub_le y x i
  rw [mem_closedBall, dist_eq_norm] at hy
  nlinarith

lemma cube_subset_closedBall (x : E n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cube x ρ ⊆ closedBall x (n * ρ) := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  exact norm_le_of_forall_abs_le _ hρ fun i => by simpa using (hy i).le

/-- Comparison of a cube average with a ball average of `‖v - v x‖`. -/
lemma abs_cube_average_sub_le [NeZero n] {v : E n → ℝ} (hv : LocallyIntegrable v volume)
    (x : E n) {ρ : ℝ} (hρ : 0 < ρ) :
    |(⨍ y in cube x ρ, v y) - v x| ≤
      (2 * n) ^ n * ⨍ y in closedBall x (n * ρ), ‖v y - v x‖ := by
  set Q := cube x ρ
  set B := closedBall x (n * ρ)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hQ : volume.real Q = (2 * ρ) ^ n := measureReal_cube x hρ.le
  have hQpos : 0 < volume.real Q := by rw [hQ]; positivity
  have hBQ : B ⊆ cube x (2 * n * ρ) := closedBall_subset_cube x hρ
  have hB : volume.real B ≤ (2 * (2 * n * ρ)) ^ n := by
    rw [← measureReal_cube x (by positivity)]
    exact measureReal_mono hBQ (volume_cube_lt_top _ _).ne
  have hBint : IntegrableOn v B := hv.integrableOn_isCompact (isCompact_closedBall _ _)
  have hQB : Q ⊆ B := cube_subset_closedBall x hρ.le
  have hQint : IntegrableOn v Q := hBint.mono_set hQB
  have hQfin : volume Q ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have e1 : (⨍ y in Q, v y) - v x = (volume.real Q)⁻¹ * ∫ y in Q, (v y - v x) := by
    rw [integral_sub hQint (integrableOn_const hQfin), setIntegral_const, setAverage_eq,
      smul_eq_mul,
      smul_eq_mul]
    field_simp
  have h2 : |∫ y in Q, (v y - v x)| ≤ ∫ y in B, ‖v y - v x‖ := by
    simp_rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall hQB)
    · exact (hBint.sub (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).norm
    · exact Eventually.of_forall fun y => abs_nonneg _
  have e3 : ∫ y in B, ‖v y - v x‖ = volume.real B * ⨍ y in B, ‖v y - v x‖ := by
    rw [setAverage_eq, smul_eq_mul]
    rcases (measureReal_nonneg (μ := volume) (s := B)).eq_or_lt with h | h
    · rw [← h, Measure.restrict_eq_zero.2]
      · simp
      · rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h
        rcases h with h | h
        · exact h
        · exact absurd h (isCompact_closedBall _ _).measure_lt_top.ne
    · field_simp
  have hav : 0 ≤ ⨍ y in B, ‖v y - v x‖ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
  rw [e1, abs_mul, abs_inv, abs_of_pos hQpos]
  calc (volume.real Q)⁻¹ * |∫ y in Q, (v y - v x)|
      ≤ (volume.real Q)⁻¹ * (volume.real B * ⨍ y in B, ‖v y - v x‖) := by
        rw [← e3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (volume.real Q)⁻¹ * ((2 * (2 * n * ρ)) ^ n * ⨍ y in B, ‖v y - v x‖) := by
        gcongr
    _ = (2 * n) ^ n * ⨍ y in B, ‖v y - v x‖ := by
        rw [hQ, show (2 * (2 * (n : ℝ) * ρ)) ^ n = (2 * n) ^ n * (2 * ρ) ^ n by
          rw [← mul_pow]; congr 1; ring]
        field_simp

/-- Lebesgue differentiation theorem along concentric cubes. -/
lemma ae_tendsto_cube_average [NeZero n] {v : E n → ℝ} (hv : LocallyIntegrable v volume) :
    ∀ᵐ x ∂(volume : Measure (E n)),
      Tendsto (fun ρ => ⨍ y in cube x ρ, v y) (𝓝[>] 0) (𝓝 (v x)) := by
  filter_upwards
    [(Besicovitch.vitaliFamily (volume : Measure (E n))).ae_tendsto_average_norm_sub hv]
    with x hx
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hlin : Tendsto (fun ρ : ℝ => (n : ℝ) * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => (n : ℝ) * ρ) (𝓝 0) (𝓝 ((n : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mul_pos hn hρ
  have h1 := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hlin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun ρ : ℝ => (2 * (n : ℝ)) ^ n *
      ⨍ y in closedBall x (n * ρ), ‖v y - v x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul ((2 * (n : ℝ)) ^ n)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Real.norm_eq_abs]
  exact abs_cube_average_sub_le hv x hρ


/-- If `u` is integrable on `Ω ∩ cube x r0` for every `x ∈ Ω`, then `Ω.indicator u` is locally
integrable on the whole space. -/
lemma locallyIntegrable_indicator {Ω : Set (E n)} (hΩ : IsOpen Ω) {r0 : ℝ} (hr0 : 0 < r0)
    {u : E n → ℝ} (hu : ∀ x ∈ Ω, IntegrableOn u (Ω ∩ cube x r0)) :
    LocallyIntegrable (Ω.indicator u) volume := by
  intro z
  refine ⟨cube z (r0 / 2), (isOpen_cube z _).mem_nhds fun i => by simp [hr0], ?_⟩
  rw [IntegrableOn, integrable_indicator_iff hΩ.measurableSet, IntegrableOn,
    Measure.restrict_restrict hΩ.measurableSet]
  rcases (Ω ∩ cube z (r0 / 2)).eq_empty_or_nonempty with h | ⟨w, hwΩ, hw⟩
  · rw [h]; exact integrableOn_empty
  · refine (hu w hwΩ).mono_set fun y ⟨hyΩ, hy⟩ => ⟨hyΩ, fun i => ?_⟩
    have h1 := hy i
    have h2 := hw i
    calc |y i - w i| = |(y i - z i) - (w i - z i)| := by ring_nf
      _ ≤ |y i - z i| + |w i - z i| := abs_sub _ _
      _ < r0 := by linarith

/-- For `x ∈ Ω` open, Lebesgue points of `Ω.indicator u` along cubes give convergence of the
relative averages `⨍_{Ω ∩ cube x ρ} u` to `u x`. -/
lemma tendsto_average_inter_cube {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → ℝ} {x : E n}
    (hxΩ : x ∈ Ω)
    (hx : Tendsto (fun ρ => ⨍ y in cube x ρ, Ω.indicator u y) (𝓝[>] 0)
      (𝓝 (Ω.indicator u x))) :
    Tendsto (fun ρ => ⨍ y in Ω ∩ cube x ρ, u y) (𝓝[>] 0) (𝓝 (u x)) := by
  rw [indicator_of_mem hxΩ] at hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (n + 1) by positivity)] with ρ hρ
  have hsub : cube x ρ ⊆ Ω := by
    refine (cube_subset_closedBall x hρ.1.le).trans (Subset.trans ?_ hball)
    refine closedBall_subset_ball ?_
    have := (lt_div_iff₀ hn).1 hρ.2
    nlinarith [hρ.1]
  rw [inter_eq_right.2 hsub, setAverage_eq, setAverage_eq,
    setIntegral_congr_fun (measurableSet_cube x ρ) fun y hy => indicator_of_mem (hsub hy) u]

/-! ### Comparison of averages -/

lemma abs_sub_rpow_le {p : ℝ} (hp : 0 ≤ p) (α c d : ℝ) :
    |c - d| ^ p ≤ 2 ^ p * (|α - c| ^ p + |α - d| ^ p) := by
  have h1 : |c - d| ≤ 2 * max |α - c| |α - d| := by
    calc |c - d| = |(α - d) - (α - c)| := by ring_nf
      _ ≤ |α - d| + |α - c| := abs_sub _ _
      _ ≤ 2 * max |α - c| |α - d| := by
        linarith [le_max_left |α - c| |α - d|, le_max_right |α - c| |α - d|]
  refine (Real.rpow_le_rpow (abs_nonneg _) h1 hp).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := Real.rpow_nonneg (abs_nonneg (α - c)) p
  have h3 := Real.rpow_nonneg (abs_nonneg (α - d)) p
  rcases le_total |α - c| |α - d| with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma integrableOn_abs_sub_rpow {S : Set (E n)} (hS : volume S ≠ ⊤) {u : E n → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p) (volume.restrict S)) (a : ℝ) :
    IntegrableOn (fun z => |u z - a| ^ p) S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  have h := (hu.sub (memLp_const a)).integrable_norm_rpow
    (by simp; linarith) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  simp only [Real.norm_eq_abs, Pi.sub_apply] at h
  exact h

/-- Dyadic telescoping. -/
lemma abs_lim_sub_le_of_dyadic (a : ℕ → ℝ) {C r L : ℝ} (hCr : 0 ≤ C * r)
    (h : ∀ k : ℕ, |a k - a (k + 1)| ≤ C * (r / 2 ^ k)) (hL : Tendsto a atTop (𝓝 L)) :
    |L - a 0| ≤ 2 * C * r := by
  have key : ∀ k : ℕ, |a k - a 0| ≤ C * r * (2 - 2 / 2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |a (k + 1) - a 0| = |(a k - a 0) - (a k - a (k + 1))| := by ring_nf
        _ ≤ |a k - a 0| + |a k - a (k + 1)| := abs_sub _ _
        _ ≤ C * r * (2 - 2 / 2 ^ k) + C * (r / 2 ^ k) := add_le_add ih (h k)
        _ = C * r * (2 - 2 / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp; ring
  have hlim : Tendsto (fun k => |a k - a 0|) atTop (𝓝 |L - a 0|) :=
    (hL.sub tendsto_const_nhds).abs
  refine le_of_tendsto' hlim fun k => (key k).trans ?_
  have : 0 ≤ C * r * (2 / 2 ^ k) := mul_nonneg hCr (by positivity)
  nlinarith


lemma measureReal_inter_cube_le (Ω : Set (E n)) (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Ω ∩ cube x r) ≤ (2 * r) ^ n := by
  rw [← measureReal_cube x hr]
  exact measureReal_mono inter_subset_right (volume_cube_lt_top _ _).ne

/-- Points outside the bad set satisfy the reverse maximal function bound. -/
lemma integral_le_of_not_mem_badSet {Ω : Set (E n)} {g : E n → ℝ} {r0 t : ℝ} {x : E n}
    (hxΩ : x ∈ Ω) (hx : x ∉ badSet Ω g r0 t) {r : ℝ} (hr : r ∈ Ioc 0 r0) :
    ∫ y in Ω ∩ cube x r, g y ≤ t * volume.real (Ω ∩ cube x r) := by
  by_contra h
  exact hx ⟨hxΩ, r, hr, not_le.1 h⟩

/-- **Comparison of averages** (`p`-th power form). If the cube `cube m (r/2)` (`m ∈ Ω`) lies in
both `cube x r` and `cube y r'`, `r' ≤ r ≤ r0`, and `x, y` are good points, then the averages of
`u` on `Ω ∩ cube x r` and on `Ω ∩ cube y r'` differ by at most `C t^{1/p} r` (in `p`-th power). -/
lemma abs_average_sub_rpow_le {Ω : Set (E n)} (hΩ : IsOpen Ω) {r0 : ℝ}
    (hdens : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, r ^ n ≤ volume.real (Ω ∩ cube x r))
    {u g : E n → ℝ} {p : ℝ} (hp : 1 ≤ p) {CP : ℝ} (hCP : 0 ≤ CP)
    (hu : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ cube x r)))
    (hP : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0,
        ∫ y in Ω ∩ cube x r, |u y - ⨍ z in Ω ∩ cube x r, u z| ^ p ≤
          CP * r ^ p * ∫ y in Ω ∩ cube x r, g y)
    {t : ℝ} (ht : 0 ≤ t) {x y m : E n} (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω) (hmΩ : m ∈ Ω)
    (hx : x ∉ badSet Ω g r0 t) (hy : y ∉ badSet Ω g r0 t) {r r' : ℝ} (hr' : 0 < r')
    (hrr' : r' ≤ r) (hr0 : r ≤ r0) (hmx : cube m (r / 2) ⊆ cube x r)
    (hmy : cube m (r / 2) ⊆ cube y r') :
    |(⨍ z in Ω ∩ cube x r, u z) - ⨍ z in Ω ∩ cube y r', u z| ^ p ≤
      2 ^ p * 2 * 4 ^ n * (CP * t * r ^ p) := by
  set a := ⨍ z in Ω ∩ cube x r, u z
  set b := ⨍ z in Ω ∩ cube y r', u z
  set S1 := Ω ∩ cube x r
  set S2 := Ω ∩ cube y r'
  set I := Ω ∩ cube m (r / 2)
  have hr : 0 < r := hr'.trans_le hrr'
  have hp0 : 0 ≤ p := by linarith
  have hrI : r ∈ Ioc 0 r0 := ⟨hr, hr0⟩
  have hrI' : r' ∈ Ioc 0 r0 := ⟨hr', hrr'.trans hr0⟩
  have hI1 : I ⊆ S1 := inter_subset_inter_right _ hmx
  have hI2 : I ⊆ S2 := inter_subset_inter_right _ hmy
  have hfin : ∀ z s, volume (Ω ∩ cube z s) ≠ ⊤ := fun z s =>
    (measure_mono inter_subset_right).trans_lt (volume_cube_lt_top z s) |>.ne
  have f1 : IntegrableOn (fun z => |u z - a| ^ p) S1 :=
    integrableOn_abs_sub_rpow (hfin _ _) hp (hu x hxΩ r hrI) a
  have f2 : IntegrableOn (fun z => |u z - b| ^ p) S2 :=
    integrableOn_abs_sub_rpow (hfin _ _) hp (hu y hyΩ r' hrI') b
  have hIvol : (r / 2) ^ n ≤ volume.real I :=
    hdens m hmΩ (r / 2) ⟨by positivity, by linarith⟩
  have hS1 := measureReal_inter_cube_le Ω x hr.le
  have hS2 : volume.real S2 ≤ (2 * r) ^ n :=
    (measureReal_inter_cube_le Ω y hr'.le).trans (by gcongr)
  have hg1 := integral_le_of_not_mem_badSet hxΩ hx hrI
  have hg2 := integral_le_of_not_mem_badSet hyΩ hy hrI'
  have hP1 := hP x hxΩ r hrI
  have hP2 := hP y hyΩ r' hrI'
  have hrp : r' ^ p ≤ r ^ p := Real.rpow_le_rpow hr'.le hrr' hp0
  have hr'p : 0 ≤ r' ^ p := Real.rpow_nonneg hr'.le p
  have hW : 0 ≤ CP * t * r ^ p := by positivity
  set X := |a - b| ^ p
  have hmain : volume.real I * X ≤ 2 ^ p * 2 * (CP * t * r ^ p) * (2 * r) ^ n := by
    have hIint : IntegrableOn (fun z => 2 ^ p * (|u z - a| ^ p + |u z - b| ^ p)) I :=
      ((f1.mono_set hI1).add (f2.mono_set hI2)).const_mul _
    have hmeas : MeasurableSet I := hΩ.measurableSet.inter (measurableSet_cube _ _)
    calc volume.real I * X = ∫ _ in I, X := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in I, 2 ^ p * (|u z - a| ^ p + |u z - b| ^ p) :=
          setIntegral_mono (integrableOn_const (hfin _ _)) hIint
            fun z => abs_sub_rpow_le hp0 (u z) a b
      _ = 2 ^ p * ((∫ z in I, |u z - a| ^ p) + ∫ z in I, |u z - b| ^ p) := by
          rw [integral_const_mul, integral_add (f1.mono_set hI1) (f2.mono_set hI2)]
      _ ≤ 2 ^ p * ((∫ z in S1, |u z - a| ^ p) + ∫ z in S2, |u z - b| ^ p) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact setIntegral_mono_set f1 (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall hI1)
          · exact setIntegral_mono_set f2 (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall hI2)
      _ ≤ 2 ^ p * (CP * r ^ p * (t * volume.real S1) + CP * r' ^ p * (t * volume.real S2)) := by
          gcongr
          · exact hP1.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
          · exact hP2.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
      _ ≤ 2 ^ p * (CP * r ^ p * (t * (2 * r) ^ n) + CP * r ^ p * (t * (2 * r) ^ n)) := by
          gcongr
      _ = 2 ^ p * 2 * (CP * t * r ^ p) * (2 * r) ^ n := by ring
  have h4 : (2 * r) ^ n = 4 ^ n * (r / 2) ^ n := by rw [← mul_pow]; congr 1; ring
  have hXnn : 0 ≤ X := by positivity
  have hpos : 0 < (r / 2) ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (r / 2) ^ n * X ≤ volume.real I * X := mul_le_mul_of_nonneg_right hIvol hXnn
    _ ≤ _ := hmain
    _ = (r / 2) ^ n * (2 ^ p * 2 * 4 ^ n * (CP * t * r ^ p)) := by rw [h4]; ring


/-- **Comparison of averages.** See `abs_average_sub_rpow_le`. -/
lemma abs_average_sub_le {Ω : Set (E n)} (hΩ : IsOpen Ω) {r0 : ℝ}
    (hdens : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, r ^ n ≤ volume.real (Ω ∩ cube x r))
    {u g : E n → ℝ} {p : ℝ} (hp : 1 ≤ p) {CP : ℝ} (hCP : 0 ≤ CP)
    (hu : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ cube x r)))
    (hP : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0,
        ∫ y in Ω ∩ cube x r, |u y - ⨍ z in Ω ∩ cube x r, u z| ^ p ≤
          CP * r ^ p * ∫ y in Ω ∩ cube x r, g y)
    {t : ℝ} (ht : 0 ≤ t) {x y m : E n} (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω) (hmΩ : m ∈ Ω)
    (hx : x ∉ badSet Ω g r0 t) (hy : y ∉ badSet Ω g r0 t) {r r' : ℝ} (hr' : 0 < r')
    (hrr' : r' ≤ r) (hr0 : r ≤ r0) (hmx : cube m (r / 2) ⊆ cube x r)
    (hmy : cube m (r / 2) ⊆ cube y r') :
    |(⨍ z in Ω ∩ cube x r, u z) - ⨍ z in Ω ∩ cube y r', u z| ≤
      (2 ^ p * 2 * 4 ^ n * CP) ^ (1 / p) * t ^ (1 / p) * r := by
  have h := abs_average_sub_rpow_le hΩ hdens hp hCP hu hP ht hxΩ hyΩ hmΩ hx hy hr' hrr' hr0
    hmx hmy
  have hr : 0 < r := hr'.trans_le hrr'
  have hp0 : 0 < p := by linarith
  calc _ = (|(⨍ z in Ω ∩ cube x r, u z) - ⨍ z in Ω ∩ cube y r', u z| ^ p) ^ (1 / p) := by
        rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp0.ne']
    _ ≤ (2 ^ p * 2 * 4 ^ n * (CP * t * r ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = (2 ^ p * 2 * 4 ^ n * CP) ^ (1 / p) * t ^ (1 / p) * r := by
        rw [show (2 : ℝ) ^ p * 2 * 4 ^ n * (CP * t * r ^ p) = (2 ^ p * 2 * 4 ^ n * CP) * t * r ^ p
          by ring, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) ht, ← Real.rpow_mul hr.le, mul_one_div_cancel hp0.ne',
          Real.rpow_one]

lemma tendsto_dyadic {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => r / 2 ^ k) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨?_, Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- **Lipschitz bound off the bad set.** Let `Ω` be open and convex, with
`|Ω ∩ cube x r| ≥ rⁿ` and a uniform `L^p` Poincaré inequality on `Ω ∩ cube x r` (constant `CP`,
"gradient" `g = |Du|^p`) for `x ∈ Ω`, `r ∈ (0, r0]`. Then, up to a null set `N`, `u` is
`K t^{1/p}`-Lipschitz on `Ω \ badSet Ω g r0 t` for pairs of points at sup-distance `≤ r0`,
with `K = K(n, p, CP)`.
Proof: comparison of averages on `Ω ∩ cube x r` and `Ω ∩ cube y r` (they share
`Ω ∩ cube ((x+y)/2) (r/2)`), dyadic telescoping, Lebesgue differentiation. -/
theorem lipschitz_off_badSet [NeZero n] {p : ℝ} (hp : 1 ≤ p) {CP : ℝ} (hCP : 0 ≤ CP) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Set (E n)), IsOpen Ω → Convex ℝ Ω → ∀ (r0 : ℝ), 0 < r0 →
      (∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, r ^ n ≤ volume.real (Ω ∩ cube x r)) →
      ∀ (u g : E n → ℝ),
      (∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ cube x r))) →
      (∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, IntegrableOn g (Ω ∩ cube x r)) →
      (∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0,
        ∫ y in Ω ∩ cube x r, |u y - ⨍ z in Ω ∩ cube x r, u z| ^ p ≤
          CP * r ^ p * ∫ y in Ω ∩ cube x r, g y) →
      ∀ (t : ℝ), 0 < t →
      ∃ N : Set (E n), volume N = 0 ∧
        ∀ x ∈ Ω \ (badSet Ω g r0 t ∪ N), ∀ y ∈ Ω \ (badSet Ω g r0 t ∪ N),
          (∀ i, |x i - y i| ≤ r0) → |u x - u y| ≤ K * t ^ (1 / p) * dist x y := by
  refine ⟨5 * (2 ^ p * 2 * 4 ^ n * CP) ^ (1 / p), by positivity, ?_⟩
  intro Ω hΩ hconv r0 hr0 hdens u g hu hg hP t ht
  set C1 := (2 ^ p * 2 * 4 ^ n * CP) ^ (1 / p)
  set τ := t ^ (1 / p)
  have hC1 : 0 ≤ C1 := by positivity
  have hτ : 0 ≤ τ := by positivity
  have huint : ∀ x ∈ Ω, IntegrableOn u (Ω ∩ cube x r0) := by
    intro x hx
    have hfin : volume (Ω ∩ cube x r0) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt (volume_cube_lt_top x r0) |>.ne
    have : IsFiniteMeasure (volume.restrict (Ω ∩ cube x r0)) := isFiniteMeasure_restrict.2 hfin
    exact (hu x hx r0 ⟨hr0, le_rfl⟩).integrable (ENNReal.one_le_ofReal.2 hp)
  have hloc := locallyIntegrable_indicator hΩ hr0 huint
  set N := {x | ¬ Tendsto (fun ρ => ⨍ y in cube x ρ, Ω.indicator u y) (𝓝[>] 0)
    (𝓝 (Ω.indicator u x))}
  have hN : volume N = 0 := ae_iff.1 (ae_tendsto_cube_average hloc)
  refine ⟨N, hN, ?_⟩
  -- distance of `u x` from the averages at good Lebesgue points
  have hgood : ∀ x ∈ Ω \ (badSet Ω g r0 t ∪ N), ∀ r ∈ Ioc 0 r0,
      |u x - ⨍ z in Ω ∩ cube x r, u z| ≤ 2 * (C1 * τ) * r := by
    intro x hx r hr
    have hxΩ : x ∈ Ω := hx.1
    have hxB : x ∉ badSet Ω g r0 t := fun h => hx.2 (Or.inl h)
    have hxN : Tendsto (fun ρ => ⨍ y in cube x ρ, Ω.indicator u y) (𝓝[>] 0)
        (𝓝 (Ω.indicator u x)) := by
      by_contra h; exact hx.2 (Or.inr h)
    have hT := (tendsto_average_inter_cube hΩ hxΩ hxN).comp (tendsto_dyadic hr.1)
    have := abs_lim_sub_le_of_dyadic (fun k : ℕ => ⨍ z in Ω ∩ cube x (r / 2 ^ k), u z)
      (C := C1 * τ) (r := r) (mul_nonneg (by positivity) hr.1.le) (fun k => ?_) hT
    · simpa using this
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have e : r / 2 ^ (k + 1) = r / 2 ^ k / 2 := by rw [pow_succ]; field_simp
    refine abs_average_sub_le hΩ hdens hp hCP hu hP ht.le hxΩ hxΩ hxΩ hxB hxB ?_ ?_ ?_
      (cube_mono x (by linarith [div_pos hr.1 h2k])) (cube_mono x e.ge) |>.trans_eq (by ring)
    · exact div_pos hr.1 (by positivity)
    · rw [e]; linarith [div_pos hr.1 h2k]
    · exact (div_le_self hr.1.le (one_le_pow₀ one_le_two)).trans hr.2
  intro x hx y hy hxy
  by_cases hxy' : x = y
  · subst hxy'; simp only [sub_self, abs_zero, dist_self, mul_zero, le_refl]
  set r := min r0 (dist x y)
  have hr : 0 < r := lt_min hr0 (dist_pos.2 hxy')
  have hrI : r ∈ Ioc 0 r0 := ⟨hr, min_le_left _ _⟩
  have hcoord : ∀ i, |x i - y i| ≤ r := fun i =>
    le_min (hxy i) ((abs_apply_sub_le x y i).trans (dist_eq_norm x y).ge)
  set m : E n := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmΩ : m ∈ Ω := hconv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hmi : ∀ i, m i = (x i + y i) / 2 := fun i => by simp [m]; ring
  have hmx : cube m (r / 2) ⊆ cube x r := by
    intro z hz i
    have h1 := abs_lt.1 (hz i)
    have h2 := abs_le.1 (hcoord i)
    rw [hmi] at h1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hmy : cube m (r / 2) ⊆ cube y r := by
    intro z hz i
    have h1 := abs_lt.1 (hz i)
    have h2 := abs_le.1 (hcoord i)
    rw [hmi] at h1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hxB : x ∉ badSet Ω g r0 t := fun h => hx.2 (Or.inl h)
  have hyB : y ∉ badSet Ω g r0 t := fun h => hy.2 (Or.inl h)
  have h1 := hgood x hx r hrI
  have h2 := hgood y hy r hrI
  have h3 := abs_average_sub_le hΩ hdens hp hCP hu hP ht.le hx.1 hy.1 hmΩ hxB hyB hr le_rfl
    hrI.2 hmx hmy
  have hrd : r ≤ dist x y := min_le_right _ _
  calc |u x - u y| ≤ |u x - ⨍ z in Ω ∩ cube x r, u z| +
        |(⨍ z in Ω ∩ cube x r, u z) - ⨍ z in Ω ∩ cube y r, u z| +
        |u y - ⨍ z in Ω ∩ cube y r, u z| := by
        have := abs_sub_le (u x) (⨍ z in Ω ∩ cube x r, u z) (u y)
        have := abs_sub_le (⨍ z in Ω ∩ cube x r, u z) (⨍ z in Ω ∩ cube y r, u z) (u y)
        rw [abs_sub_comm (⨍ z in Ω ∩ cube y r, u z) (u y)] at this
        linarith
    _ ≤ 5 * C1 * τ * r := by linarith
    _ ≤ 5 * C1 * τ * dist x y := by gcongr

end Rigidity.Truncation
