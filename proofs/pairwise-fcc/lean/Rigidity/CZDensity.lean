-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZInterpolation

/-!
# Calderón–Zygmund, step 6′: from step functions to `L² ∩ L^p`

`LpGood P p C f` is the estimate `‖ |Pf|₁ ‖_p ≤ C ‖ |f|₁ ‖_p`.  It holds for dyadic step functions
(`lpGood_stepFn`, from `lintegral_rpow_nrm1_le`), and it passes to limits
(`lpGood_of_approx`): if `f ∈ L²` can be approximated simultaneously in `L²` and in `L^p` by fields
with the estimate, then `f` has it (`P g_k → P f` in `L²`, hence a.e. along a subsequence, and
Fatou).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open Rigidity.Whitney
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

/-- The estimate `‖ |Pf|₁ ‖_p ≤ C ‖ |f|₁ ‖_p`. -/
def LpGood (P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)) (p C : ℝ) (f : Fin n → E n → ℝ) :
    Prop :=
  eLpNorm (nrm1 (P f)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C * eLpNorm (nrm1 f) (ENNReal.ofReal p) volume

lemma lintegral_ofReal_rpow_eq {h : E n → ℝ} (hm : AEStronglyMeasurable h) (h0 : ∀ x, 0 ≤ h x)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (h x ^ p) = eLpNorm h (ENNReal.ofReal p) volume ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_of_nonneg (h0 x), ENNReal.ofReal_rpow_of_nonneg (h0 x) hp.le]

/-- `A^p ≤ C B^p ⇒ A ≤ C^{1/p} B`. -/
lemma le_of_rpow_le {A B : ℝ≥0∞} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (h : A ^ p ≤ ENNReal.ofReal C * B ^ p) : A ≤ ENNReal.ofReal (C ^ (1 / p)) * B := by
  have h1 := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hC
      (by positivity)] at h1

/-- The constant `C(n,p)` of the `L^p` estimate, `1 < p < 2`. -/
def lpConst (n : ℕ) (p : ℝ) : ℝ := interpConst n p ^ (1 / p)

/-- **The estimate on step functions**, `1 < p < 2`. -/
theorem lpGood_stepFn [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (k₀ : ℤ)
    (M : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → Fin n → ℝ) :
    LpGood P p (lpConst n p) (stepFn k₀ M c) := by
  have hp : 0 < p := by linarith
  have h := lintegral_rpow_nrm1_le (k₀ := k₀) (M := M) (c := c) hP hp1 hp2
  rw [lintegral_ofReal_rpow_eq (aestronglyMeasurable_nrm1 fun i =>
      (hP.memLp _ (fun j => stepFn_memLp 2 j) i).aestronglyMeasurable) (nrm1_nonneg _) hp,
    lintegral_ofReal_rpow_eq (aestronglyMeasurable_nrm1 fun i =>
      (stepFn_memLp 2 i).aestronglyMeasurable) (nrm1_nonneg _) hp] at h
  have hC : 0 ≤ interpConst n p := by
    have := weakConst_nonneg n
    unfold interpConst
    have : 0 < p - 1 := by linarith
    have : 0 < 2 - p := by linarith
    positivity
  exact le_of_rpow_le hC hp h

/-! ### Passing to the limit -/

lemma nrm1_add_le (F G : Fin n → E n → ℝ) (x : E n) :
    nrm1 (fun i x => F i x + G i x) x ≤ nrm1 F x + nrm1 G x := by
  unfold nrm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma abs_nrm1_sub_le (F G : Fin n → E n → ℝ) (x : E n) :
    |nrm1 F x - nrm1 G x| ≤ nrm1 (fun i x => F i x - G i x) x := by
  unfold nrm1
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- **Closure of the estimate under simultaneous `L²` and `L^p` approximation.** -/
theorem lpGood_of_approx {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)} (hP : IsHelmholtz P)
    {p C : ℝ} (hp : 1 ≤ p) {f : Fin n → E n → ℝ} (hf : IsL2 f)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : Fin n → E n → ℝ, IsL2 g ∧ LpGood P p C g ∧
      ∫ x, ∑ i, (g i x - f i x) ^ 2 ≤ ε ∧
      eLpNorm (nrm1 fun i x => g i x - f i x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε) :
    LpGood P p C f := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  choose g hgL2 hgood hg2 hgp using fun k : ℕ => happrox (1 / ((k : ℝ) + 1)) (by positivity)
  set d : ℕ → Fin n → E n → ℝ := fun k i x => g k i x - f i x with hd
  have hdL2 : ∀ k, IsL2 (d k) := fun k i => (hgL2 k i).sub (hf i)
  -- `P g_k = P f + P d_k`
  have hPg : ∀ k, ∀ᵐ x, ∀ i, P (g k) i x = P f i x + P (d k) i x := by
    intro k
    have hgeq : g k = f + d k := by
      funext i x
      simp [hd]
    refine ae_all_iff.2 fun i => ?_
    rw [hgeq]
    filter_upwards [hP.add f (d k) hf (hdL2 k) i] with x hx
    rw [hx, Pi.add_apply]
  -- `P d_k → 0` in measure
  have hmeas : TendstoInMeasure volume (fun k => nrm1 (P (d k))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
    set δ := ε.toReal with hδ
    have hδ0 : 0 < δ := ENNReal.toReal_pos hε.ne' hεt
    have hbound : ∀ k, volume {x | ε ≤ edist (nrm1 (P (d k)) x) 0} ≤
        ENNReal.ofReal ((n : ℝ) * (1 / ((k : ℝ) + 1)) / (δ / 2) ^ 2) := by
      intro k
      refine (measure_mono (Set.ofPred_subset_ofPred_of_imp
        fun x (hx : ε ≤ edist (nrm1 (P (d k)) x) 0) => ?_)).trans
        ((volume_lt_nrm1_le (hP.memLp _ (hdL2 k)) (by positivity : 0 < δ / 2)).trans
          (ENNReal.ofReal_le_ofReal ?_))
      · rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (nrm1_nonneg _ x),
          ENNReal.le_ofReal_iff_toReal_le hεt (nrm1_nonneg _ x)] at hx
        linarith
      · gcongr
        exact (hP.norm_le _ (hdL2 k)).trans (hg2 k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => bot_le)
      hbound
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((this.const_mul (n : ℝ)).div_const ((δ / 2) ^ 2))
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  -- a.e. convergence of `|P g_k|₁`
  have hlim : ∀ᵐ x, Tendsto (fun k => nrm1 (P (g (ns k))) x) atTop (𝓝 (nrm1 (P f) x)) := by
    filter_upwards [hae, ae_all_iff.2 fun k => hPg (ns k)] with x hx hx2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hx
    rw [Real.dist_eq]
    refine (abs_nrm1_sub_le _ _ x).trans (le_of_eq ?_)
    unfold nrm1
    refine Finset.sum_congr rfl fun i _ => ?_
    change |P (g (ns k)) i x - P f i x| = |P (d (ns k)) i x|
    rw [hx2 k i, add_sub_cancel_left]
  have hmP : ∀ k, AEStronglyMeasurable (nrm1 (P (g (ns k)))) := fun k =>
    aestronglyMeasurable_nrm1 fun i => (hP.memLp _ (hgL2 (ns k)) i).aestronglyMeasurable
  have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) hmP (nrm1 (P f))
    (aestronglyMeasurable_nrm1 fun i => (hP.memLp _ hf i).aestronglyMeasurable) hlim
  -- the bound along the sequence
  set A := eLpNorm (nrm1 f) (ENNReal.ofReal p) volume
  have h2 : ∀ k, eLpNorm (nrm1 (P (g (ns k)))) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * (A + ENNReal.ofReal (1 / ((ns k : ℝ) + 1))) := by
    intro k
    refine (hgood (ns k)).trans (mul_le_mul' le_rfl ?_)
    have hpt : ∀ x, ‖nrm1 (g (ns k)) x‖ ≤ ‖nrm1 f x + nrm1 (d (ns k)) x‖ := by
      intro x
      rw [Real.norm_of_nonneg (nrm1_nonneg _ x),
        Real.norm_of_nonneg (add_nonneg (nrm1_nonneg _ x) (nrm1_nonneg _ x))]
      have := nrm1_add_le f (d (ns k)) x
      simp only [hd, add_sub_cancel] at this
      exact this
    refine (eLpNorm_mono (aestronglyMeasurable_nrm1 fun i => (hgL2 (ns k) i).aestronglyMeasurable)
      hpt).trans ((eLpNorm_add_le (f := nrm1 f) (g := nrm1 (d (ns k))) hp1).trans ?_)
    exact add_le_add le_rfl (hgp (ns k))
  have h3 : Tendsto (fun k => ENNReal.ofReal C * (A + ENNReal.ofReal (1 / ((ns k : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal C * A)) := by
    have t1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((ns k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop)
    have t2 := (tendsto_const_nhds (x := A)).add t1
    rw [add_zero] at t2
    exact ENNReal.Tendsto.const_mul t2 (Or.inr ENNReal.ofReal_ne_top)
  calc eLpNorm (nrm1 (P f)) (ENNReal.ofReal p) volume
      ≤ atTop.liminf fun k => eLpNorm (nrm1 (P (g (ns k)))) (ENNReal.ofReal p) volume := h1
    _ ≤ atTop.liminf fun k => ENNReal.ofReal C * (A + ENNReal.ofReal (1 / ((ns k : ℝ) + 1))) :=
        liminf_le_liminf (Eventually.of_forall h2)
    _ = ENNReal.ofReal C * A := h3.liminf_eq

/-! ### Small fields -/

lemma exists_small {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ a * η ≤ ε ∧ b * η ≤ ε := by
  refine ⟨min 1 (ε / (a + b + 1)), by positivity, min_le_left _ _, ?_, ?_⟩
  · calc a * min 1 (ε / (a + b + 1)) ≤ a * (ε / (a + b + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) ha
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  · calc b * min 1 (ε / (a + b + 1)) ≤ b * (ε / (a + b + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hb
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

/-- A field bounded by `η` and supported in `Q(0,R)` is small in `L²` and `L^p`. -/
lemma small_of_bound {F : Fin n → E n → ℝ} (hF : ∀ i, AEStronglyMeasurable (F i)) {η R : ℝ}
    (hη : 0 ≤ η) (hR : 0 < R) (hb : ∀ i x, |F i x| ≤ η)
    (hz : ∀ i, ∀ x ∉ cube 0 R, F i x = 0) {p : ℝ} (hp : 0 < p) :
    ∫ x, ∑ i, F i x ^ 2 ≤ n * η ^ 2 * (2 * R) ^ n ∧
      eLpNorm (nrm1 F) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (n * η * ((2 * R) ^ n) ^ (1 / p)) := by
  have hQ := measurableSet_cube (0 : E n) R
  have hQf := volume_cube_ne_top (0 : E n) R
  have hind : Integrable ((cube (0 : E n) R).indicator fun _ => (n : ℝ) * η ^ 2) :=
    (integrable_indicator_iff hQ).2 (integrableOn_const hQf)
  have hpt : ∀ x, ∑ i, F i x ^ 2 ≤ (cube (0 : E n) R).indicator (fun _ => (n : ℝ) * η ^ 2) x := by
    intro x
    by_cases hx : x ∈ cube (0 : E n) R
    · rw [indicator_of_mem hx]
      calc ∑ i, F i x ^ 2 ≤ ∑ _i : Fin n, η ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
        _ = n * η ^ 2 := by simp
    · simp [indicator_of_notMem hx, hz _ x hx]
  have hpt1 : ∀ x, ‖nrm1 F x‖ ≤ (cube (0 : E n) R).indicator (fun _ => (n : ℝ) * η) x := by
    intro x
    rw [Real.norm_of_nonneg (nrm1_nonneg F x)]
    by_cases hx : x ∈ cube (0 : E n) R
    · rw [indicator_of_mem hx]
      calc nrm1 F x ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ => hb i x
        _ = n * η := by simp
    · simp [indicator_of_notMem hx, nrm1, hz _ x hx]
  constructor
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _) hind (Eventually.of_forall hpt)).trans
      (le_of_eq ?_)
    rw [integral_indicator_const _ hQ, measureReal_def, volume_cube_toReal _ hR.le, smul_eq_mul]
    ring
  · refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 hF) hpt1).trans (le_of_eq ?_)
    rw [eLpNorm_indicator_const hQ.nullMeasurableSet (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, Real.eNorm_of_nonneg (by positivity), volume_cube,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-! ### Layer A: continuous fields with compact support -/

/-- Continuous vector fields with compact support. -/
def IsCc (f : Fin n → E n → ℝ) : Prop := ∀ i, Continuous (f i) ∧ HasCompactSupport (f i)

lemma IsCc.isL2 {f : Fin n → E n → ℝ} (hf : IsCc f) : IsL2 f :=
  fun i => (hf i).1.memLp_of_hasCompactSupport (hf i).2

lemma IsCc.exists_cube {f : Fin n → E n → ℝ} (hf : IsCc f) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ x ∉ cube 0 R, f i x = 0 := by
  choose r hr using fun i => (hf i).2.isCompact.isBounded.subset_closedBall (0 : E n)
  refine ⟨1 + ∑ i, |r i|, by positivity, fun i x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hxs => hx fun j => ?_
  have h1 : ‖x‖ ≤ r i := by simpa using hr i hxs
  have h2 : r i ≤ ∑ i, |r i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |r i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have h3 := abs_le_norm x j
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- Dyadic step functions approximate continuous fields with compact support. -/
lemma exists_stepFn_approx {f : Fin n → E n → ℝ} (hf : IsCc f) {p : ℝ} (hp : 0 < p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℤ) (M : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → Fin n → ℝ),
      ∫ x, ∑ i, (stepFn k₀ M c i x - f i x) ^ 2 ≤ ε ∧
      eLpNorm (nrm1 fun i x => stepFn k₀ M c i x - f i x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ε := by
  obtain ⟨R, hR, hz⟩ := hf.exists_cube
  set V : ℝ := (2 * (R + 2)) ^ n with hV
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨η, hη, hη1, hηa, hηb⟩ := exists_small (a := n * V) (b := n * V ^ (1 / p))
    (by positivity) (by positivity) hε
  -- uniform continuity of the field
  set F : E n → (Fin n → ℝ) := fun x i => f i x with hF
  have hFc : Continuous F := continuous_pi fun i => (hf i).1
  have hFs : HasCompactSupport F := HasCompactSupport.intro (isCompact_ccube 0 R) fun x hx =>
    funext fun i => hz i x fun h => hx (cube_subset_ccube _ _ h)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
    (hFs.uniformContinuous_of_continuous hFc) η hη
  have hcomp : ∀ i x y, dist x y < δ → |f i x - f i y| < η := fun i x y hxy =>
    lt_of_le_of_lt (by
      have := norm_le_pi_norm (F x - F y) i
      simpa [hF, Real.norm_eq_abs] using this) (by simpa [dist_eq_norm] using hunif hxy)
  -- the level
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / (n + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set h : ℝ := (2 : ℝ) ^ (-(k : ℤ)) with hh
  have hh_eq : h = (1 / 2) ^ k := by rw [hh, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hh0 : 0 < h := two_zpow_pos _
  have hh1 : h ≤ 1 := by rw [hh_eq]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hnh : n * h < δ := by
    rw [hh_eq]
    have := hk
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  set N : ℕ := ⌈R / h⌉₊ with hN
  have hN1 : R ≤ N * h := by
    rw [← div_le_iff₀ hh0]; exact Nat.le_ceil _
  have hN2 : N * h ≤ R + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ R / h)
    rw [← hN] at this
    have : (N : ℝ) * h < (R / h + 1) * h := mul_lt_mul_of_pos_right this hh0
    rw [add_mul, div_mul_cancel₀ _ hh0.ne', one_mul] at this
    linarith
  -- the step function
  set M : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(N : ℤ)) N with hM
  set corner : (Fin n → ℤ) → E n := fun m => WithLp.toLp 2 fun j => (m j : ℝ) * h with hcorner
  have hcorner_mem : ∀ m, corner m ∈ dyd (-(k : ℤ)) m := fun m j => by
    simp only [hcorner, PiLp.toLp_apply]
    constructor
    · exact le_rfl
    · rw [← hh]; linarith
  set c : (Fin n → ℤ) → Fin n → ℝ := fun m i => f i (corner m) with hc
  refine ⟨-(k : ℤ), M, c, ?_⟩
  -- pointwise estimates
  have hpt : ∀ i x, |stepFn (-(k : ℤ)) M c i x - f i x| ≤ η ∧
      (x ∉ cube 0 (R + 2) → stepFn (-(k : ℤ)) M c i x - f i x = 0) := by
    intro i x
    obtain ⟨m₀, hm₀⟩ := exists_mem_dyd x (-(k : ℤ))
    rw [stepFn_apply_of_mem hm₀]
    have hxj : ∀ j, (m₀ j : ℝ) * h ≤ x j ∧ x j < ((m₀ j : ℝ) + 1) * h := fun j => by
      have := hm₀ j; rwa [← hh] at this
    by_cases hmM : m₀ ∈ M
    · simp only [hmM, ↓reduceIte]
      have hmj : ∀ j, -(N : ℤ) ≤ m₀ j ∧ m₀ j < N := fun j => by
        have := Fintype.mem_piFinset.1 hmM j
        simpa using this
      constructor
      · have hd : dist (corner m₀) x < δ := by
          rw [dist_eq_norm]
          refine lt_of_le_of_lt (norm_le_of_forall_abs_le _ hh0.le fun j => ?_) hnh
          simp only [hcorner, PiLp.sub_apply]
          rw [abs_le]
          constructor <;> linarith [hxj j]
        exact (hcomp i _ _ hd).le
      · intro hx
        exfalso
        refine hx fun j => ?_
        have h1 : (-(N : ℤ) : ℝ) ≤ m₀ j := by exact_mod_cast (hmj j).1
        have h2 : (m₀ j : ℝ) + 1 ≤ N := by exact_mod_cast (hmj j).2
        simp only [PiLp.zero_apply, sub_zero, abs_lt]
        push_cast at h1
        constructor <;> nlinarith [hxj j]
    · simp only [hmM, ↓reduceIte]
      have hfx : f i x = 0 := by
        refine hz i x fun hx => hmM (Fintype.mem_piFinset.2 fun j => ?_)
        have hx' := abs_lt.1 (by simpa using hx j)
        have hj := hxj j
        simp only [Finset.mem_Ico]
        constructor
        · by_contra hlt
          push Not at hlt
          have : (m₀ j : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast hlt
          nlinarith
        · by_contra hge
          push Not at hge
          have : (N : ℝ) ≤ m₀ j := by exact_mod_cast hge
          nlinarith
      simp [hfx, hη.le]
  have hmeas : ∀ i, AEStronglyMeasurable fun x => stepFn (-(k : ℤ)) M c i x - f i x := fun i =>
    (stepFn_memLp 2 i).aestronglyMeasurable.sub (hf i).1.aestronglyMeasurable
  obtain ⟨h2, hpnorm⟩ := small_of_bound (F := fun i x => stepFn (-(k : ℤ)) M c i x - f i x)
    hmeas hη.le (by positivity : (0 : ℝ) < R + 2) (fun i x => (hpt i x).1)
    (fun i x hx => (hpt i x).2 hx) hp
  refine ⟨h2.trans ?_, hpnorm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : η ^ 2 ≤ η := by nlinarith
    calc (n : ℝ) * η ^ 2 * (2 * (R + 2)) ^ n ≤ n * η * V := by
          rw [hV]; gcongr
      _ = n * V * η := by ring
      _ ≤ ε := hηa
  · calc (n : ℝ) * η * ((2 * (R + 2)) ^ n) ^ (1 / p) = n * V ^ (1 / p) * η := by rw [hV]; ring
      _ ≤ ε := hηb

/-- **Layer A**: the estimate for continuous fields with compact support. -/
theorem lpGood_of_isCc [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {f : Fin n → E n → ℝ}
    (hf : IsCc f) : LpGood P p (lpConst n p) f := by
  refine lpGood_of_approx hP hp1.le hf.isL2 fun ε hε => ?_
  obtain ⟨k₀, M, c, h2, hp⟩ := exists_stepFn_approx hf (by linarith : 0 < p) hε
  exact ⟨stepFn k₀ M c, fun i => stepFn_memLp 2 i, lpGood_stepFn hP hp1 hp2 k₀ M c, h2, hp⟩

/-! ### Layer B: bounded fields with compact support -/

/-- Bounded `L²` fields supported in `Q(0,R)`, with bound `R`. -/
def IsBC (f : Fin n → E n → ℝ) (R : ℝ) : Prop :=
  IsL2 f ∧ (∀ i x, |f i x| ≤ R) ∧ ∀ i, ∀ x ∉ cube 0 R, f i x = 0

/-- `x ↦ max (-R) (min R x)`. -/
def clampR (R t : ℝ) : ℝ := max (-R) (min R t)

lemma clampR_continuous (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma abs_clampR_sub_clampR_le (R t u : ℝ) : |clampR R t - clampR R u| ≤ |t - u| := by
  have h1 := le_abs_self (t - u)
  have h2 := neg_abs_le (t - u)
  unfold clampR
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

lemma clampR_of_abs_le {R a : ℝ} (ha : |a| ≤ R) : clampR R a = a := by
  rw [abs_le] at ha
  unfold clampR
  rw [min_eq_right ha.2, max_eq_right ha.1]

lemma abs_clampR_sub_le {R a t : ℝ} (ha : |a| ≤ R) : |clampR R t - a| ≤ |t - a| := by
  calc |clampR R t - a| = |clampR R t - clampR R a| := by rw [clampR_of_abs_le ha]
    _ ≤ |t - a| := abs_clampR_sub_clampR_le R t a

lemma abs_clampR_le {R t : ℝ} (hR : 0 ≤ R) : |clampR R t| ≤ |t| ∧ |clampR R t| ≤ R := by
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  unfold clampR
  constructor <;> rw [abs_le] <;> constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith

/-- Continuous fields with compact support approximate bounded fields with compact support,
in `L²` and `L^p` simultaneously (`L¹` approximation, then clamping at height `R` and a cutoff). -/
lemma exists_isCc_approx {f : Fin n → E n → ℝ} {R : ℝ} (hR : 0 < R) (hf : IsBC f R)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin n → E n → ℝ, IsCc g ∧ ∫ x, ∑ i, (g i x - f i x) ^ 2 ≤ ε ∧
      eLpNorm (nrm1 fun i x => g i x - f i x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε := by
  obtain ⟨hL2, hbd, hz⟩ := hf
  have hp0 : 0 < p := by linarith
  have hfi : ∀ i, Integrable (f i) := fun i => by
    refine Integrable.mono' ((integrable_indicator_iff (measurableSet_cube 0 R)).2
      (integrableOn_const (volume_cube_ne_top 0 R)) :
        Integrable ((cube (0 : E n) R).indicator fun _ => R)) (hL2 i).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ cube (0 : E n) R
    · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hbd i x
    · rw [indicator_of_notMem hx, hz i x hx, norm_zero]
  set F : E n → (Fin n → ℝ) := fun x i => f i x with hF
  have hFi : Integrable F := integrable_pi_iff.2 hfi
  set K : ℝ := 2 * R * n with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨η, hη, -, hηa, hηb⟩ := exists_small (a := K) (b := K ^ (p - 1) * n) hK0
    (by positivity) (lt_min hε (Real.rpow_pos_of_pos hε p))
  obtain ⟨G, hGs, hGi, hGc, hGint⟩ := hFi.exists_hasCompactSupport_integral_sub_le hη
  set χ := Harmonic.cutoff (0 : E n) R (R + 1) with hχ
  set g : Fin n → E n → ℝ := fun i x => χ x * clampR R (G x i) with hg
  have hgc : IsCc g := fun i => by
    refine ⟨(Harmonic.cutoff_contDiff 0 R (R + 1)).continuous.mul
      ((clampR_continuous R).comp ((continuous_apply i).comp hGc)), ?_⟩
    refine HasCompactSupport.intro (isCompact_ccube 0 (R + 1)) fun x hx => ?_
    simp only [ccube, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨j, hj⟩ := hx
    simp only [hg, hχ, Harmonic.cutoff_eq_zero_of (by linarith) hR.le hj.le, zero_mul]
  refine ⟨g, hgc, ?_⟩
  -- pointwise bounds
  have hpt : ∀ i x, |g i x - f i x| ≤ ‖G x - F x‖ ∧ |g i x - f i x| ≤ 2 * R := by
    intro i x
    have hχ0 : 0 ≤ χ x := Harmonic.cutoff_nonneg (0 : E n) R (R + 1) x
    have hχ1 : χ x ≤ 1 := Harmonic.cutoff_le_one (0 : E n) R (R + 1) x
    have hGF : |G x i - f i x| ≤ ‖G x - F x‖ := by
      have := norm_le_pi_norm (G x - F x) i
      simpa [hF, Real.norm_eq_abs] using this
    have hcl := abs_clampR_le (t := G x i) hR.le
    by_cases hx : x ∈ cube (0 : E n) R
    · have h1 : χ x = 1 := Harmonic.cutoff_eq_one (by linarith) hR.le fun j => (hx j).le
      have e : g i x = clampR R (G x i) := by simp only [hg, h1, one_mul]
      rw [e]
      refine ⟨(abs_clampR_sub_le (hbd i x)).trans hGF, ?_⟩
      have h1 := abs_le.1 hcl.2
      have h2 := abs_le.1 (hbd i x)
      rw [abs_le]
      constructor <;> linarith
    · rw [hz i x hx, sub_zero]
      rw [hz i x hx, sub_zero] at hGF
      have hgx : |g i x| ≤ |clampR R (G x i)| := by
        simp only [hg, abs_mul, abs_of_nonneg hχ0]
        nlinarith [abs_nonneg (clampR R (G x i))]
      exact ⟨hgx.trans (hcl.1.trans hGF), hgx.trans (hcl.2.trans (by linarith))⟩
  have hGF_int : Integrable fun x => ‖G x - F x‖ := (hGint.sub hFi).norm
  have hGF_le : ∫ x, ‖G x - F x‖ ≤ η := by
    simpa only [norm_sub_rev] using hGi
  have hdL2 : IsL2 fun i x => g i x - f i x := fun i => (hgc.isL2 i).sub (hL2 i)
  constructor
  · -- `L²`
    have hpt2 : ∀ x, ∑ i, (g i x - f i x) ^ 2 ≤ K * ‖G x - F x‖ := by
      intro x
      calc ∑ i, (g i x - f i x) ^ 2 ≤ ∑ _i : Fin n, 2 * R * ‖G x - F x‖ :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs, sq]
              exact mul_le_mul (hpt i x).2 (hpt i x).1 (abs_nonneg _) (by linarith)
        _ = K * ‖G x - F x‖ := by simp [hK]; ring
    calc ∫ x, ∑ i, (g i x - f i x) ^ 2 ≤ ∫ x, K * ‖G x - F x‖ :=
          integral_mono (integrable_finsetSum _ fun i _ => (hdL2 i).integrable_sq)
            (hGF_int.const_mul K) hpt2
      _ = K * ∫ x, ‖G x - F x‖ := integral_const_mul _ _
      _ ≤ K * η := mul_le_mul_of_nonneg_left hGF_le hK0
      _ ≤ ε := hηa.trans (min_le_left _ _)
  · -- `L^p`
    set h : E n → ℝ := nrm1 fun i x => g i x - f i x with hh
    have hm : AEStronglyMeasurable h :=
      aestronglyMeasurable_nrm1 fun i => (hdL2 i).aestronglyMeasurable
    have hh1 : ∀ x, h x ≤ K := fun x => by
      calc h x ≤ ∑ _i : Fin n, 2 * R := Finset.sum_le_sum fun i _ => (hpt i x).2
        _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]; ring
    have hh2 : ∀ x, h x ≤ n * ‖G x - F x‖ := fun x => by
      calc h x ≤ ∑ _i : Fin n, ‖G x - F x‖ := Finset.sum_le_sum fun i _ => (hpt i x).1
        _ = n * ‖G x - F x‖ := by simp
    have hpow : ∀ x, h x ^ p ≤ K ^ (p - 1) * n * ‖G x - F x‖ := by
      intro x
      have h0 := nrm1_nonneg (fun i x => g i x - f i x) x
      rcases h0.eq_or_lt with h0' | hpos
      · rw [← hh] at h0'
        rw [← h0', Real.zero_rpow hp0.ne']
        positivity
      · have e : h x ^ p = h x ^ (p - 1) * h x := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [e, mul_assoc]
        exact mul_le_mul (Real.rpow_le_rpow hpos.le (hh1 x) (by linarith)) (hh2 x) hpos.le
          (by positivity)
    have hlin : ∫⁻ x, ENNReal.ofReal (h x ^ p) ≤ ENNReal.ofReal (ε ^ p) := by
      calc ∫⁻ x, ENNReal.ofReal (h x ^ p)
          ≤ ∫⁻ x, ENNReal.ofReal (K ^ (p - 1) * n * ‖G x - F x‖) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpow x)
        _ = ENNReal.ofReal (∫ x, K ^ (p - 1) * n * ‖G x - F x‖) :=
            (ofReal_integral_eq_lintegral_ofReal (hGF_int.const_mul _)
              (Eventually.of_forall fun x => by positivity)).symm
        _ ≤ ENNReal.ofReal (ε ^ p) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul]
            calc K ^ (p - 1) * n * ∫ x, ‖G x - F x‖ ≤ K ^ (p - 1) * n * η :=
                  mul_le_mul_of_nonneg_left hGF_le (by positivity)
              _ ≤ ε ^ p := hηb.trans (min_le_right _ _)
    rw [lintegral_ofReal_rpow_eq hm (nrm1_nonneg _) hp0,
      ← ENNReal.ofReal_rpow_of_nonneg hε.le hp0.le] at hlin
    exact (ENNReal.rpow_le_rpow_iff hp0).1 hlin

/-- **Layer B**: the estimate for bounded fields with compact support. -/
theorem lpGood_of_isBC [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {f : Fin n → E n → ℝ} {R : ℝ}
    (hR : 0 < R) (hf : IsBC f R) : LpGood P p (lpConst n p) f := by
  refine lpGood_of_approx hP hp1.le hf.1 fun ε hε => ?_
  obtain ⟨g, hg, h2, hp⟩ := exists_isCc_approx hR hf hp1.le hε
  exact ⟨g, hg.isL2, lpGood_of_isCc hP hp1 hp2 hg, h2, hp⟩

/-! ### Layer C: `L² ∩ L^p` -/

/-- The truncation set `Q(0,R) ∩ {|f|₁ ≤ R}`. -/
def truncSet (f : Fin n → E n → ℝ) (R : ℝ) : Set (E n) := cube 0 R ∩ {x | nrm1 f x ≤ R}

/-- The truncation `f 1_{Q(0,R) ∩ {|f|₁ ≤ R}}`. -/
def truncF (f : Fin n → E n → ℝ) (R : ℝ) : Fin n → E n → ℝ :=
  fun i => (truncSet f R).indicator (f i)

lemma truncF_isBC {f : Fin n → E n → ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i)) {R : ℝ}
    (hR : 0 ≤ R) : IsBC (truncF f R) R := by
  have hSm : NullMeasurableSet (truncSet f R) volume :=
    (measurableSet_cube _ _).nullMeasurableSet.inter (nullMeasurableSet_le
      (aestronglyMeasurable_nrm1 hfm).aemeasurable aemeasurable_const)
  have hbd : ∀ i x, |truncF f R i x| ≤ R := by
    intro i x
    by_cases h : x ∈ truncSet f R
    · rw [truncF, indicator_of_mem h]
      exact (Finset.single_le_sum (f := fun j => |f j x|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans h.2
    · rw [truncF, indicator_of_notMem h, abs_zero]
      exact hR
  have hz : ∀ i, ∀ x ∉ cube 0 R, truncF f R i x = 0 := fun i x hx =>
    indicator_of_notMem (fun (h : x ∈ truncSet f R) => hx h.1) _
  refine ⟨fun i => ?_, hbd, hz⟩
  refine (memLp_indicator_const 2 (measurableSet_cube (0 : E n) R).nullMeasurableSet R
    (Or.inr (volume_cube_ne_top 0 R))).of_le ((hfm i).indicator₀ hSm)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ cube (0 : E n) R
  · rw [indicator_of_mem hx, Real.norm_eq_abs, Real.norm_of_nonneg hR]
    exact hbd i x
  · rw [indicator_of_notMem hx, norm_zero, hz i x hx, norm_zero]

/-- Every point is eventually in the truncation set. -/
lemma eventually_mem_truncSet (f : Fin n → E n → ℝ) (x : E n) :
    ∀ᶠ k : ℕ in atTop, x ∈ truncSet f ((k : ℝ) + 1) := by
  refine eventually_atTop.2 ⟨⌈‖x‖ + nrm1 f x⌉₊, fun k hk => ⟨fun j => ?_, ?_⟩⟩
  · have h1 := abs_apply_sub_le x 0 j
    have h2 : ‖x‖ + nrm1 f x ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [sub_zero] at h1
    have := nrm1_nonneg f x
    simp only [PiLp.zero_apply] at h1 ⊢
    linarith
  · have h2 : ‖x‖ + nrm1 f x ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    change nrm1 f x ≤ k + 1
    linarith [norm_nonneg x]

lemma truncF_sub_eq (f : Fin n → E n → ℝ) (R : ℝ) (i : Fin n) (x : E n) :
    truncF f R i x - f i x = (truncSet f R)ᶜ.indicator (fun x => -f i x) x := by
  by_cases h : x ∈ truncSet f R
  · simp [truncF, h]
  · simp [truncF, h]

/-- `L²` convergence of the truncations. -/
lemma tendsto_truncF_L2 {f : Fin n → E n → ℝ} (hf : IsL2 f) :
    Tendsto (fun k : ℕ => ∫ x, ∑ i, (truncF f ((k : ℝ) + 1) i x - f i x) ^ 2) atTop (𝓝 0) := by
  have hbound : Integrable fun x => ∑ i, f i x ^ 2 :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_sq
  have h := tendsto_integral_of_dominated_convergence (fun x => ∑ i, f i x ^ 2)
    (F := fun k x => ∑ i, (truncF f ((k : ℝ) + 1) i x - f i x) ^ 2) (f := fun _ => 0)
    (fun k => (integrable_finsetSum _ fun i _ =>
      (((truncF_isBC (fun j => (hf j).aestronglyMeasurable)
        (by positivity : (0 : ℝ) ≤ k + 1)).1 i).sub (hf i)).integrable_sq).1)
    hbound (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simpa using h
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [truncF_sub_eq]
    by_cases hx : x ∈ (truncSet f ((k : ℝ) + 1))ᶜ
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, sq_nonneg]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_truncSet f x] with k hk
    rw [eq_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [truncF_sub_eq, indicator_of_notMem (Set.notMem_compl_iff.2 hk)]
    simp

lemma memLp_nrm1 {f : Fin n → E n → ℝ} {q : ℝ≥0∞} (hf : ∀ i, MemLp (f i) q) :
    MemLp (nrm1 f) q := by
  unfold nrm1
  exact memLp_finsetSum _ fun i _ => (hf i).abs

/-- `L^p` convergence of the truncations. -/
lemma tendsto_truncF_Lp {f : Fin n → E n → ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i)) {p : ℝ}
    (hp : 1 ≤ p)
    (hfp : ∀ i, MemLp (f i) (ENNReal.ofReal p)) :
    Tendsto (fun k : ℕ => eLpNorm (nrm1 fun i x => truncF f ((k : ℝ) + 1) i x - f i x)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set F : ℕ → E n → ℝ := fun k => nrm1 fun i x => truncF f ((k : ℝ) + 1) i x - f i x with hFd
  have hFm : ∀ k, AEStronglyMeasurable (F k) := fun k => aestronglyMeasurable_nrm1 fun i =>
    ((truncF_isBC hfm (by positivity : (0 : ℝ) ≤ k + 1)).1 i).aestronglyMeasurable.sub (hfm i)
  have hFeq : ∀ k x, F k x = (truncSet f ((k : ℝ) + 1))ᶜ.indicator (nrm1 f) x := by
    intro k x
    simp only [hFd, nrm1, truncF_sub_eq]
    by_cases hx : x ∈ (truncSet f ((k : ℝ) + 1))ᶜ
    · simp [indicator_of_mem hx, abs_neg, nrm1]
    · simp [indicator_of_notMem hx]
  have hfin : ∫⁻ x, ENNReal.ofReal (nrm1 f x ^ p) ≠ ⊤ := by
    rw [lintegral_ofReal_rpow_eq (aestronglyMeasurable_nrm1 hfm) (nrm1_nonneg f) hp0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le (memLp_nrm1 hfp).eLpNorm_ne_top
  have h := tendsto_lintegral_of_dominated_convergence' (fun x => ENNReal.ofReal (nrm1 f x ^ p))
    (F := fun k x => ENNReal.ofReal (F k x ^ p)) (f := fun _ => 0)
    (fun k => (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hFm k).aemeasurable.pow_const p)))
    (fun k => Eventually.of_forall fun x => by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by
        rw [hFeq]; exact indicator_nonneg (fun _ _ => nrm1_nonneg f _) _) ?_ hp0.le)
      rw [hFeq]
      exact indicator_le_self' (fun _ _ => nrm1_nonneg f _) x) hfin
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_truncSet f x] with k hk
      rw [hFeq, indicator_of_notMem (Set.notMem_compl_iff.2 hk), Real.zero_rpow hp0.ne',
        ENNReal.ofReal_zero])
  simp only [lintegral_zero] at h
  have h2 : Tendsto (fun k => eLpNorm (F k) (ENNReal.ofReal p) volume ^ p) atTop (𝓝 0) := by
    refine h.congr fun k => ?_
    exact lintegral_ofReal_rpow_eq (hFm k) (fun x => nrm1_nonneg _ x) hp0
  have h3 := h2.ennrpow_const (1 / p)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  refine h3.congr fun k => ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **The `L^p` estimate on `L² ∩ L^p`, `1 < p < 2`**:
`‖ |Pf|₁ ‖_p ≤ C(n,p) ‖ |f|₁ ‖_p`. -/
theorem lpGood_of_memLp [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {f : Fin n → E n → ℝ}
    (hf : IsL2 f) (hfp : ∀ i, MemLp (f i) (ENNReal.ofReal p)) :
    LpGood P p (lpConst n p) f := by
  refine lpGood_of_approx hP hp1.le hf fun ε hε => ?_
  have e1 := (tendsto_order.1 (tendsto_truncF_L2 hf)).2 ε hε
  have e2 := (tendsto_order.1 (tendsto_truncF_Lp (fun i => (hf i).aestronglyMeasurable) hp1.le
    hfp)).2 (ENNReal.ofReal ε)
    (by simpa using hε)
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  have hBC := truncF_isBC (fun i => (hf i).aestronglyMeasurable) (by positivity : (0 : ℝ) ≤ k + 1)
  exact ⟨truncF f ((k : ℝ) + 1), hBC.1, lpGood_of_isBC hP hp1 hp2 (by positivity) hBC,
    hk1.le, hk2.le⟩

end CZ
end Rigidity
