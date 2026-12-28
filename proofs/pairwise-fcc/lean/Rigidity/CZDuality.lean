/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZDensity

/-!
# Calderón–Zygmund, step 6: `p > 2` by duality

For `2 < p < ∞` and `f ∈ L²`: `‖ |Pf|₁ ‖_p ≤ n C(n,p') ‖ |f|₁ ‖_p` (`lpGood_of_gt_two`),
`p' = p/(p-1) ∈ (1,2)`.

Proof: with `h = |Pf|₁`, `S_R = Q(0,R) ∩ {h ≤ R}` and the bounded, compactly supported test field
`g = 1_{S_R} (sgn (Pf)ᵢ) h^{p-1}` we have `∑ (Pf)ᵢ gᵢ = 1_{S_R} h^p`, so by symmetry of `P`, Hölder
and the estimate for `p' < 2`:
`A_R := ∫_{S_R} h^p = ∫ f·Pg ≤ ‖ |f|₁ ‖_p ‖ |Pg|₁ ‖_{p'} ≤ C(n,p') ‖ |f|₁ ‖_p ‖ |g|₁ ‖_{p'}
  ≤ n C(n,p') ‖ |f|₁ ‖_p A_R^{1/p'}`,
hence `A_R^{1/p} ≤ n C(n,p') ‖ |f|₁ ‖_p`; let `R → ∞` (monotone convergence).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

/-- `(∫⁻ (ofReal h)^r)^{1/r} = ‖h‖_r` for `h ≥ 0`. -/
lemma lintegral_rpow_rpow_eq {h : E n → ℝ} (hm : AEStronglyMeasurable h) (h0 : ∀ x, 0 ≤ h x)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal (h x) ^ r) ^ (1 / r) = eLpNorm h (ENNReal.ofReal r) volume := by
  have e : ∀ x, ENNReal.ofReal (h x) ^ r = ENNReal.ofReal (h x ^ r) := fun x =>
    ENNReal.ofReal_rpow_of_nonneg (h0 x) hr.le
  simp_rw [e]
  rw [lintegral_ofReal_rpow_eq hm h0 hr, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne',
    ENNReal.rpow_one]

/-- The truncation set `Q(0,R) ∩ {h ≤ R}`. -/
def dualSet (h : E n → ℝ) (R : ℝ) : Set (E n) := cube 0 R ∩ {x | h x ≤ R}

lemma mul_rpow_sub_one {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) : a * a ^ (p - 1) = a ^ p := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · nth_rewrite 1 [← Real.rpow_one a]
    rw [← Real.rpow_add hpos]
    ring_nf

/-- **`L^p` estimate for `p > 2`** on `L²`, by duality (trivial if `f ∉ L^p`). -/
theorem lpGood_of_gt_two [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp : 2 < p) {f : Fin n → E n → ℝ} (hf : IsL2 f) :
    LpGood P p (n * lpConst n (Real.conjExponent p)) f := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set q := Real.conjExponent p with hq_def
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq1 : 1 < q := hpq.symm.lt
  have hq2 : q < 2 := by
    rw [hq_def, Real.conjExponent, div_lt_iff₀ (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq' : (p - 1) * q = p := by
    have h1 : p - 1 ≠ 0 := by linarith
    rw [hq_def, Real.conjExponent, mul_div_assoc', mul_comm, mul_div_assoc, div_self h1,
      mul_one]
  set C := lpConst n q with hC
  have hC0 : 0 ≤ C := by
    rw [hC, lpConst]
    refine Real.rpow_nonneg ?_ _
    have := weakConst_nonneg n
    unfold interpConst
    have : 0 < q - 1 := by linarith
    have : 0 < 2 - q := by linarith
    positivity
  set F := P f with hF
  have hFL2 : IsL2 F := hP.memLp f hf
  set h : E n → ℝ := nrm1 F with hh
  have hhm : AEStronglyMeasurable h :=
    aestronglyMeasurable_nrm1 fun i => (hFL2 i).aestronglyMeasurable
  have hh0 : ∀ x, 0 ≤ h x := nrm1_nonneg F
  set Bf := eLpNorm (nrm1 f) (ENNReal.ofReal p) volume with hBf
  set K := ENNReal.ofReal (n * C) * Bf with hK
  -- the truncated integrals
  set A : ℕ → ℝ≥0∞ := fun R => ∫⁻ x, (dualSet h R).indicator
    (fun x => ENNReal.ofReal (h x ^ p)) x with hA
  have hSm : ∀ R : ℕ, NullMeasurableSet (dualSet h R) volume := fun R =>
    (measurableSet_cube _ _).nullMeasurableSet.inter
      (nullMeasurableSet_le hhm.aemeasurable aemeasurable_const)
  -- key estimate for each `R`
  have hkey : ∀ R : ℕ, A R ^ (1 / p) ≤ K := by
    intro R
    set S := dualSet h R with hS
    -- the test field
    set g : Fin n → E n → ℝ := fun i => S.indicator fun x => F i x / |F i x| * h x ^ (p - 1)
      with hg
    have hRp : ∀ r : ℝ, 0 ≤ (R : ℝ) ^ r := fun r => Real.rpow_nonneg (Nat.cast_nonneg R) r
    have hgbd : ∀ i x, |g i x| ≤ (cube (0 : E n) R).indicator (fun _ => (R : ℝ) ^ (p - 1)) x := by
      intro i x
      simp only [hg]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx.1, abs_mul, abs_div, abs_abs,
          abs_of_nonneg (Real.rpow_nonneg (hh0 x) _)]
        calc |F i x| / |F i x| * h x ^ (p - 1) ≤ 1 * h x ^ (p - 1) :=
              mul_le_mul_of_nonneg_right (div_self_le_one _) (Real.rpow_nonneg (hh0 x) _)
          _ ≤ (R : ℝ) ^ (p - 1) := by
              rw [one_mul]; exact Real.rpow_le_rpow (hh0 x) hx.2 (by linarith)
      · rw [indicator_of_notMem hx, abs_zero]
        exact indicator_nonneg (fun _ _ => hRp _) _
    have hgm : ∀ i, AEStronglyMeasurable (g i) := fun i =>
      (((((hFL2 i).aestronglyMeasurable.aemeasurable.div
        (hFL2 i).aestronglyMeasurable.aemeasurable.norm).mul
        (hhm.aemeasurable.pow_const _))).aestronglyMeasurable).indicator₀ (hSm R)
    have hgLq : ∀ (r : ℝ≥0∞) i, MemLp (g i) r := fun r i =>
      (memLp_indicator_const r (measurableSet_cube _ _).nullMeasurableSet _
        (Or.inr (volume_cube_ne_top _ _))).of_le (hgm i)
        (Eventually.of_forall fun x => by
          have h1 := hgbd i x
          have h2 : 0 ≤ (cube (0 : E n) R).indicator (fun _ => (R : ℝ) ^ (p - 1)) x :=
            indicator_nonneg (fun _ _ => hRp _) x
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2]
          exact h1)
    have hgL2 : IsL2 g := fun i => hgLq 2 i
    -- `∑ Fᵢ gᵢ = 1_S h^p`
    have hFg : ∀ x, ∑ i, F i x * g i x = S.indicator (fun x => h x ^ p) x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hg, indicator_of_mem hx]
        have : ∀ i, F i x * (F i x / |F i x| * h x ^ (p - 1)) = |F i x| * h x ^ (p - 1) :=
          fun i => by rw [← mul_assoc, mul_div_abs_self']
        simp only [this, ← Finset.sum_mul]
        exact mul_rpow_sub_one (hh0 x) hp1
      · simp [hg, indicator_of_notMem hx]
    have hint : Integrable fun x => S.indicator (fun x => h x ^ p) x := by
      refine Integrable.mono' ((integrable_indicator_iff (measurableSet_cube 0 R)).2
        (integrableOn_const (volume_cube_ne_top 0 R)) :
          Integrable ((cube (0 : E n) R).indicator fun _ => (R : ℝ) ^ p))
        ((hhm.aemeasurable.pow_const _).aestronglyMeasurable.indicator₀ (hSm R))
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx.1, Real.norm_of_nonneg
          (Real.rpow_nonneg (hh0 x) _)]
        exact Real.rpow_le_rpow (hh0 x) hx.2 hp0.le
      · rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ => hRp _) _
    have hAR : A R = ENNReal.ofReal (∫ x, ∑ i, F i x * g i x) := by
      simp_rw [hFg]
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x =>
        indicator_nonneg (fun x _ => Real.rpow_nonneg (hh0 x) _) x)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
    have hAfin : A R ≠ ⊤ := by
      rw [hAR]; exact ENNReal.ofReal_ne_top
    -- symmetry and Hölder
    have hPg : IsL2 (P g) := hP.memLp g hgL2
    have hsym : ∫ x, ∑ i, F i x * g i x = ∫ x, ∑ i, f i x * P g i x := hP.symm f g hf hgL2
    have hprod : Integrable fun x => nrm1 f x * nrm1 (P g) x :=
      (memLp_nrm1 hf).integrable_mul (memLp_nrm1 hPg)
    have hle1 : ∫ x, ∑ i, f i x * P g i x ≤ ∫ x, nrm1 f x * nrm1 (P g) x := by
      refine integral_mono (integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hPg i))
        hprod fun x => ?_
      unfold nrm1
      rw [Finset.sum_mul_sum]
      calc ∑ i, f i x * P g i x ≤ ∑ i, |f i x| * |P g i x| :=
            Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ i, ∑ j, |f i x| * |P g j x| := Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (f := fun j => |f i x| * |P g j x|)
              (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have hmf := aestronglyMeasurable_nrm1 fun i => (hf i).aestronglyMeasurable
    have hmPg := aestronglyMeasurable_nrm1 fun i => (hPg i).aestronglyMeasurable
    have hHolder : ENNReal.ofReal (∫ x, nrm1 f x * nrm1 (P g) x) ≤
        Bf * eLpNorm (nrm1 (P g)) (ENNReal.ofReal q) volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod (Eventually.of_forall fun x =>
        mul_nonneg (nrm1_nonneg f x) (nrm1_nonneg _ x))]
      have e : ∀ x, ENNReal.ofReal (nrm1 f x * nrm1 (P g) x) =
          ((fun x => ENNReal.ofReal (nrm1 f x)) * fun x => ENNReal.ofReal (nrm1 (P g) x)) x :=
        fun x => ENNReal.ofReal_mul (nrm1_nonneg f x)
      simp_rw [e]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        (ENNReal.measurable_ofReal.comp_aemeasurable hmf.aemeasurable)
        (ENNReal.measurable_ofReal.comp_aemeasurable hmPg.aemeasurable)).trans (le_of_eq ?_)
      simp only [Function.comp_apply]
      rw [lintegral_rpow_rpow_eq hmf (nrm1_nonneg f) hp0,
        lintegral_rpow_rpow_eq hmPg (nrm1_nonneg _) hq0]
    -- the estimate for `q < 2` applied to `g`
    have hgood := lpGood_of_memLp hP hq1 hq2 hgL2 fun i => hgLq _ i
    -- `‖ |g|₁ ‖_q ≤ n A^{1/q}`
    have hgq : eLpNorm (nrm1 g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal n * A R ^ (1 / q) := by
      have hpt : ∀ x, ‖nrm1 g x‖ ≤ n * S.indicator (fun x => h x ^ (p - 1)) x := by
        intro x
        rw [Real.norm_of_nonneg (nrm1_nonneg g x)]
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          calc nrm1 g x ≤ ∑ _i : Fin n, h x ^ (p - 1) := Finset.sum_le_sum fun i _ => by
                simp only [hg, indicator_of_mem hx, abs_mul, abs_div, abs_abs,
                  abs_of_nonneg (Real.rpow_nonneg (hh0 x) _)]
                exact (mul_le_mul_of_nonneg_right (div_self_le_one _)
                  (Real.rpow_nonneg (hh0 x) _)).trans (by rw [one_mul])
            _ = n * h x ^ (p - 1) := by simp
        · simp [nrm1, hg, indicator_of_notMem hx]
      have hmI : AEStronglyMeasurable (S.indicator fun x => h x ^ (p - 1)) :=
        (hhm.aemeasurable.pow_const _).aestronglyMeasurable.indicator₀ (hSm R)
      refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 hgm) hpt).trans (le_of_eq ?_)
      have e1 : (fun x => (n : ℝ) * S.indicator (fun x => h x ^ (p - 1)) x) =
          (n : ℝ) • S.indicator (fun x => h x ^ (p - 1)) := rfl
      have hI0 : ∀ x, 0 ≤ S.indicator (fun x => h x ^ (p - 1)) x :=
        fun x => indicator_nonneg (fun x _ => Real.rpow_nonneg (hh0 x) _) x
      rw [e1, eLpNorm_const_smul, Real.eNorm_of_nonneg (Nat.cast_nonneg n),
        ← lintegral_rpow_rpow_eq hmI hI0 hq0]
      congr 2
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg (hh0 x) _) hq0.le, ← Real.rpow_mul (hh0 x), hpq']
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hq0]
    -- combine
    have hchain : A R ≤ K * A R ^ (1 / q) := by
      calc A R = ENNReal.ofReal (∫ x, ∑ i, F i x * g i x) := hAR
        _ = ENNReal.ofReal (∫ x, ∑ i, f i x * P g i x) := by rw [hsym]
        _ ≤ ENNReal.ofReal (∫ x, nrm1 f x * nrm1 (P g) x) := ENNReal.ofReal_le_ofReal hle1
        _ ≤ Bf * eLpNorm (nrm1 (P g)) (ENNReal.ofReal q) volume := hHolder
        _ ≤ Bf * (ENNReal.ofReal C * eLpNorm (nrm1 g) (ENNReal.ofReal q) volume) :=
            mul_le_mul' le_rfl hgood
        _ ≤ Bf * (ENNReal.ofReal C * (ENNReal.ofReal n * A R ^ (1 / q))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hgq)
        _ = K * A R ^ (1 / q) := by
            rw [hK, ENNReal.ofReal_mul (Nat.cast_nonneg n)]; ring
    by_cases hA0 : A R = 0
    · rw [hA0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact bot_le
    · have hsplit : A R = A R ^ (1 / p) * A R ^ (1 / q) := by
        rw [← ENNReal.rpow_add _ _ hA0 hAfin, hpq.one_div_add_one_div]
        simp
      have hq_ne0 : A R ^ (1 / q) ≠ 0 := by
        simp [hA0, hAfin, ENNReal.rpow_eq_zero_iff]
      have hq_netop : A R ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAfin
      have : A R ^ (1 / p) * A R ^ (1 / q) ≤ K * A R ^ (1 / q) := hsplit ▸ hchain
      exact (ENNReal.mul_le_mul_iff_left hq_ne0 hq_netop).1 this
  -- monotone convergence in `R`
  have hAm : ∀ R : ℕ, AEMeasurable ((dualSet h R).indicator fun x => ENNReal.ofReal (h x ^ p)) :=
    fun R => (ENNReal.measurable_ofReal.comp_aemeasurable
      (hhm.aemeasurable.pow_const _)).indicator₀ (hSm R)
  have hmono : ∀ x, Monotone fun R : ℕ =>
      (dualSet h R).indicator (fun x => ENNReal.ofReal (h x ^ p)) x := by
    intro x R R' hRR'
    have hR : (R : ℝ) ≤ R' := by exact_mod_cast hRR'
    have hsub : dualSet h (R : ℝ) ⊆ dualSet h (R' : ℝ) := fun y hy =>
      ⟨cube_mono 0 hR hy.1, (show h y ≤ R from hy.2).trans hR⟩
    exact indicator_le_indicator_of_subset hsub (fun _ => bot_le) x
  have hev : ∀ x, ∀ᶠ R : ℕ in atTop, x ∈ dualSet h R := by
    intro x
    refine eventually_atTop.2 ⟨⌈‖x‖ + h x⌉₊ + 1, fun R hR => ?_⟩
    change x ∈ cube 0 (R : ℝ) ∩ {x | h x ≤ R}
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := abs_apply_sub_le x 0 j
      have h2 : ‖x‖ + h x ≤ ⌈‖x‖ + h x⌉₊ := Nat.le_ceil _
      have h3 : ((⌈‖x‖ + h x⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
      push_cast at h3
      rw [sub_zero] at h1
      simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
      linarith [hh0 x]
    · have h2 : ‖x‖ + h x ≤ ⌈‖x‖ + h x⌉₊ := Nat.le_ceil _
      have h3 : ((⌈‖x‖ + h x⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
      push_cast at h3
      change h x ≤ R
      linarith [norm_nonneg x]
  have htend : Tendsto A atTop (𝓝 (∫⁻ x, ENNReal.ofReal (h x ^ p))) :=
    lintegral_tendsto_of_tendsto_of_monotone hAm (Eventually.of_forall hmono)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [hev x] with R hR
        rw [indicator_of_mem hR]))
  have hlim : ∫⁻ x, ENNReal.ofReal (h x ^ p) ≤ K ^ p := by
    refine le_of_tendsto' htend fun R => ?_
    have := ENNReal.rpow_le_rpow (hkey R) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
  rw [lintegral_ofReal_rpow_eq hhm hh0 hp0] at hlim
  exact (ENNReal.rpow_le_rpow_iff hp0).1 hlim

end CZ
end Rigidity
