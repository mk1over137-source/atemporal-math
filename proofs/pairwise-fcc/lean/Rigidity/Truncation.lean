/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.TruncationAux

/-!
# Lipschitz truncation (Theorem 3.8, `theo:truncationkp`, of the lecture notes)

Let `Ω = ℝⁿ` or `Ω` a cube, `1 ≤ p < ∞`. For `u ∈ W^{1,p}(Ω)` and `λ > 0` there is a
`Cλ`-Lipschitz `v : ℝⁿ → ℝ` with
* `|{x ∈ Ω : u x ≠ v x}| ≤ C λ^{-p} ∫_{Ω ∩ {|Du| > λ}} |Du|^p`,
* `∫_Ω |Du - Dv|^p ≤ C ∫_{Ω ∩ {|Du| > λ}} |Du|^p`,
`C = C(n, p)`.

Proof: bad set `L = {M(|Du|^p) > (2λ)^p}` (cube maximal function relative to `Ω`), measure bound by
Vitali (`volume_badSet_le`), `u` is `Cλ`-Lipschitz on `Ω \ (L ∪ N)` (`lipschitz_off_badSet`,
with Poincaré on the boxes `Ω ∩ cube x r`), McShane extension (`LipschitzOnWith.extend_real`),
`Du = Dv` a.e. on `{u = v}` (`Sobolev.weakGrad_ae_eq_zero_on_zeroSet_of_locallyIntegrableOn`).

`lipschitz_truncation_vec`: the vector-valued version `u : ℝⁿ → ℝᵐ` (componentwise), with
`|Du| = matNorm G` the Frobenius norm and `C = C(n, m, p)`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

/-- The classical gradient `(∂ᵢ v)ᵢ` as an element of `ℝⁿ` (for Lipschitz `v` it is the weak
gradient, `Sobolev.LipschitzWith.hasWeakGrad_fderiv`). -/
def grad (v : E n → ℝ) (x : E n) : E n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => fderiv ℝ v x (EuclideanSpace.single i 1)

/-- **Lipschitz truncation**, scalar case, `Ω = ℝⁿ` or a cube. -/
theorem lipschitz_truncation [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E n), (Ω = univ ∨ ∃ c : E n, ∃ s : ℝ, 0 < s ∧ Ω = cube c s) →
      ∀ (u : E n → ℝ) (G : E n → E n),
      MemLp u (ENNReal.ofReal p) (volume.restrict Ω) →
      (∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict Ω)) →
      DeGiorgi.HasWeakGrad G u Ω →
      ∀ lam : ℝ, 0 < lam →
      ∃ v : E n → ℝ, LipschitzWith (Real.toNNReal (C * lam)) v ∧
        volume {x | x ∈ Ω ∧ u x ≠ v x} ≤
          ENNReal.ofReal (C / lam ^ p * ∫ x in Ω ∩ {x | lam < ‖G x‖}, ‖G x‖ ^ p) ∧
        ∫⁻ x in Ω, ‖G x - grad v x‖ₑ ^ p ≤
          ENNReal.ofReal (C * ∫ x in Ω ∩ {x | lam < ‖G x‖}, ‖G x‖ ^ p) := by
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_off_badSet (n := n) hp
  have hp0 : 0 < p := by linarith
  set C : ℝ := 2 * K + 10 ^ n + 2 ^ p * ((1 + (2 * n * K) ^ p) * 10 ^ n + 1) + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro Ω hΩ u G hu hG hw lam hlam
  have hΩo : IsOpen Ω := by
    rcases hΩ with rfl | ⟨c, s, -, rfl⟩
    exacts [isOpen_univ, isOpen_cube c s]
  set g : E n → ℝ := fun y => ‖G y‖ ^ p with hg
  set t : ℝ := (2 * lam) ^ p with ht_def
  set s : ℝ := lam ^ p with hs_def
  have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
  have ht : 0 < t := by positivity
  have hts : lam ^ p ≤ t - s := by
    have h2 : (2 : ℝ) ≤ 2 ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
    rw [ht_def, hs_def, Real.mul_rpow (by norm_num) hlam.le]
    nlinarith
  have ht1 : t ^ (1 / p) = 2 * lam := by
    rw [ht_def, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  obtain ⟨R, hR, hadm, N, hN0, hlip⟩ := hK Ω hΩ u G hu hG hw t ht
  set L := badSet Ω g R t with hL_def
  have hlipA : LipschitzOnWith (Real.toNNReal (2 * K * lam)) u (Ω \ (L ∪ N)) := by
    refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
    rw [Real.dist_eq]
    have := hlip x hx y hy
    rw [ht1] at this
    linarith
  obtain ⟨v, hv, huv⟩ := hlipA.extend_real
  have hKC : 2 * K ≤ C := by
    have : 0 ≤ 2 ^ p * ((1 + (2 * n * K) ^ p) * 10 ^ n + 1) := by positivity
    have : (0 : ℝ) ≤ 10 ^ n := by positivity
    linarith
  have h10C : (10 : ℝ) ^ n ≤ C := by
    have : 0 ≤ 2 ^ p * ((1 + (2 * n * K) ^ p) * 10 ^ n + 1) := by positivity
    linarith
  -- measure-theoretic preliminaries
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict Ω) := MemLp.of_eval_piLp hG
  have hgi : IntegrableOn g Ω := by
    have := hGL.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this
  set S : Set (E n) := {x | lam < ‖G x‖} with hS
  have hSs : {y | s < g y} = S := by
    ext y
    exact Real.rpow_lt_rpow_iff hlam.le (norm_nonneg _) hp0
  set I : ℝ := ∫ x in Ω ∩ S, ‖G x‖ ^ p with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae_restrict
    (ae_of_all _ fun x => by positivity)
  set f : E n → ℝ := S.indicator g with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => Set.indicator_nonneg (fun y _ => by positivity) y
  have hSm : NullMeasurableSet S (volume.restrict Ω) :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hGL.aestronglyMeasurable.norm
  have hfint : IntegrableOn f Ω := by
    refine hgi.mono' (hgi.aestronglyMeasurable.indicator₀ hSm) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    exact Set.indicator_le_self' (fun y _ => by positivity) y
  have hfS : ∫ y in Ω, f y = I := by
    rw [integral_indicator₀ hSm, Measure.restrict_restrict' hΩo.measurableSet, inter_comm]
  -- the bad set
  have hLvol : volume L ≤ ENNReal.ofReal (10 ^ n / lam ^ p * I) := by
    refine (volume_badSet_le hΩo.measurableSet (fun x hx r hr => volume_inter_cube_ge hadm hx hr)
      (fun x => by positivity) hgi (by positivity : 0 ≤ s) (by linarith : s < t)).trans ?_
    rw [hSs]
    gcongr
  have hLN : volume (L ∪ N) ≤ volume L :=
    (measure_union_le L N).trans (by rw [hN0, add_zero])
  refine ⟨v, hv.weaken (Real.toNNReal_le_toNNReal (by nlinarith)), ?_, ?_⟩
  · -- (ii)
    have hsub : {x | x ∈ Ω ∧ u x ≠ v x} ⊆ L ∪ N := by
      rintro x ⟨hx, hne⟩
      by_contra h
      exact hne (huv ⟨hx, h⟩)
    refine (measure_mono hsub).trans (hLN.trans (hLvol.trans ?_))
    gcongr
  · -- (iii)
    set T := toMeasurable volume (L ∪ N) with hT_def
    have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
    have hTvol : volume T ≤ ENNReal.ofReal (10 ^ n / lam ^ p * I) := by
      rw [hT_def, measure_toMeasurable]; exact hLN.trans hLvol
    set Gv := grad v with hGv
    have hGvi : ∀ x i, Gv x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
      intro x i; simp [hGv, grad]
    have hLv : ((Real.toNNReal (2 * K * lam) : ℝ)) = 2 * K * lam :=
      Real.coe_toNNReal _ (by positivity)
    have hGvb : ∀ x, ‖Gv x‖ ≤ n * (2 * K * lam) := by
      intro x
      refine norm_le_of_forall_abs_le (Gv x) (by positivity) fun i => ?_
      rw [hGvi, ← hLv]
      exact Sobolev.LipschitzWith.abs_fderiv_single_le hv x i
    have hwv : DeGiorgi.HasWeakGrad Gv v Ω := Sobolev.LipschitzWith.hasWeakGrad_fderiv hv hΩo
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hp
    have hu_loc : LocallyIntegrableOn u Ω :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp1)
    have hG_loc : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω := fun i =>
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hG i).locallyIntegrable hp1)
    have hv_loc : LocallyIntegrableOn v Ω := hv.continuous.locallyIntegrable.locallyIntegrableOn Ω
    have hGv_loc : ∀ i, LocallyIntegrableOn (fun x => Gv x i) Ω := by
      intro i
      have hm : Measurable fun x => Gv x i := by
        simp_rw [hGvi]; exact Sobolev.measurable_fderiv_apply_dir _
      refine ((memLp_top_of_bound hm.aestronglyMeasurable (2 * K * lam)
        (ae_of_all _ fun x => ?_)).locallyIntegrable le_top).locallyIntegrableOn Ω
      rw [Real.norm_eq_abs, hGvi, ← hLv]
      exact Sobolev.LipschitzWith.abs_fderiv_single_le hv x i
    have hdiff : DeGiorgi.HasWeakGrad (fun x => G x - Gv x) (fun x => u x - v x) Ω := by
      intro i
      have := hasWeakPartialDeriv_sub hΩo hu_loc hv_loc (hG_loc i) (hGv_loc i) (hw i) (hwv i)
      simpa only [PiLp.sub_apply] using this
    have hz := fun i => Sobolev.weakGrad_ae_eq_zero_on_zeroSet_of_locallyIntegrableOn hΩo
      (hu_loc.sub hv_loc) hdiff
      (fun i => by simp only [PiLp.sub_apply]; exact (hG_loc i).sub (hGv_loc i)) i
    have hae : ∀ᵐ x ∂(volume.restrict Ω), x ∉ T → G x - Gv x = 0 := by
      filter_upwards [ae_all_iff.2 hz, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ hxT
      have huv' : u x - v x = 0 :=
        sub_eq_zero.2 (huv ⟨hxΩ, fun h => hxT (subset_toMeasurable _ _ h)⟩)
      ext i
      simpa using hx i huv'
    set c1 : ℝ := 2 ^ p * (1 + (2 * n * K) ^ p) * lam ^ p with hc1
    have hc10 : 0 ≤ c1 := by positivity
    have hpt : ∀ᵐ x ∂(volume.restrict Ω), ‖G x - Gv x‖ₑ ^ p ≤
        T.indicator (fun _ => ENNReal.ofReal c1) x + ENNReal.ofReal (2 ^ p * f x) := by
      filter_upwards [hae] with x hx
      by_cases hxT : x ∈ T
      · rw [indicator_of_mem hxT, ← ENNReal.ofReal_add hc10 (by positivity [hf0 x]),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ‖G x‖ ^ p ≤ lam ^ p + f x := by
          by_cases h : lam < ‖G x‖
          · have : f x = g x := Set.indicator_of_mem (s := S) h g
            rw [this]; linarith
          · push Not at h
            have := Real.rpow_le_rpow (norm_nonneg _) h hp0.le
            linarith [hf0 x]
        have h2 : ‖Gv x‖ ^ p ≤ (2 * n * K) ^ p * lam ^ p := by
          rw [← Real.mul_rpow (by positivity) hlam.le]
          exact Real.rpow_le_rpow (norm_nonneg _) ((hGvb x).trans (le_of_eq (by ring)))
            hp0.le
        calc ‖G x - Gv x‖ ^ p ≤ (‖G x‖ + ‖Gv x‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le
          _ ≤ 2 ^ p * (‖G x‖ ^ p + ‖Gv x‖ ^ p) :=
              add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hp0.le
          _ ≤ 2 ^ p * ((lam ^ p + f x) + (2 * n * K) ^ p * lam ^ p) := by gcongr
          _ = c1 + 2 ^ p * f x := by rw [hc1]; ring
      · rw [hx hxT, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
        exact bot_le
    calc ∫⁻ x in Ω, ‖G x - grad v x‖ₑ ^ p
        ≤ ∫⁻ x in Ω, (T.indicator (fun _ => ENNReal.ofReal c1) x +
            ENNReal.ofReal (2 ^ p * f x)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal c1 * volume (T ∩ Ω) + ENNReal.ofReal (2 ^ p * I) := by
          rw [lintegral_add_left ((measurable_const.indicator hTm)),
            lintegral_indicator_const hTm, Measure.restrict_apply hTm,
            ← ofReal_integral_eq_lintegral_ofReal (hfint.const_mul _)
              (ae_of_all _ fun x => by positivity [hf0 x]), integral_const_mul, hfS]
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (10 ^ n / lam ^ p * I) +
            ENNReal.ofReal (2 ^ p * I) := by
          gcongr
          exact (measure_mono inter_subset_left).trans hTvol
      _ = ENNReal.ofReal ((2 ^ p * (1 + (2 * n * K) ^ p) * 10 ^ n + 2 ^ p) * I) := by
          rw [← ENNReal.ofReal_mul hc10, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hc1]
          field_simp
      _ ≤ ENNReal.ofReal (C * I) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ hI0
          have : (0 : ℝ) ≤ 10 ^ n := by positivity
          have : 0 ≤ 2 * K := by positivity
          rw [hC]
          nlinarith

/-- The Frobenius norm `|Du|(x) = (∑ᵢ ∑ⱼ (∂ᵢ uⱼ)²)^{1/2}` of a matrix field `G i j x`. -/
def matNorm {m : ℕ} (G : Fin n → Fin m → E n → ℝ) (x : E n) : ℝ :=
  √(∑ i, ∑ j, G i j x ^ 2)

/-- **Lipschitz truncation**, vector-valued case, `Ω = ℝⁿ` or a cube. `G i j` is the weak
derivative `∂ᵢ uⱼ`; `C = C(n, m, p)`. -/
theorem lipschitz_truncation_vec [NeZero n] {m : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E n), (Ω = univ ∨ ∃ c : E n, ∃ s : ℝ, 0 < s ∧ Ω = cube c s) →
      ∀ (u : E n → E m) (G : Fin n → Fin m → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
      ∀ lam : ℝ, 0 < lam →
      ∃ v : E n → E m, LipschitzWith (Real.toNNReal (C * lam)) v ∧
        volume {x | x ∈ Ω ∧ u x ≠ v x} ≤
          ENNReal.ofReal (C / lam ^ p * ∫ x in Ω ∩ {x | lam < matNorm G x}, matNorm G x ^ p) ∧
        ∫⁻ x in Ω, ENNReal.ofReal (matNorm (fun i j y =>
            G i j y - fderiv ℝ (fun z => v z j) y (EuclideanSpace.single i 1)) x ^ p) ≤
          ENNReal.ofReal (C * ∫ x in Ω ∩ {x | lam < matNorm G x}, matNorm G x ^ p) := by
  obtain ⟨C0, hC0, hT⟩ := lipschitz_truncation (n := n) hp
  have hp0 : 0 < p := by linarith
  set C : ℝ := m * C0 + (m : ℝ) ^ (p - 1) * (m * C0) + 1 with hC
  have hmC : (m : ℝ) * C0 ≤ C := by
    have : 0 ≤ (m : ℝ) ^ (p - 1) * (m * C0) := by positivity
    linarith
  have hmC' : (m : ℝ) ^ (p - 1) * (m * C0) ≤ C := by
    have : 0 ≤ (m : ℝ) * C0 := by positivity
    linarith
  refine ⟨C, by positivity, ?_⟩
  intro Ω hΩ u G hu hGm hw lam hlam
  have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
  have hpos : (0 : ENNReal) < ENNReal.ofReal p := by simpa using hp0
  set Gc : Fin m → E n → E n := fun j x => (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => G i j x
    with hGc
  have hGc_apply : ∀ j x i, Gc j x i = G i j x := fun j x i => by simp [hGc]
  have hGcm : ∀ j i, MemLp (fun x => Gc j x i) (ENNReal.ofReal p) (volume.restrict Ω) := by
    intro j i; simp_rw [hGc_apply]; exact hGm i j
  have hGcw : ∀ j, DeGiorgi.HasWeakGrad (Gc j) (fun x => u x j) Ω := by
    intro j i; simp_rw [hGc_apply]; exact hw i j
  choose v hvL hv2 hv3 using fun j =>
    hT Ω hΩ (fun x => u x j) (Gc j) (hu j) (hGcm j) (hGcw j) lam hlam
  -- the matrix norm
  set D := matNorm G with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => Real.sqrt_nonneg _
  have hnormGc : ∀ j x, ‖Gc j x‖ ≤ D x := by
    intro j x
    rw [EuclideanSpace.norm_eq, hD, matNorm]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖Gc j x i‖ ^ 2 = ∑ i, G i j x ^ 2 := by simp [hGc_apply]
      _ ≤ ∑ j', ∑ i, G i j' x ^ 2 :=
          Finset.single_le_sum (f := fun j' => ∑ i, G i j' x ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ = ∑ i, ∑ j', G i j' x ^ 2 := Finset.sum_comm
  set Gt : E n → EuclideanSpace ℝ (Fin n × Fin m) :=
    fun x => (WithLp.equiv 2 _).symm fun ij => G ij.1 ij.2 x with hGt_def
  have hGt : MemLp Gt (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun ij => by simpa [Gt] using hGm ij.1 ij.2
  have hDGt : ∀ x, D x = ‖Gt x‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, hD, matNorm, Fintype.sum_prod_type]
    simp [Gt]
  have hDi : IntegrableOn (fun x => D x ^ p) Ω := by
    have := hGt.integrable_norm_rpow hpos.ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    simp only [hDGt]; exact this
  set I := ∫ x in Ω ∩ {x | lam < D x}, D x ^ p with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae_restrict
    (ae_of_all _ fun x => by positivity [hD0 x])
  have hIj : ∀ j, ∫ x in Ω ∩ {x | lam < ‖Gc j x‖}, ‖Gc j x‖ ^ p ≤ I := by
    intro j
    have hGcL : MemLp (Gc j) (ENNReal.ofReal p) (volume.restrict Ω) := MemLp.of_eval_piLp (hGcm j)
    have hi : IntegrableOn (fun x => ‖Gc j x‖ ^ p) Ω := by
      have := hGcL.integrable_norm_rpow hpos.ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at this
      exact this
    calc _ ≤ ∫ x in Ω ∩ {x | lam < ‖Gc j x‖}, D x ^ p :=
          setIntegral_mono (hi.mono_set inter_subset_left) (hDi.mono_set inter_subset_left)
            fun x => Real.rpow_le_rpow (norm_nonneg _) (hnormGc j x) hp0.le
      _ ≤ I := by
          refine setIntegral_mono_set (hDi.mono_set inter_subset_left)
            (ae_of_all _ fun x => by positivity [hD0 x]) ?_
          refine LE.le.eventuallySubset fun x hx => ⟨hx.1, ?_⟩
          exact lt_of_lt_of_le hx.2 (hnormGc j x)
  -- assemble `v`
  set V : E n → E m := fun x => (WithLp.equiv 2 (Fin m → ℝ)).symm fun j => v j x with hV
  have hV_apply : ∀ x j, V x j = v j x := fun x j => by simp [hV]
  have hvLip : ∀ j x y, |v j x - v j y| ≤ C0 * lam * dist x y := by
    intro j x y
    have := (hvL j).dist_le_mul x y
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq] at this
    exact this
  have hVL : LipschitzWith (Real.toNNReal (m * (C0 * lam))) V := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [dist_eq_norm]
    calc ‖V x - V y‖ ≤ m * (C0 * lam * dist x y) :=
          norm_le_of_forall_abs_le _ (by positivity) fun j => by
            simpa [hV_apply] using hvLip j x y
      _ = _ := by ring
  refine ⟨V, hVL.weaken (Real.toNNReal_le_toNNReal ?_), ?_, ?_⟩
  · nlinarith
  · -- (ii)
    have hsub : {x | x ∈ Ω ∧ u x ≠ V x} ⊆ ⋃ j, {x | x ∈ Ω ∧ u x j ≠ v j x} := by
      rintro x ⟨hx, hne⟩
      by_contra h
      apply hne
      ext j
      rw [hV_apply]
      by_contra hj
      exact h (mem_iUnion.2 ⟨j, hx, hj⟩)
    calc _ ≤ volume (⋃ j, {x | x ∈ Ω ∧ u x j ≠ v j x}) := measure_mono hsub
      _ ≤ ∑ j, volume {x | x ∈ Ω ∧ u x j ≠ v j x} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin m, ENNReal.ofReal (C0 / lam ^ p * I) :=
          Finset.sum_le_sum fun j _ => (hv2 j).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hIj j) (by positivity)))
      _ = ENNReal.ofReal (m * (C0 / lam ^ p * I)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (p := (m : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [show (m : ℝ) * (C0 / lam ^ p * I) = m * C0 / lam ^ p * I by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmC hlp.le) hI0
  · -- (iii)
    have hfd : ∀ j, (fun z => V z j) = v j := fun j => funext fun z => hV_apply z j
    simp_rw [hfd]
    have hgrad_i : ∀ j x i, grad (v j) x i = fderiv ℝ (v j) x (EuclideanSpace.single i 1) := by
      intro j x i; simp [grad]
    have hpt : ∀ x, ENNReal.ofReal (matNorm (fun i j y =>
          G i j y - fderiv ℝ (v j) y (EuclideanSpace.single i 1)) x ^ p) ≤
        ENNReal.ofReal ((m : ℝ) ^ (p - 1)) * ∑ j, ‖Gc j x - grad (v j) x‖ₑ ^ p := by
      intro x
      set a : Fin m → ℝ := fun j => ‖Gc j x - grad (v j) x‖ with ha
      have ha0 : ∀ j, 0 ≤ a j := fun j => norm_nonneg _
      have hM : matNorm (fun i j y => G i j y - fderiv ℝ (v j) y (EuclideanSpace.single i 1)) x
          = √(∑ j, a j ^ 2) := by
        rw [matNorm, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        change _ = ‖Gc j x - grad (v j) x‖ ^ 2
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hGc_apply, hgrad_i]
      have h1 : √(∑ j, a j ^ 2) ≤ ∑ j, a j := by
        rw [Real.sqrt_le_iff]
        exact ⟨Finset.sum_nonneg fun j _ => ha0 j,
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => ha0 j⟩
      have h2 : (√(∑ j, a j ^ 2)) ^ p ≤ (m : ℝ) ^ (p - 1) * ∑ j, a j ^ p := by
        refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 hp0.le).trans ?_
        have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) hp
          (fun j _ => ha0 j)
        simpa using this
      rw [hM]
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
        (fun j _ => by positivity [ha0 j])]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    have hmeas : ∀ j, AEMeasurable (fun x => ‖Gc j x - grad (v j) x‖ₑ ^ p)
        (volume.restrict Ω) := by
      intro j
      have h1 : AEStronglyMeasurable (Gc j) (volume.restrict Ω) :=
        (MemLp.of_eval_piLp (hGcm j)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (grad (v j)) (volume.restrict Ω) := by
        refine (MemLp.of_eval_piLp (p := ⊤) fun i => ?_).aestronglyMeasurable
        have hm : Measurable fun x => grad (v j) x i := by
          simp_rw [hgrad_i]; exact Sobolev.measurable_fderiv_apply_dir _
        refine memLp_top_of_bound hm.aestronglyMeasurable (C0 * lam) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, hgrad_i]
        have := Sobolev.LipschitzWith.abs_fderiv_single_le (hvL j) x i
        rwa [Real.coe_toNNReal _ (by positivity)] at this
      exact (h1.sub h2).eNorm.pow_const p
    calc _ ≤ ∫⁻ x in Ω, ENNReal.ofReal ((m : ℝ) ^ (p - 1)) *
            ∑ j, ‖Gc j x - grad (v j) x‖ₑ ^ p := lintegral_mono hpt
      _ = ENNReal.ofReal ((m : ℝ) ^ (p - 1)) *
            ∑ j, ∫⁻ x in Ω, ‖Gc j x - grad (v j) x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun j _ => hmeas j]
      _ ≤ ENNReal.ofReal ((m : ℝ) ^ (p - 1)) * ∑ _j : Fin m, ENNReal.ofReal (C0 * I) := by
          gcongr with j
          exact (hv3 j).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hIj j) hC0.le))
      _ = ENNReal.ofReal ((m : ℝ) ^ (p - 1) * (m * C0) * I) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmC' hI0)

end Rigidity.Truncation
