/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Sobolev.PoincareBox
import Sobolev.Poincare1D
import Sobolev.LipschitzSet
import Sobolev.ChartCoordinates

/-!
# Weighted Poincare inequality at the boundary (Lemma 5.7)

Core lemma in graph coordinates (`core_graph`) and the final statement
`weighted_poincare_boundary` for a Lipschitz chart.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal NNReal

namespace Sobolev

section core

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- The constant of the weighted 1D Poincare inequality. -/
def c1 (p : ℝ) : ℝ≥0∞ := (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1)

lemma c1_ne_top (p : ℝ) (hp : 1 ≤ p) : c1 p ≠ ∞ := by
  unfold c1
  have : 0 ≤ p := by linarith
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg this
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))

/-- One-dimensional estimate along a vertical slice. -/
lemma slice_bound {w : E → ℝ} {V : Set E} (hV : IsOpen V) (hw : ContDiffOn ℝ 1 w V)
    {x' : Fin m → ℝ} {h b : ℝ} (hh : 0 < h) (hb1 : -h ≤ b) (hb2 : b ≤ h)
    (hslice : ∀ t ∈ Ioo (-3 * h) b, pt t x' ∈ V) {p : ℝ} (hp : 1 ≤ p) (α : ℝ) :
    ∫⁻ t in Ioo (-3 * h) b, ‖w (pt t x') - α‖ₑ ^ p ≤
      4 * c1 p * ((∫⁻ t in Ioo (-3 * h) (-2 * h), ‖w (pt t x') - α‖ₑ ^ p) +
        ∫⁻ t in Ioo (-3 * h) b, ENNReal.ofReal (b - t) ^ p * ‖fderiv ℝ w (pt t x')‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  set γ : ℝ → E := fun t => pt 0 x' + t • lastVec m with hγ
  have hγpt : ∀ t, pt t x' = γ t := fun t => pt_eq t x'
  have hγd : ∀ t, HasDerivAt γ (lastVec m) t := fun t => by
    exact (((hasDerivAt_id t).smul_const (lastVec m)).const_add (pt 0 x')).congr_deriv
      (one_smul _ _)
  have hγc : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  set φ : ℝ → ℝ := fun t => w (pt t x') with hφdef
  have hφγ : φ = w ∘ γ := funext fun t => by simp only [hφdef, Function.comp_apply, hγpt]
  have hφ : ContDiffOn ℝ 1 φ (Ioo (-3 * h) b) := by
    rw [hφγ]
    refine hw.comp hγc.contDiffOn fun t ht => ?_
    rw [← hγpt]; exact hslice t ht
  have hE : Ioo (-3 * h) (-2 * h) ⊆ Ioo (-3 * h) b :=
    Ioo_subset_Ioo_right (by linarith)
  have hmir := weighted_poincare_1d_mirror hφ hp hE α
  rw [Real.volume_Ioo] at hmir
  have hder : ∀ t ∈ Ioo (-3 * h) b, ‖deriv φ t‖ₑ ≤ ‖fderiv ℝ w (pt t x')‖ₑ := by
    intro t ht
    have hdiff : DifferentiableAt ℝ w (pt t x') :=
      ((hw.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hslice t ht)))
    have : HasDerivAt φ (fderiv ℝ w (pt t x') (lastVec m)) t := by
      have h1 : HasFDerivAt w (fderiv ℝ w (γ t)) (γ t) := by
        rw [← hγpt]; exact hdiff.hasFDerivAt
      have h2 := h1.comp_hasDerivAt t (hγd t)
      rw [← hγpt] at h2
      rw [hφγ]; exact h2
    rw [this.deriv]
    exact enorm_fderiv_apply_single_le _ (Fin.last m)
  have hZ : ∫⁻ t in Ioo (-3 * h) b, (ENNReal.ofReal (b - t) * ‖deriv φ t‖ₑ) ^ p ≤
      ∫⁻ t in Ioo (-3 * h) b, ENNReal.ofReal (b - t) ^ p * ‖fderiv ℝ w (pt t x')‖ₑ ^ p := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hder t ht) hp0)
  have hlen : ENNReal.ofReal (b - -3 * h) ≤ 4 * ENNReal.ofReal h := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvol : ENNReal.ofReal (-2 * h - -3 * h) = ENNReal.ofReal h := by congr 1; ring
  rw [hvol] at hmir
  have hmir2 : ENNReal.ofReal h * ∫⁻ t in Ioo (-3 * h) b, ‖φ t - α‖ₑ ^ p ≤
      ENNReal.ofReal h * (4 * c1 p * ((∫⁻ t in Ioo (-3 * h) (-2 * h), ‖φ t - α‖ₑ ^ p) +
        ∫⁻ t in Ioo (-3 * h) b, ENNReal.ofReal (b - t) ^ p * ‖fderiv ℝ w (pt t x')‖ₑ ^ p)) := by
    refine hmir.trans ?_
    unfold c1
    calc _ ≤ (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * (4 * ENNReal.ofReal h) *
          ((∫⁻ t in Ioo (-3 * h) (-2 * h), ‖φ t - α‖ₑ ^ p) +
            ∫⁻ t in Ioo (-3 * h) b, ENNReal.ofReal (b - t) ^ p * ‖fderiv ℝ w (pt t x')‖ₑ ^ p) := by
          gcongr
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hh) ENNReal.ofReal_ne_top).1 hmir2

/-- The cube `(-r,r)^m` in the horizontal variables. -/
def cubeA (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) := Set.pi univ fun _ => Ioo (-r) r

/-- The region of points of `ℝ^{m+1}` over the cube `(-r,r)^m`, above `-3h` and below the graph
level `F`. -/
def graphRegion {m : ℕ} (F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r h : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | init' z ∈ cubeA m r ∧ -3 * h < z (Fin.last m) ∧ z (Fin.last m) < F z}

lemma measurableSet_cubeA (r : ℝ) : MeasurableSet (cubeA m r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma measurable_init' : Measurable (init' : E → Fin m → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact (show Continuous fun z : E => z (Fin.castSucc i) by fun_prop).measurable

lemma measurableSet_graphRegion {F : E → ℝ} (hF : Continuous F) (r h : ℝ) :
    MeasurableSet (graphRegion F r h) := by
  have h1 : Measurable fun z : E => z (Fin.last m) :=
    (show Continuous fun z : E => z (Fin.last m) by fun_prop).measurable
  have e : graphRegion F r h = init' ⁻¹' cubeA m r ∩
      ({z | -3 * h < z (Fin.last m)} ∩ {z | z (Fin.last m) < F z}) := by
    ext z; simp [graphRegion]
  rw [e]
  refine ((measurable_init' (measurableSet_cubeA r)).inter ?_)
  exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 hF.measurable)

/-- **Core of Lemma 5.7, in graph coordinates.** -/
theorem core_graph {w : E → ℝ} {V : Set E} {F : E → ℝ} {r h p : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (hrh : r ≤ h) (hwm : Measurable w) (hV : IsOpen V) (hw : ContDiffOn ℝ 1 w V)
    (hFc : Continuous F) (hFinv : ∀ z (s : ℝ), F (z + s • lastVec m) = F z)
    (hFb : ∀ x' ∈ cubeA m r, |F (pt 0 x')| ≤ h) (hUV : graphRegion F r h ⊆ V) :
    ∃ α : ℝ, ∫⁻ z in graphRegion F r h, ‖w z - α‖ₑ ^ p ≤
      4 * c1 p * (ENNReal.ofReal (2 * ((m : ℝ) + 1)) ^ p + 1) *
        ∫⁻ z in graphRegion F r h,
          ENNReal.ofReal (F z - z (Fin.last m)) ^ p * ‖fderiv ℝ w z‖ₑ ^ p := by
  have hh : 0 < h := lt_of_lt_of_le hr hrh
  have hp0 : 0 ≤ p := by linarith
  set A := cubeA m r with hAdef
  set U := graphRegion F r h with hUdef
  have hFpt : ∀ t x', F (pt t x') = F (pt 0 x') := fun t x' => by
    rw [pt_eq t x']; exact hFinv _ _
  have hUmem : ∀ x' t, pt t x' ∈ U ↔ x' ∈ A ∧ t ∈ Ioo (-3 * h) (F (pt 0 x')) := by
    intro x' t
    simp [U, graphRegion, hFpt, A]
  have hAm : MeasurableSet A := measurableSet_cubeA r
  have hUm : MeasurableSet U := measurableSet_graphRegion hFc r h
  set a : E := pt (-3 * h) (fun _ => -r) with ha
  set b : E := pt (-2 * h) (fun _ => r) with hb
  have hTmem : ∀ x' t, pt t x' ∈ Box a b ↔ x' ∈ A ∧ t ∈ Ioo (-3 * h) (-2 * h) := by
    intro x' t
    simp only [Box, mem_ofPred_eq,
      Fin.forall_fin_succ' (P := fun i => a i < pt t x' i ∧ pt t x' i < b i)]
    simp [ha, hb, A, cubeA, Set.mem_pi]
  have hTU : Box a b ⊆ U := by
    intro z hz
    rw [← pt_init' z] at hz ⊢
    obtain ⟨hx, ht⟩ := (hTmem _ _).1 hz
    refine (hUmem _ _).2 ⟨hx, ht.1, lt_of_lt_of_le ht.2 ?_⟩
    have := (abs_le.1 (hFb _ hx)).1
    linarith
  have hTm : MeasurableSet (Box a b) := measurableSet_Box a b
  have hab : ∀ i, a i < b i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ha, hb]; linarith
    · simp only [ha, neg_mul, pt_castSucc, hb, neg_lt_self_iff]; exact hr
  have hL : ∀ i, b i - a i ≤ 2 * h := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ha, hb]; linarith
    · simp [ha, hb]; linarith
  obtain ⟨α, hα⟩ := poincare_box_exists hab (hw.mono (hTU.trans hUV)) hp hL
  refine ⟨α, ?_⟩
  set g1 : E → ℝ≥0∞ := fun z => ‖w z - α‖ₑ ^ p with hg1
  set g2 : E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (F z - z (Fin.last m)) ^ p * ‖fderiv ℝ w z‖ₑ ^ p with hg2
  have hg1m : Measurable g1 := (hwm.sub_const α).eNorm.pow_const p
  have hg2m : Measurable g2 := by
    refine Measurable.mul (Measurable.pow_const ?_ p) ((measurable_fderiv ℝ w).eNorm.pow_const p)
    exact ENNReal.measurable_ofReal.comp
      (hFc.measurable.sub (show Continuous fun z : E => z (Fin.last m) by fun_prop).measurable)
  have hGm : ∀ x' : Fin m → ℝ, MeasurableSet (Ioo (-3 * h) (F (pt 0 x'))) :=
    fun _ => measurableSet_Ioo
  have hGm' : ∀ x' : Fin m → ℝ, MeasurableSet (Ioo (-3 * h) (-2 * h)) := fun _ => measurableSet_Ioo
  -- Fubini on `U` and on the box
  have hX := lintegral_slice_le hUm A _ hGm hAm hUmem g1
  have hYeq := lintegral_slice_eq hTm A _ hGm' hAm hTmem hg1m
  have hZeq := lintegral_slice_eq hUm A _ hGm hAm hUmem hg2m
  -- 1D estimate on every slice
  have hslice : ∀ x' ∈ A, ∫⁻ t in Ioo (-3 * h) (F (pt 0 x')), g1 (pt t x') ≤
      4 * c1 p * ((∫⁻ t in Ioo (-3 * h) (-2 * h), g1 (pt t x')) +
        ∫⁻ t in Ioo (-3 * h) (F (pt 0 x')), g2 (pt t x')) := by
    intro x' hx'
    have hb := abs_le.1 (hFb x' hx')
    have := slice_bound hV hw (x' := x') (b := F (pt 0 x')) hh hb.1 hb.2
      (fun t ht => hUV ((hUmem x' t).2 ⟨hx', ht⟩)) hp α
    have heq : ∫⁻ t in Ioo (-3 * h) (F (pt 0 x')), g2 (pt t x') =
        ∫⁻ t in Ioo (-3 * h) (F (pt 0 x')),
          ENNReal.ofReal (F (pt 0 x') - t) ^ p * ‖fderiv ℝ w (pt t x')‖ₑ ^ p :=
      setLIntegral_congr_fun measurableSet_Ioo (fun t _ => by simp only [hg2, pt_last, hFpt])
    rw [heq]; exact this
  have hYm : Measurable fun x' : Fin m → ℝ => ∫⁻ t in Ioo (-3 * h) (-2 * h), g1 (pt t x') :=
    measurable_lintegral_pt hg1m (volume.restrict (Ioo (-3 * h) (-2 * h)))
  have hmain : ∫⁻ z in U, g1 z ≤ 4 * c1 p * ((∫⁻ z in Box a b, g1 z) + ∫⁻ z in U, g2 z) := by
    calc _ ≤ _ := hX
      _ ≤ ∫⁻ x' in A, 4 * c1 p * ((∫⁻ t in Ioo (-3 * h) (-2 * h), g1 (pt t x')) +
          ∫⁻ t in Ioo (-3 * h) (F (pt 0 x')), g2 (pt t x')) :=
          setLIntegral_mono' hAm hslice
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (c1_ne_top p hp)),
            lintegral_add_left hYm, hYeq, hZeq]
  -- Poincare on the box
  have hbox : ∫⁻ z in Box a b, g1 z ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1)) ^ p *
      ∫⁻ z in U, g2 z := by
    refine hα.trans ?_
    have hc : ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (2 * h)) =
        ENNReal.ofReal (2 * ((m : ℝ) + 1)) * ENNReal.ofReal h := by
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * ((m : ℝ) + 1))]
      congr 1; push_cast; ring
    rw [hc, ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
    refine mul_le_mul' le_rfl ?_
    calc ∫⁻ z in Box a b, ENNReal.ofReal h ^ p * ‖fderiv ℝ w z‖ₑ ^ p
        ≤ ∫⁻ z in Box a b, g2 z := by
          refine setLIntegral_mono' hTm fun z hz => ?_
          rw [← pt_init' z] at hz
          obtain ⟨hx, ht⟩ := (hTmem _ _).1 hz
          have h1 := (abs_le.1 (hFb _ hx)).1
          rw [← pt_init' z]
          simp only [hg2, pt_last, hFpt]
          refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0) le_rfl
          have := ht.2
          linarith
      _ ≤ ∫⁻ z in U, g2 z := lintegral_mono_set hTU
  have hfin := hmain.trans (mul_le_mul' le_rfl (add_le_add hbox le_rfl))
  refine hfin.trans (le_of_eq ?_)
  ring

end core

section final

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Sup-norm bound for the Euclidean norm. -/
lemma norm_le_card_mul {z : E} {s : ℝ} (hs : 0 ≤ s) (hz : ∀ i, |z i| ≤ s) :
    ‖z‖ ≤ ((m : ℝ) + 1) * s := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ i, ‖z i‖ ^ 2 ≤ s ^ 2 := fun i => by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin (m + 1), s ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = ((m : ℝ) + 1) * s ^ 2 := by simp
    _ ≤ (((m : ℝ) + 1) * s) ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        nlinarith [sq_nonneg s]

/-- The constant of the boundary Poincare inequality. -/
def boundaryConst (m : ℕ) (p : ℝ) (L : ℝ) : ℝ≥0∞ :=
  4 * c1 p * (ENNReal.ofReal (2 * ((m : ℝ) + 1)) ^ p + 1) * ENNReal.ofReal (1 + L) ^ p

/-- **Lemma 5.7** (Conti-Zwicknagl), weighted Poincare inequality at a boundary point, in
dimension `m + 1`. -/
theorem weighted_poincare_boundary {Ω : Set E} (hΩ : IsOpen Ω) {L : ℝ≥0} (hL : 1 ≤ L) {ε : ℝ}
    {x ν : E} {f : E → ℝ} (hx : x ∈ frontier Ω) (hν : ‖ν‖ = 1) (hf : LipschitzWith L f)
    (hinv : ∀ y (t : ℝ), f (y + t • ν) = f y)
    (hch : ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y})
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (hrε : 16 * ((m : ℝ) + 1) * L * r ≤ ε)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω ∩ ball x r, ‖u y - α‖ₑ ^ p ≤ boundaryConst m p L *
      ∫⁻ y in Ω, ENNReal.ofReal (Metric.infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨Φ, hΦ⟩ := exists_rot_to_last (m := m) hν
  set ψ : E → E := chartMap x Φ with hψ
  set h : ℝ := (L : ℝ) * ((m : ℝ) + 1) * r with hh
  have hrh : r ≤ h := by
    have h1 : (1 : ℝ) ≤ L * ((m : ℝ) + 1) := by nlinarith
    rw [hh]; nlinarith
  have hh0 : 0 < h := lt_of_lt_of_le hr hrh
  have hε : 16 * h ≤ ε := by
    have : 16 * h = 16 * ((m : ℝ) + 1) * L * r := by rw [hh]; ring
    linarith
  have hε0 : 0 < ε := by linarith
  -- measurable modification of `u`
  classical
  set ũ : E → ℝ := Ω.piecewise u (fun _ => 0) with hũ
  have hũΩ : ∀ y ∈ Ω, ũ y = u y := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hũm : Measurable ũ :=
    hu.continuousOn.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hũd : ∀ y ∈ Ω, fderiv ℝ ũ y = fderiv ℝ u y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => hũΩ z hz)
  have hũc : ContDiffOn ℝ 1 ũ Ω := hu.congr hũΩ
  -- graph coordinates
  set F : E → ℝ := fun z => f (ψ z) - inner ℝ ν x with hF
  have hψc : Continuous ψ := (contDiff_chartMap x Φ (n := 1)).continuous
  have hFc : Continuous F := (hf.continuous.comp hψc).sub continuous_const
  have hFinv : ∀ z (s : ℝ), F (z + s • lastVec m) = F z := by
    intro z s
    simp only [hF, hψ, chartMap_add_smul hΦ, hinv]
  have hFpt : ∀ t x', F (pt t x') = F (pt 0 x') := fun t x' => by
    rw [pt_eq t x']; exact hFinv _ _
  have hxe : inner ℝ ν x = f x := chart_frontier_eq hΩ hf hch hx (mem_ball_self hε0)
  have hFlip : ∀ z, |F z| ≤ L * ‖z‖ := by
    intro z
    have := hf.dist_le_mul (ψ z) x
    rw [Real.dist_eq, dist_chartMap] at this
    simp only [hF, hxe]
    exact this
  have hnorm0 : ∀ x' ∈ cubeA m r, ‖pt 0 x'‖ ≤ ((m : ℝ) + 1) * r := by
    intro x' hx'
    refine norm_le_card_mul hr.le fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hr.le]
    · simp only [pt_castSucc]
      have := hx' j (mem_univ _)
      exact abs_le.2 ⟨this.1.le, this.2.le⟩
  have hFb : ∀ x' ∈ cubeA m r, |F (pt 0 x')| ≤ h := by
    intro x' hx'
    refine (hFlip _).trans ?_
    rw [hh]
    calc (L : ℝ) * ‖pt 0 x'‖ ≤ L * (((m : ℝ) + 1) * r) := by
          gcongr; exact hnorm0 x' hx'
      _ = _ := by ring
  -- points of the graph region are close to `x`
  have hUnorm : ∀ z ∈ graphRegion F r h, ‖z‖ < 4 * h := by
    intro z hz
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have hFz : F z ≤ h := by
      have := hFb (init' z) hz1
      have e : F z = F (pt 0 (init' z)) := by
        conv_lhs => rw [← pt_init' z]
        exact hFpt _ _
      linarith [(abs_le.1 this).2]
    have hzeq : z = pt 0 (init' z) + (z (Fin.last m)) • lastVec m := by
      rw [← pt_eq, pt_init']
    have h1 : ‖z‖ ≤ ‖pt 0 (init' z)‖ + |z (Fin.last m)| := by
      conv_lhs => rw [hzeq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_lastVec, mul_one, Real.norm_eq_abs]
    have h2 := hnorm0 _ hz1
    have h3 : |z (Fin.last m)| < 3 * h := abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : ((m : ℝ) + 1) * r ≤ h := by rw [hh]; nlinarith
    linarith
  have hU4 : ∀ z ∈ graphRegion F r h, ‖z‖ < ε / 4 := fun z hz => by
    have := hUnorm z hz; linarith
  have hψdist : ∀ z, dist (ψ z) x = ‖z‖ := dist_chartMap
  have hψinner : ∀ z, inner ℝ ν (ψ z) = inner ℝ ν x + z (Fin.last m) := inner_chartMap hΦ
  -- membership in `Ω`
  have hmemΩ : ∀ z, ‖z‖ < ε → z (Fin.last m) < F z → ψ z ∈ Ω := by
    intro z hz1 hz2
    have : ψ z ∈ ball x ε ∩ {y | inner ℝ ν y < f y} := by
      refine ⟨by rw [mem_ball, hψdist]; exact hz1, ?_⟩
      change inner ℝ ν (ψ z) < f (ψ z)
      rw [hψinner]; simp only [hF] at hz2; linarith
    rw [← hch] at this; exact this.2
  have hUV : graphRegion F r h ⊆ ψ ⁻¹' Ω := fun z hz =>
    hmemΩ z (by linarith [hU4 z hz]) hz.2.2
  have hV : IsOpen (ψ ⁻¹' Ω) := hΩ.preimage hψc
  have hwc : ContDiffOn ℝ 1 (fun z => ũ (ψ z)) (ψ ⁻¹' Ω) :=
    hũc.comp (contDiff_chartMap x Φ).contDiffOn (fun z hz => hz)
  obtain ⟨α, hα⟩ := core_graph (w := fun z => ũ (ψ z)) hp hr hrh (hũm.comp hψc.measurable) hV hwc
    hFc hFinv hFb hUV
  refine ⟨α, ?_⟩
  have hUm : MeasurableSet (graphRegion F r h) := measurableSet_graphRegion hFc r h
  have hemb := chartMap_measurableEmbedding x Φ
  have hmp := chartMap_measurePreserving x Φ
  -- left side
  have hleft : ∫⁻ y in Ω ∩ ball x r, ‖u y - α‖ₑ ^ p ≤
      ∫⁻ z in graphRegion F r h, ‖ũ (ψ z) - α‖ₑ ^ p := by
    calc ∫⁻ y in Ω ∩ ball x r, ‖u y - α‖ₑ ^ p
        = ∫⁻ y in Ω ∩ ball x r, ‖ũ y - α‖ₑ ^ p :=
          setLIntegral_congr_fun (hΩ.measurableSet.inter measurableSet_ball)
            (fun y hy => by rw [hũΩ y hy.1])
      _ = ∫⁻ z in ψ ⁻¹' (Ω ∩ ball x r), ‖ũ (ψ z) - α‖ₑ ^ p :=
          (hmp.setLIntegral_comp_preimage_emb hemb (fun y => ‖ũ y - α‖ₑ ^ p) _).symm
      _ ≤ _ := by
          refine lintegral_mono_set fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := hz
          rw [mem_ball, hψdist] at hz2
          have hzr : ∀ i, |z i| < r := fun i =>
            lt_of_le_of_lt (by simpa using PiLp.norm_apply_le z i) hz2
          have hzl := hzr (Fin.last m)
          have hzF : z (Fin.last m) < F z := by
            have : ψ z ∈ ball x ε ∩ Ω := ⟨by rw [mem_ball, hψdist]; linarith, hz1⟩
            rw [hch] at this
            have h2 := this.2
            simp only [mem_ofPred_eq, hψinner] at h2
            simp only [hF]; linarith
          refine ⟨fun i _ => ?_, by linarith [(abs_lt.1 hzl).1], hzF⟩
          exact abs_lt.1 (hzr (Fin.castSucc i))
  -- right side
  have hright : ∫⁻ z in graphRegion F r h,
        ENNReal.ofReal (F z - z (Fin.last m)) ^ p * ‖fderiv ℝ (fun z => ũ (ψ z)) z‖ₑ ^ p ≤
      ENNReal.ofReal (1 + L) ^ p * ∫⁻ y in Ω,
        ENNReal.ofReal (Metric.infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
    calc _ ≤ ∫⁻ z in graphRegion F r h, ENNReal.ofReal (1 + L) ^ p *
          (ENNReal.ofReal (Metric.infDist (ψ z) (frontier Ω)) ^ p * ‖fderiv ℝ u (ψ z)‖ₑ ^ p) := by
          refine setLIntegral_mono' hUm fun z hz => ?_
          have hzΩ : ψ z ∈ Ω := hUV hz
          have hden : ‖fderiv ℝ (fun z => ũ (ψ z)) z‖ₑ = ‖fderiv ℝ u (ψ z)‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, fderiv_comp_chartMap ũ z,
              hũd _ hzΩ]
          rw [hden]
          suffices key : ENNReal.ofReal (F z - z (Fin.last m)) ≤
              ENNReal.ofReal (1 + L) * ENNReal.ofReal (Metric.infDist (ψ z) (frontier Ω)) by
            calc _ ≤ (ENNReal.ofReal (1 + L) *
                    ENNReal.ofReal (Metric.infDist (ψ z) (frontier Ω))) ^ p *
                  ‖fderiv ℝ u (ψ z)‖ₑ ^ p := mul_le_mul' (ENNReal.rpow_le_rpow key hp0) le_rfl
              _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc]
          have hdist := chart_dist_estimate hΩ hf hch hν hx hzΩ
            (by rw [hψdist]; linarith [hU4 z hz])
            (by
              rw [hψinner]
              have := hz.2.1
              have h3 := hz.2.2
              have : F z ≤ h := by
                have := hFb (init' z) hz.1
                have e : F z = F (pt 0 (init' z)) := by
                  conv_lhs => rw [← pt_init' z]
                  exact hFpt _ _
                linarith [(abs_le.1 this).2]
              simp only [hF] at *
              linarith)
          rw [hψinner] at hdist
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + L)]
          refine ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) ?_)
          rw [show f (ψ z) - (inner ℝ ν x + z (Fin.last m)) = F z - z (Fin.last m) by
            simp only [hF]; ring] at hdist
          exact hdist
      _ = ENNReal.ofReal (1 + L) ^ p * ∫⁻ z in graphRegion F r h,
          ENNReal.ofReal (Metric.infDist (ψ z) (frontier Ω)) ^ p * ‖fderiv ℝ u (ψ z)‖ₑ ^ p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [hmp.setLIntegral_comp_emb hemb
            (fun y => ENNReal.ofReal (Metric.infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p)]
          refine lintegral_mono_set ?_
          rintro _ ⟨z, hz, rfl⟩
          exact hUV hz
  refine hleft.trans (hα.trans ?_)
  calc _ ≤ 4 * c1 p * (ENNReal.ofReal (2 * ((m : ℝ) + 1)) ^ p + 1) * (ENNReal.ofReal (1 + L) ^ p *
        ∫⁻ y in Ω, ENNReal.ofReal (Metric.infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p) :=
        mul_le_mul' le_rfl hright
    _ = _ := by unfold boundaryConst; ring

/-- Version of `weighted_poincare_boundary` for a general dimension `d ≠ 0`
(the constant is `boundaryConst (d - 1) p L`). -/
theorem weighted_poincare_boundary_dim {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {L : ℝ≥0} (hL : 1 ≤ L) {ε : ℝ}
    {x ν : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : x ∈ frontier Ω) (hν : ‖ν‖ = 1) (hf : LipschitzWith L f)
    (hinv : ∀ y (t : ℝ), f (y + t • ν) = f y)
    (hch : ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y})
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (hrε : 16 * (d : ℝ) * L * r ≤ ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω ∩ ball x r, ‖u y - α‖ₑ ^ p ≤ boundaryConst (d - 1) p L *
      ∫⁻ y in Ω, ENNReal.ofReal (Metric.infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  simp only [Nat.add_sub_cancel]
  push_cast at hrε
  exact weighted_poincare_boundary hΩ hL hx hν hf hinv hch hp hr hrε hu

end final

end Sobolev
