/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Rigidity.Piola

/-!
# The Piola identity for weak Jacobians

Self-contained (Mathlib and `Piola.lean` only).

* `Piola.IsWeakJacobian Ω u G`: elementary form of "`u ∈ W^{1,∞}_loc(Ω)` with weak Jacobian `G`";
* `Piola.integral_cof_jacC_mul_fderiv`: integrated classical Piola identity for `C²` fields;
* `Piola.weak_piola`: for every row `a` and `φ ∈ C_c^∞(Ω)`, `∫ ∑_j (cof G)_{aj} ∂_jφ = 0`.
  Proof: mollify (`moll`), the Jacobian of `ρ_ε ⋆ u` is `ρ_ε ⋆ G` on compacts, apply the classical
  identity and integrate by parts, pass to the limit by dominated convergence (Lebesgue points of
  `G`, local boundedness, continuity of the polynomial `cof`).

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Set Filter Topology Finset Matrix
open scoped Convolution ContDiff

noncomputable section

namespace Piola

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Integrated classical Piola identity -/

lemma contDiff_jacC {v : Fin n → 𝔼 → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i)) (i j : Fin n) :
    ContDiff ℝ 1 (fun y => jacC v y i j) := by
  have := (hv i).fderiv_right (m := 1) (by norm_num)
  exact (ev j).contDiff.comp this

lemma contDiff_cof_jacC {v : Fin n → 𝔼 → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i)) (a j : Fin n) :
    ContDiff ℝ 1 (fun y => cof (jacC v y) a j) := by
  simp_rw [cof_apply]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · exact contDiff_const.mul (contDiff_prod fun i _ => contDiff_jacC hv i (σ i))
  · exact contDiff_const

/-- Integrated form of the classical Piola identity: for `C²` components `v i` and a test function
`φ` (smooth, compactly supported), `∫ ∑_j (cof Dv)_{aj} ∂_jφ = 0`. -/
theorem integral_cof_jacC_mul_fderiv {v : Fin n → 𝔼 → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Fin n) :
    ∫ x, ∑ j, cof (jacC v x) a j * fderiv ℝ φ x (e j) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : ∀ j, Continuous fun x => fderiv ℝ φ x (e j) := fun j =>
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : ∀ j, HasCompactSupport fun x => fderiv ℝ φ x (e j) := fun j =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : 𝔼 →L[ℝ] ℝ => L (e j)) (by simp)
  have hf1 : ∀ j, ContDiff ℝ 1 fun y => cof (jacC v y) a j := contDiff_cof_jacC hv a
  have hint : ∀ j, ∫ x, cof (jacC v x) a j * fderiv ℝ φ x (e j) =
      - ∫ x, fderiv ℝ (fun y => cof (jacC v y) a j) x (e j) * φ x := by
    intro j
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact (((hf1 j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ.continuous |>.integrable_of_hasCompactSupport (hc.mul_left)
    · exact ((hf1 j).continuous.mul (hdφ j)).integrable_of_hasCompactSupport ((hdc j).mul_left)
    · exact ((hf1 j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact fun x _ => ((hf1 j).differentiable one_ne_zero) x
    · exact fun x _ => (hφ1.differentiable one_ne_zero) x
  have hi : ∀ j, Integrable fun x => cof (jacC v x) a j * fderiv ℝ φ x (e j) := fun j =>
    ((hf1 j).continuous.mul (hdφ j)).integrable_of_hasCompactSupport ((hdc j).mul_left)
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [hint]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  have hi2 : ∀ j, Integrable fun x => fderiv ℝ (fun y => cof (jacC v y) a j) x (e j) * φ x :=
    fun j => (((hf1 j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ.continuous |>.integrable_of_hasCompactSupport (hc.mul_left)
  rw [← integral_finsetSum _ fun j _ => hi2 j]
  have : ∀ x, ∑ j, fderiv ℝ (fun y => cof (jacC v y) a j) x (e j) * φ x = 0 := by
    intro x
    rw [← Finset.sum_mul, div_cof_jacC_eq_zero (fun i => (hv i).contDiffAt) a, zero_mul]
  simp [this]

/-! ### Mollification -/

/-- Mollification `ρ ⋆ g` with the normalized bump `ρ`. -/
def moll (ρ : ContDiffBump (0 : 𝔼)) (g : 𝔼 → ℝ) : 𝔼 → ℝ :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

lemma moll_apply (ρ : ContDiffBump (0 : 𝔼)) (g : 𝔼 → ℝ) (x : 𝔼) :
    moll ρ g x = ∫ t, ρ.normed volume t * g (x - t) := by
  simp [moll, convolution_def]

lemma contDiff_moll (ρ : ContDiffBump (0 : 𝔼)) {g : 𝔼 → ℝ} (hg : LocallyIntegrable g volume) :
    ContDiff ℝ ∞ (moll ρ g) :=
  (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
    (ρ.contDiff_normed (μ := volume)) hg

lemma abs_moll_le (ρ : ContDiffBump (0 : 𝔼)) {g : 𝔼 → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) (x : 𝔼) :
    |moll ρ g x| ≤ C := by
  rw [moll_apply]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 : Integrable fun t => ρ.normed volume t * C :=
    (ρ.integrable_normed (μ := volume)).mul_const C
  calc |∫ t, ρ.normed volume t * g (x - t)| = ‖∫ t, ρ.normed volume t * g (x - t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, ρ.normed volume t * C := by
        refine norm_integral_le_of_norm_le h1 (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed t), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC _) (ρ.nonneg_normed t)
    _ = C := by rw [integral_mul_const, ρ.integral_normed (μ := volume), one_mul]

lemma fderiv_moll_apply (ρ : ContDiffBump (0 : 𝔼)) {g : 𝔼 → ℝ} (hg : LocallyIntegrable g volume)
    (x : 𝔼) (j : Fin n) :
    fderiv ℝ (moll ρ g) x (e j) = ∫ t, fderiv ℝ (ρ.normed volume) t (e j) * g (x - t) := by
  have h := (ρ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ρ.contDiff_normed (μ := volume)).of_le (by exact_mod_cast le_top)) hg x
  rw [moll, h.fderiv, convolution_def]
  have hex := ((ρ.hasCompactSupport_normed (μ := volume)).fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL 𝔼)
    (((ρ.contDiff_normed (μ := volume)).of_le (by exact_mod_cast le_top)).continuous_fderiv
      one_ne_zero) hg x
  rw [ContinuousLinearMap.integral_apply hex]
  simp

/-- The reflected, translated mollifier `y ↦ ρ(x - y)` is smooth with compact support in the closed
ball `closedBall x ρ.rOut`. -/
lemma refl_bump (ρ : ContDiffBump (0 : 𝔼)) (x : 𝔼) :
    ContDiff ℝ ∞ (fun y => ρ.normed volume (x - y)) ∧
    HasCompactSupport (fun y => ρ.normed volume (x - y)) ∧
    tsupport (fun y => ρ.normed volume (x - y)) ⊆ closedBall x ρ.rOut ∧
    ∀ y j, fderiv ℝ (fun y => ρ.normed volume (x - y)) y (e j) =
      - fderiv ℝ (ρ.normed volume) (x - y) (e j) := by
  have hsub : Function.support (fun y => ρ.normed volume (x - y)) ⊆ closedBall x ρ.rOut := by
    intro y hy
    have : x - y ∈ ball (0 : 𝔼) ρ.rOut := by
      rw [← ρ.support_normed_eq (μ := volume)]; exact hy
    rw [mem_ball_zero_iff] at this
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact this.le
  have hts : tsupport (fun y => ρ.normed volume (x - y)) ⊆ closedBall x ρ.rOut :=
    closure_minimal hsub isClosed_closedBall
  refine ⟨(ρ.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.intro (isCompact_closedBall x ρ.rOut) fun y hy => ?_, hts, ?_⟩
  · by_contra h
    exact hy (hsub h)
  · intro y j
    have h1 : HasFDerivAt (fun y : 𝔼 => x - y) (-(ContinuousLinearMap.id ℝ 𝔼)) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 :=
      (((ρ.contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero)
        (x - y)).hasFDerivAt.comp y h1
    have h3 : HasFDerivAt (fun y => ρ.normed volume (x - y)) _ y := h2
    rw [h3.fderiv]
    simp

lemma fderiv_moll_eq (ρ : ContDiffBump (0 : 𝔼)) {u G : 𝔼 → ℝ}
    (hu : LocallyIntegrable u volume) {S : Set 𝔼} (j : Fin n)
    (hweak : ∀ ψ : 𝔼 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      ∫ y, u y * fderiv ℝ ψ y (e j) = -∫ y, G y * ψ y)
    (x : 𝔼) (hx : closedBall x ρ.rOut ⊆ S) :
    fderiv ℝ (moll ρ u) x (e j) = moll ρ G x := by
  obtain ⟨h1, h2, h3, h4⟩ := refl_bump ρ x
  have := hweak _ h1 h2 (h3.trans hx)
  rw [fderiv_moll_apply ρ hu, moll_apply]
  rw [← integral_sub_left_eq_self (fun t => fderiv ℝ (ρ.normed volume) t (e j) * u (x - t))
    volume x]
  rw [← integral_sub_left_eq_self (fun t => ρ.normed volume t * G (x - t)) volume x]
  simp only [sub_sub_cancel]
  have e1 : ∀ y, fderiv ℝ (ρ.normed volume) (x - y) (e j) * u y
      = -(u y * fderiv ℝ (fun y => ρ.normed volume (x - y)) y (e j)) := by
    intro y; rw [h4]; ring
  simp_rw [e1, integral_neg, this]
  simp [mul_comm]

/-! ### Continuity and boundedness of the cofactor -/

lemma continuous_cof (a j : Fin n) : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => cof M a j := by
  simp_rw [cof_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

/-- `cof` is bounded on matrices with entries bounded by `C`. -/
lemma exists_bound_cof (C : ℝ) :
    ∃ B : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |M i j| ≤ C) → ∀ a j, |cof M a j| ≤ B := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi univ fun _ => Set.pi univ fun _ => Icc (-C) C
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hg : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => ∑ a, ∑ j, |cof M a j| :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
      (continuous_cof a j).abs
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, fun M hM a j => ?_⟩
  have hMS : M ∈ S := by
    intro i _ j _
    exact abs_le.mp (hM i j)
  have h1 := hB M hMS
  rw [Real.norm_eq_abs] at h1
  have hnn : 0 ≤ ∑ a, ∑ j, |cof M a j| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [abs_of_nonneg hnn] at h1
  refine le_trans ?_ h1
  calc |cof M a j| ≤ ∑ j, |cof M a j| :=
        Finset.single_le_sum (f := fun j => |cof M a j|) (fun j _ => abs_nonneg _) (mem_univ j)
    _ ≤ ∑ a, ∑ j, |cof M a j| :=
        Finset.single_le_sum (f := fun a => ∑ j, |cof M a j|)
          (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (mem_univ a)

/-! ### The weak Piola identity -/

/-- `G` is a weak Jacobian of `u` on the open set `Ω` (elementary form of `u ∈ W^{1,∞}_loc(Ω)`):
the components of `u` are locally integrable on `Ω`, the entries of `G` are measurable and locally
bounded on `Ω`, and `∫ u_i ∂_jψ = - ∫ G_{ij} ψ` for all `ψ ∈ C_c^∞(Ω)`. -/
structure IsWeakJacobian (Ω : Set 𝔼) (u : 𝔼 → 𝔼) (G : 𝔼 → Matrix (Fin n) (Fin n) ℝ) : Prop where
  locInt : ∀ i, LocallyIntegrableOn (fun x => u x i) Ω
  aemeas : ∀ i j, AEStronglyMeasurable (fun x => G x i j) (volume.restrict Ω)
  locBdd : ∀ K ⊆ Ω, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i j, |G x i j| ≤ C
  weak : ∀ (i j : Fin n) (ψ : 𝔼 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x, u x i * fderiv ℝ ψ x (e j) = -∫ x, G x i j * ψ x

/-- **Piola identity, weak form** (Lemma 3.3 of the notes for `u ∈ W^{1,∞}_loc`): if `G` is a weak
Jacobian of `u` on `Ω`, then `div cof G = 0` in the sense of distributions: for every row `a` and
every test function `φ ∈ C_c^∞(Ω)`, `∫ ∑_j (cof G)_{aj} ∂_jφ = 0`. -/
theorem weak_piola {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔼} {G : 𝔼 → Matrix (Fin n) (Fin n) ℝ}
    (h : IsWeakJacobian Ω u G) (a : Fin n) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, ∑ j, cof (G x) a j * fderiv ℝ φ x (e j) = 0 := by
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hc
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hΩ hs
  set K2 := cthickening δ K with hK2def
  have hK2 : IsCompact K2 := hK.cthickening
  have hK2m : MeasurableSet K2 := hK2.measurableSet
  obtain ⟨C0, hC0⟩ := h.locBdd K2 hKδ hK2
  set C := max C0 0 with hCdef
  set u' : Fin n → 𝔼 → ℝ := fun i => K2.indicator (fun x => u x i) with hu'
  set G' : Fin n → Fin n → 𝔼 → ℝ := fun i j => K2.indicator (fun x => G x i j) with hG'
  -- local integrability and bounds of the truncations
  have hu'LI : ∀ i, LocallyIntegrable (u' i) volume := fun i =>
    ((integrable_indicator_iff hK2m).2
      (((h.locInt i).mono_set hKδ).integrableOn_isCompact hK2)).locallyIntegrable
  have hG'bdd : ∀ i j y, |G' i j y| ≤ C := by
    intro i j y
    by_cases hy : y ∈ K2
    · simp only [hG', indicator_of_mem hy]
      exact (hC0 y hy i j).trans (le_max_left _ _)
    · simp only [hG', indicator_of_notMem hy, abs_zero]
      exact le_max_right _ _
  have hG'LI : ∀ i j, LocallyIntegrable (G' i j) volume := by
    intro i j
    refine Integrable.locallyIntegrable ?_
    refine (integrable_indicator_iff hK2m).2 ?_
    have : IsFiniteMeasure (volume.restrict K2) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK2.measure_lt_top⟩
    refine Integrable.of_bound (C := C) ?_ ?_
    · exact (h.aemeas i j).mono_measure (Measure.restrict_mono hKδ le_rfl)
    · refine (ae_restrict_iff' hK2m).2 (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs]
      exact (hC0 y hy i j).trans (le_max_left _ _)
  -- weak derivative identity for the truncations
  have hweak' : ∀ (i j : Fin n) (ψ : 𝔼 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ K2 → ∫ y, u' i y * fderiv ℝ ψ y (e j) = -∫ y, G' i j y * ψ y := by
    intro i j ψ h1 h2 h3
    have := h.weak i j ψ h1 h2 (h3.trans hKδ)
    have e1 : ∀ y, u' i y * fderiv ℝ ψ y (e j) = u y i * fderiv ℝ ψ y (e j) := by
      intro y
      by_cases hy : y ∈ K2
      · simp [hu', indicator_of_mem hy]
      · have : y ∉ tsupport ψ := fun hh => hy (h3 hh)
        simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
    have e2 : ∀ y, G' i j y * ψ y = G y i j * ψ y := by
      intro y
      by_cases hy : y ∈ K2
      · simp [hG', indicator_of_mem hy]
      · have : y ∉ tsupport ψ := fun hh => hy (h3 hh)
        simp [image_eq_zero_of_notMem_tsupport this]
    simp_rw [e1, e2]
    exact this
  -- the mollifiers
  let r : ℕ → ℝ := fun k => δ / (k + 2)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrδ : ∀ k, r k ≤ δ := fun k => by
    simp only [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  let ρ : ℕ → ContDiffBump (0 : 𝔼) := fun k =>
    ⟨r k / 2, r k, by linarith [hr0 k], by linarith [hr0 k]⟩
  have hρout : ∀ k, (ρ k).rOut = r k := fun k => rfl
  have hrlim : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    simp only [hρout, r]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn := Eventually.of_forall fun k => by
    simp only [ρ]; linarith
  -- the smooth approximations
  set U : ℕ → Fin n → 𝔼 → ℝ := fun k i => moll (ρ k) (u' i) with hU
  have hUsmooth : ∀ k i, ContDiff ℝ 2 (U k i) := fun k i =>
    ((contDiff_moll (ρ k) (hu'LI i)).of_le (by norm_cast))
  set Mk : ℕ → 𝔼 → Matrix (Fin n) (Fin n) ℝ := fun k x => Matrix.of fun i j => moll (ρ k) (G' i j) x
    with hMk
  have hMkcont : ∀ k, Continuous (Mk k) := fun k =>
    continuous_matrix fun i j => (contDiff_moll (ρ k) (hG'LI i j)).continuous
  have hMkbdd : ∀ k x i j, |Mk k x i j| ≤ C := fun k x i j => abs_moll_le (ρ k) (hG'bdd i j) x
  -- vanishing of the derivative off the support
  have hdφ0 : ∀ x, x ∉ K → ∀ j, fderiv ℝ φ x (e j) = 0 := fun x hx j => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  -- identification of the Jacobian of the approximations on `K`
  have hjac : ∀ k x, x ∈ K → jacC (U k) x = Mk k x := by
    intro k x hx
    ext i j
    simp only [jacC, hU, Matrix.of_apply, hMk]
    refine fderiv_moll_eq (ρ k) (hu'LI i) j (S := K2) (hweak' i j) x ?_
    intro y hy
    exact mem_cthickening_of_dist_le y x δ K hx ((mem_closedBall.1 hy).trans (hrδ k))
  set F : 𝔼 → ℝ := fun x => ∑ j, cof (G x) a j * fderiv ℝ φ x (e j) with hF
  set Fk : ℕ → 𝔼 → ℝ := fun k x => ∑ j, cof (Mk k x) a j * fderiv ℝ φ x (e j) with hFk
  have hint0 : ∀ k, ∫ x, Fk k x = 0 := by
    intro k
    have := integral_cof_jacC_mul_fderiv (hUsmooth k) hφ hc a
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [hFk, hjac k x hx]
    · simp [hFk, hdφ0 x hx]
  obtain ⟨B, hB⟩ := exists_bound_cof (n := n) C
  have hdc : ∀ j, HasCompactSupport fun x => fderiv ℝ φ x (e j) := fun j =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : 𝔼 →L[ℝ] ℝ => L (e j)) (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : ∀ j, Continuous fun x => fderiv ℝ φ x (e j) := fun j =>
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hbint : Integrable fun x => B * ∑ j, |fderiv ℝ φ x (e j)| := by
    have h : Integrable fun x => ∑ j, |fderiv ℝ φ x (e j)| :=
      integrable_finsetSum _ fun j _ =>
        ((hdφ j).abs).integrable_of_hasCompactSupport (hdc j).abs
    exact h.const_mul B
  have hlim : Tendsto (fun k => ∫ x, Fk k x) atTop (𝓝 (∫ x, F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * ∑ j, |fderiv ℝ φ x (e j)|)
      (fun k => ?_) hbint (fun k => Eventually.of_forall fun x => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact continuous_finsetSum _ fun j _ =>
        (((continuous_cof a j).comp (hMkcont k))).mul (hdφ j)
    · simp only [hFk, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB _ (hMkbdd k x) a j) (abs_nonneg _)
    · have hae : ∀ i j, ∀ᵐ x ∂volume,
          Tendsto (fun k => moll (ρ k) (G' i j) x) atTop (𝓝 (G' i j x)) := fun i j =>
        ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hrlim hratio
          (hG'LI i j)
      have hae' := (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hae i j)
      filter_upwards [hae'] with x hx
      have hM : Tendsto (fun k => Mk k x) atTop (𝓝 (Matrix.of fun i j => G' i j x)) := by
        refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
        exact hx i j
      have : Tendsto (fun k => Fk k x) atTop
          (𝓝 (∑ j, cof (Matrix.of fun i j => G' i j x) a j * fderiv ℝ φ x (e j))) := by
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (((continuous_cof a j).tendsto _).comp hM).mul_const _
      convert this using 2
      by_cases hxK : x ∈ K
      · have hx2 : x ∈ K2 := self_subset_cthickening K hxK
        simp only [hF]
        congr 1
        ext j
        congr 2
        ext i l
        simp [hG', indicator_of_mem hx2]
      · simp [hF, hdφ0 x hxK]
  exact tendsto_nhds_unique hlim (by simp [hint0])

end Piola
