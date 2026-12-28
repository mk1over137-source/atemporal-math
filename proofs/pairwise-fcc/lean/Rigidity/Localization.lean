-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Whitney
import Rigidity.WhitneyPartition
import Rigidity.KornPoincare
import Rigidity.CofDist

/-!
# Localization lemma (Lemma 3.2 of the notes, `lemmamollify`)

Let `Ω ⊆ ℝⁿ` be a bounded, connected `(L,R)`-Lipschitz set, `1 ≤ p`, `lam > 1`, `c_* < ∞`.
If a matrix field `F` and a function `f ≥ 0` satisfy, for every pair of cubes
`q = cube x r ⊆ Q = cube x (lam r) ⊆ Ω`,
`min_A ∫_q |F - A|^p ≤ c_* ∫_Q f^p`, then `min_A ∫_Ω |F - A|^p ≤ C ∫_Ω f^p` with
`C = C(n, p, lam, c_*, L, R)` (`Rigidity.Localization.localization`).

The proof never uses that `F = Du` is a gradient, so the statement is for an arbitrary
(a.e. strongly measurable) matrix field `F : E n → (E n →L[ℝ] E n)` and an arbitrary
`f : E n → ℝ≥0∞` (no measurability needed for `f`). Norms are Frobenius norms (`fnorm`).
Integrals are lintegrals, so no integrability assumptions appear.

Proof (as in the notes): Whitney cover (`Whitney.whitney_covering` with `2 lam`), smooth partition
of unity `θ j` (`WhitneyPartition.exists_whitney_partition`), `A j` from the hypothesis on
`cube (x j) (2 r j) ⊆ cube (x j) (2 lam r j)`, `G = ∑' j, θ j • A j` (transported to
`ℝ^{n×n} = EuclideanSpace ℝ (Fin n × Fin n)` via `vecL`, an isometry for `fnorm`).
Both `|G - F|` and `dist(·, Ωᶜ) |DG|` are bounded pointwise by a multiple of
`∑ j, 1_{cube (x j) (2 r j)} |F - A j|` (`DG = ∑ Dθ_j ⊗ (A_j - F)` since `∑ Dθ_j = 0`); the
`p`-th power of this sum is integrated with finite overlap (`lintegral_locSum_rpow_le`).
Then weighted Poincaré (`Sobolev.weighted_poincare_vector`) for `G` and the triangle inequality.

Deviation from the notes: the radii of the Whitney cubes are those of `whitney_covering`
(`q j = cube (x j) (r j)`, partition supported in `cube (x j) (2 r j)`, hypothesis applied to
`cube (x j) (2 r j) ⊆ cube (x j) (2 lam r j)`).

No code is copied from the vendored library `Sobolev/DeGiorgi/`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity.Localization

variable {n : ℕ}

/-! ### Transport of matrices to `ℝ^{n×n}` -/

/-- The entries `(A e_j)_i` of `A` as a vector of `ℝ^{n×n}`; `‖vecL A‖ = fnorm A`. -/
def vecL (A : E n →L[ℝ] E n) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun q => A (EuclideanSpace.single q.2 1) q.1

lemma vecL_sub (A B : E n →L[ℝ] E n) : vecL (A - B) = vecL A - vecL B := by
  ext q; simp [vecL]

lemma norm_vecL (A : E n →L[ℝ] E n) : ‖vecL A‖ = fnorm A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (fnorm_nonneg A), fnorm_sq_eq_sum_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp [vecL, Real.norm_eq_abs, sq_abs]

lemma vecL_matL (a : EuclideanSpace ℝ (Fin n × Fin n)) :
    vecL (CofDist.matL (Matrix.of fun i j => a (i, j))) = a := by
  ext q
  simp [vecL, CofDist.matL_apply]

/-! ### Measure-theoretic helpers -/

/-- `∑' ∫ ≤ ∫ ∑'` without measurability. -/
lemma tsum_lintegral_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : β → α → ℝ≥0∞) : ∑' j, ∫⁻ a, g j a ∂μ ≤ ∫⁻ a, ∑' j, g j a ∂μ := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ j ∈ s, ∫⁻ a, g j a ∂μ ≤ ∫⁻ a, ∑ j ∈ s, g j a ∂μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          refine (add_le_add le_rfl ih).trans ((le_lintegral_add _ _).trans (le_of_eq ?_))
          simp [Finset.sum_insert hj]
    _ ≤ _ := lintegral_mono fun a => sum_le_tsum s

/-! ### The local sum and its integral -/

section LocSum

variable {ι : Type*} (x : ι → E n) (s : ι → ℝ) (F : E n → (E n →L[ℝ] E n))
  (A : ι → E n →L[ℝ] E n)

/-- `∑ j, 1_{cube (x j) (s j)} |F - A j|`, the pointwise bound for `|G - F|` and
`dist · |DG|`. -/
def locSum (y : E n) : ℝ≥0∞ :=
  ∑' j, (cube (x j) (s j)).indicator (fun y => ENNReal.ofReal (fnorm (F y - A j))) y

variable {x s F A}

lemma locSum_rpow_le {p : ℝ} (hp : 1 ≤ p) {C₀ : ℕ}
    (hfin : ∀ y, {j | y ∈ cube (x j) (s j)}.Finite ∧ {j | y ∈ cube (x j) (s j)}.ncard ≤ C₀)
    (y : E n) :
    locSum x s F A y ^ p ≤ (C₀ : ℝ≥0∞) ^ (p - 1) *
      ∑' j, (cube (x j) (s j)).indicator (fun y => ENNReal.ofReal (fnorm (F y - A j)) ^ p) y := by
  classical
  set S := (hfin y).1.toFinset
  have hzero : ∀ j ∉ S,
      (cube (x j) (s j)).indicator (fun y => ENNReal.ofReal (fnorm (F y - A j))) y = 0 :=
    fun j hj => indicator_of_notMem (by simpa [S] using hj) _
  have hp0 : 0 < p := by linarith
  have hcard : S.card ≤ C₀ := by
    rw [← Set.ncard_eq_toFinset_card _ (hfin y).1]; exact (hfin y).2
  unfold locSum
  rw [tsum_eq_sum hzero]
  refine (ENNReal.rpow_sum_le_const_mul_sum_rpow S _ hp).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow (by exact_mod_cast hcard) (sub_nonneg.2 hp)) ?_
  · refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans (sum_le_tsum S)
    by_cases hy : y ∈ cube (x j) (s j)
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp0]

/-- Integration of the local sum: bound `B j` on each `cube (x j) (s j)`. -/
lemma lintegral_locSum_rpow_le {Ω : Set (E n)} [Countable ι]
    {p : ℝ} (hp : 1 ≤ p) {C₀ : ℕ} (B : ι → ℝ≥0∞)
    (hq : ∀ j, cube (x j) (s j) ⊆ Ω)
    (hfin : ∀ y, {j | y ∈ cube (x j) (s j)}.Finite ∧ {j | y ∈ cube (x j) (s j)}.ncard ≤ C₀)
    (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (hA : ∀ j, ∫⁻ y in cube (x j) (s j), ENNReal.ofReal (fnorm (F y - A j) ^ p) ≤ B j) :
    ∫⁻ y in Ω, locSum x s F A y ^ p ≤ (C₀ : ℝ≥0∞) ^ (p - 1) * ∑' j, B j := by
  have hp0 : 0 ≤ p := by linarith
  have hmeas : ∀ j, AEMeasurable
      (fun y => ENNReal.ofReal (fnorm (F y - A j)) ^ p) (volume.restrict Ω) := fun j =>
    ((continuous_fnorm.comp_aestronglyMeasurable (hF.sub aestronglyMeasurable_const)).aemeasurable
      |>.ennreal_ofReal).pow_const p
  calc ∫⁻ y in Ω, locSum x s F A y ^ p
      ≤ ∫⁻ y in Ω, (C₀ : ℝ≥0∞) ^ (p - 1) * ∑' j, (cube (x j) (s j)).indicator
          (fun y => ENNReal.ofReal (fnorm (F y - A j)) ^ p) y :=
        lintegral_mono fun y => locSum_rpow_le hp hfin y
    _ = (C₀ : ℝ≥0∞) ^ (p - 1) * ∑' j, ∫⁻ y in Ω, (cube (x j) (s j)).indicator
          (fun y => ENNReal.ofReal (fnorm (F y - A j)) ^ p) y := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (ENNReal.natCast_ne_top _)), lintegral_tsum]
        exact fun j => (hmeas j).indicator (measurableSet_cube _ _)
    _ ≤ (C₀ : ℝ≥0∞) ^ (p - 1) * ∑' j, B j := by
        gcongr with j
        rw [lintegral_indicator (measurableSet_cube _ _),
          Measure.restrict_restrict (measurableSet_cube _ _), inter_eq_left.2 (hq j)]
        refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_cube _ _)
          fun y _ => ?_)) (hA j)
        exact ENNReal.ofReal_rpow_of_nonneg (fnorm_nonneg _) hp0

end LocSum

/-- Finite overlap: `∑ j, ∫_{Q j} g ≤ C₀ ∫_Ω g` if each point lies in at most `C₀` of the
cubes `Q j = cube (x j) (S j) ⊆ Ω`, for any measure. -/
lemma tsum_setLIntegral_cube_le {ι : Type*} {x : ι → E n} {S : ι → ℝ}
    {Ω : Set (E n)} (hΩ : MeasurableSet Ω) (ν : Measure (E n)) {C₀ : ℕ} (g : E n → ℝ≥0∞)
    (hQ : ∀ j, cube (x j) (S j) ⊆ Ω)
    (hfinQ : ∀ y, {j | y ∈ cube (x j) (S j)}.Finite ∧ {j | y ∈ cube (x j) (S j)}.ncard ≤ C₀) :
    ∑' j, ∫⁻ y in cube (x j) (S j), g y ∂ν ≤ C₀ * ∫⁻ y in Ω, g y ∂ν := by
  simp_rw [← lintegral_indicator (measurableSet_cube _ _)]
  refine (tsum_lintegral_le _).trans ?_
  rw [← lintegral_indicator hΩ, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun y => ?_
  classical
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy]
    set T := (hfinQ y).1.toFinset
    have hcard : T.card ≤ C₀ := by
      rw [← Set.ncard_eq_toFinset_card _ (hfinQ y).1]; exact (hfinQ y).2
    rw [tsum_eq_sum (s := T) fun j hj => indicator_of_notMem (by simpa [T] using hj) _]
    calc ∑ j ∈ T, (cube (x j) (S j)).indicator g y
        ≤ ∑ j ∈ T, g y := Finset.sum_le_sum fun j _ => indicator_le_self _ _ _
      _ = T.card * g y := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C₀ * g y := by gcongr
  · rw [indicator_of_notMem hy, mul_zero]
    refine le_of_eq (tsum_eq_zero_iff.2 fun j => ?_)
    exact indicator_of_notMem (fun h => hy (hQ j h)) _

/-! ### Pointwise bounds for `G = ∑' j, θ j • A j` -/

section Pointwise

variable {ι : Type*} {θ : ι → E n → ℝ} {x : ι → E n} {r : ι → ℝ}
  {F : E n → (E n →L[ℝ] E n)} {A : ι → E n →L[ℝ] E n}

lemma fnorm_sub_comm (A B : E n →L[ℝ] E n) : fnorm (A - B) = fnorm (B - A) := by
  rw [← fnorm_neg, neg_sub]

/-- `|G(y) - F(y)| ≤ ∑ j, 1_{cube (x j) (2 r j)}(y) |F(y) - A j|`. -/
lemma enorm_G_sub_le (hθ0 : ∀ j y, 0 ≤ θ j y) (hθ1 : ∀ j y, θ j y ≤ 1)
    (hsupp : ∀ j, tsupport (θ j) ⊆ cube (x j) (2 * r j)) {y : E n}
    (hsum : ∑' j, θ j y = 1) (hfin : {j | y ∈ cube (x j) (2 * r j)}.Finite) :
    ‖(∑' j, θ j y • vecL (A j)) - vecL (F y)‖ₑ ≤ locSum x (fun j => 2 * r j) F A y := by
  classical
  set S := hfin.toFinset
  have hz : ∀ j ∉ S, θ j y = 0 := fun j hj => by
    by_contra h
    exact hj (hfin.mem_toFinset.2 (hsupp j (subset_tsupport _ h)))
  have e1 : ∑' j, θ j y • vecL (A j) = ∑ j ∈ S, θ j y • vecL (A j) :=
    tsum_eq_sum fun j hj => by simp [hz j hj]
  have e2 : ∑ j ∈ S, θ j y = 1 := by rw [← hsum, tsum_eq_sum fun j hj => hz j hj]
  have e3 : ∑ j ∈ S, θ j y • vecL (A j) - vecL (F y) =
      ∑ j ∈ S, θ j y • vecL (A j - F y) := by
    conv_lhs => rw [show vecL (F y) = (∑ j ∈ S, θ j y) • vecL (F y) by rw [e2, one_smul],
      Finset.sum_smul, ← Finset.sum_sub_distrib]
    simp [vecL_sub, smul_sub]
  rw [e1, e3]
  calc ‖∑ j ∈ S, θ j y • vecL (A j - F y)‖ₑ ≤ ∑ j ∈ S, ‖θ j y • vecL (A j - F y)‖ₑ :=
        eNorm_sum_le _ _
    _ ≤ ∑ j ∈ S, (cube (x j) (2 * r j)).indicator
          (fun y => ENNReal.ofReal (fnorm (F y - A j))) y := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [indicator_of_mem (by simpa [S] using hj), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, norm_vecL, Real.norm_eq_abs, abs_of_nonneg (hθ0 j y), fnorm_sub_comm]
        exact mul_le_of_le_one_left (fnorm_nonneg _) (hθ1 j y)
    _ ≤ _ := sum_le_tsum S

/-- `dist(y, Ωᶜ) |DG(y)| ≤ c K ∑ j, 1_{cube (x j) (2 r j)}(y) |F(y) - A j|`, using
`∑ j, Dθ j = 0`. -/
lemma infDist_mul_enorm_fderiv_G_le {Ω : Set (E n)} (hΩ : IsOpen Ω) {c K : ℝ} (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hr : ∀ j, 0 < r j) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hsupp : ∀ j, tsupport (θ j) ⊆ cube (x j) (2 * r j))
    (hsum : ∀ y ∈ Ω, ∑' j, θ j y = 1) (hder : ∀ j y, ‖fderiv ℝ (θ j) y‖ ≤ K / r j)
    {y : E n} (hy : y ∈ Ω) {U : Set (E n)} (hU : U ∈ 𝓝 y)
    (hfinU : {j | (tsupport (θ j) ∩ U).Nonempty}.Finite)
    (hfin : {j | y ∈ cube (x j) (2 * r j)}.Finite)
    (hdist : ∀ j, y ∈ cube (x j) (2 * r j) → infDist y Ωᶜ ≤ c * r j) :
    ENNReal.ofReal (infDist y Ωᶜ) * ‖fderiv ℝ (fun z => ∑' j, θ j z • vecL (A j)) y‖ₑ ≤
      ENNReal.ofReal (c * K) * locSum x (fun j => 2 * r j) F A y := by
  classical
  obtain ⟨-, hD⟩ := WhitneyPartition.hasFDerivAt_tsum_smul hθ hU hfinU (fun j => vecL (A j))
  have h0 := WhitneyPartition.tsum_fderiv_eq_zero hθ hU hfinU
    (by filter_upwards [hΩ.mem_nhds hy] with z hz using hsum z hz)
  rw [hD.fderiv]
  set S := hfin.toFinset
  have hz : ∀ j ∉ S, fderiv ℝ (θ j) y = 0 := fun j hj => by
    by_contra h
    exact hj (hfin.mem_toFinset.2 (hsupp j (support_fderiv_subset ℝ h)))
  have e1 : ∑' j, (fderiv ℝ (θ j) y).smulRight (vecL (A j)) =
      ∑ j ∈ S, (fderiv ℝ (θ j) y).smulRight (vecL (A j)) :=
    tsum_eq_sum fun j hj => by simp [hz j hj]
  have e0 : ∑ j ∈ S, fderiv ℝ (θ j) y = 0 := by rw [← h0, tsum_eq_sum fun j hj => hz j hj]
  have hbound : ‖∑ j ∈ S, (fderiv ℝ (θ j) y).smulRight (vecL (A j))‖ ≤
      ∑ j ∈ S, K / r j * fnorm (F y - A j) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg hK (hr j).le) (fnorm_nonneg _))
      fun v => ?_
    have hv0 : ∑ j ∈ S, fderiv ℝ (θ j) y v = 0 := by
      rw [← _root_.sum_apply, e0, _root_.zero_apply]
    have ev : (∑ j ∈ S, (fderiv ℝ (θ j) y).smulRight (vecL (A j))) v =
        ∑ j ∈ S, fderiv ℝ (θ j) y v • vecL (A j - F y) := by
      rw [_root_.sum_apply]
      simp_rw [ContinuousLinearMap.smulRight_apply, vecL_sub, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hv0, zero_smul, sub_zero]
    rw [ev, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_vecL, fnorm_sub_comm]
    calc ‖fderiv ℝ (θ j) y v‖ * fnorm (F y - A j)
        ≤ (K / r j * ‖v‖) * fnorm (F y - A j) := by
          refine mul_le_mul_of_nonneg_right ?_ (fnorm_nonneg _)
          exact ((fderiv ℝ (θ j) y).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hder j y) (norm_nonneg v))
      _ = _ := by ring
  have hreal : infDist y Ωᶜ * ‖∑ j ∈ S, (fderiv ℝ (θ j) y).smulRight (vecL (A j))‖ ≤
      c * K * ∑ j ∈ S, fnorm (F y - A j) := by
    refine (mul_le_mul_of_nonneg_left hbound infDist_nonneg).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : y ∈ cube (x j) (2 * r j) := by simpa [S] using hj
    have h1 : infDist y Ωᶜ * (K / r j) ≤ c * K := by
      calc infDist y Ωᶜ * (K / r j) ≤ (c * r j) * (K / r j) :=
            mul_le_mul_of_nonneg_right (hdist j hj') (div_nonneg hK (hr j).le)
        _ = c * K := by field_simp [(hr j).ne']
    calc infDist y Ωᶜ * (K / r j * fnorm (F y - A j))
        = infDist y Ωᶜ * (K / r j) * fnorm (F y - A j) := by ring
      _ ≤ c * K * fnorm (F y - A j) := mul_le_mul_of_nonneg_right h1 (fnorm_nonneg _)
  rw [e1, ← ofReal_norm, ← ENNReal.ofReal_mul infDist_nonneg]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hc hK),
    ENNReal.ofReal_sum_of_nonneg fun j _ => fnorm_nonneg _]
  gcongr
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (sum_le_tsum S)
  rw [indicator_of_mem (by simpa [S] using hj)]

end Pointwise

/-! ### The localization lemma -/

/-- **Localization lemma, general form.** The right-hand side of the hypothesis on
`cube x r ⊆ cube x (lam r) ⊆ Ω` is an arbitrary `Φ x r`, and `T` bounds the sums of `Φ` over
families of such cubes whose enlargements `cube x (lam r)` have overlap at most `C₀`
(`C₀` and `C` depend only on `n, p, lam, L, R`). Used for `localization`, and designed to admit
variants (e.g. with an additional measure term). -/
theorem localization_gen [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ)
    (hlam : 1 < lam) :
    ∃ (C₀ : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω →
      IsPreconnected Ω → ∀ (F : E n → (E n →L[ℝ] E n)) (Φ : E n → ℝ → ℝ≥0∞) (T : ℝ≥0∞),
        AEStronglyMeasurable F (volume.restrict Ω) →
        (∀ (x : E n) (r : ℝ), 0 < r → cube x (lam * r) ⊆ Ω →
          ∃ A : E n →L[ℝ] E n, ∫⁻ y in cube x r, ENNReal.ofReal (fnorm (F y - A) ^ p) ≤ Φ x r) →
        (∀ (ι : Type) [Countable ι] (x : ι → E n) (r : ι → ℝ), (∀ j, 0 < r j) →
          (∀ j, cube (x j) (lam * r j) ⊆ Ω) →
          (∀ y, {j | y ∈ cube (x j) (lam * r j)}.Finite ∧
            {j | y ∈ cube (x j) (lam * r j)}.ncard ≤ C₀) →
          ∑' j, Φ (x j) (r j) ≤ T) →
        ∃ A : E n →L[ℝ] E n, ∫⁻ y in Ω, ENNReal.ofReal (fnorm (F y - A) ^ p) ≤ C * T := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨c, C₀, hc1, hW⟩ := Whitney.whitney_covering (n := n) (2 * lam) (by linarith)
  obtain ⟨K, hK, hP⟩ := WhitneyPartition.exists_whitney_partition (n := n) c C₀ hc1
  set Cpw : ℝ≥0∞ := (Fintype.card (Fin n × Fin n) : ℝ≥0∞) ^ p *
    Sobolev.weightedPoincareConst n p (max (L : ℝ) 1) R with hCpw
  set S₀ : ℝ≥0∞ := (C₀ : ℝ≥0∞) ^ (p - 1) with hS₀
  have hCpw_ne : Cpw ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0
    (ENNReal.natCast_ne_top _)) (Sobolev.weightedPoincareConst_ne_top hp)
  have hS₀_ne : S₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have h2_ne : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  refine ⟨C₀, 2 ^ (p - 1) * (1 + Cpw * ENNReal.ofReal (c * K) ^ p) * S₀,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h2_ne (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top hCpw_ne (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)⟩))
      hS₀_ne, ?_⟩
  intro Ω hΩ hconn F Φ T hF hhyp hsumΦ
  have hΩo := hΩ.isOpen
  obtain ⟨ι, hι, x, r, hr, hcov, hcovQ, hfin, hdist, -⟩ :=
    hW Ω hΩo (KornProof.compl_nonempty hΩ)
  have e2 : ∀ j, 2 * lam * r j = lam * (2 * r j) := fun j => by ring
  have hQ : ∀ j, cube (x j) (lam * (2 * r j)) ⊆ Ω := fun j y hy => by
    rw [hcovQ]
    exact mem_iUnion.2 ⟨j, subset_closure (by rwa [e2])⟩
  have hsmall : ∀ j, cube (x j) (2 * r j) ⊆ cube (x j) (lam * (2 * r j)) :=
    fun j => cube_mono _ (by nlinarith [hr j])
  have hq : ∀ j, cube (x j) (2 * r j) ⊆ Ω := fun j => (hsmall j).trans (hQ j)
  have hfinQ : ∀ y, {j | y ∈ cube (x j) (lam * (2 * r j))}.Finite ∧
      {j | y ∈ cube (x j) (lam * (2 * r j))}.ncard ≤ C₀ := by
    intro y; simp_rw [← e2]; exact hfin y
  have hfinq : ∀ y, {j | y ∈ cube (x j) (2 * r j)}.Finite ∧
      {j | y ∈ cube (x j) (2 * r j)}.ncard ≤ C₀ := fun y =>
    ⟨(hfinQ y).1.subset fun j hj => hsmall j hj,
      (Set.ncard_le_ncard (fun j hj => hsmall j hj) (hfinQ y).1).trans (hfinQ y).2⟩
  have hdist2 : ∀ j y, y ∈ cube (x j) (2 * r j) →
      r j / c ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ ≤ c * r j := fun j y hy =>
    hdist j y (by rw [e2]; exact hsmall j hy)
  obtain ⟨θ, hθ, hθ0, hθ1, -, hsupp, hsum, hder, hlocfin⟩ :=
    hP Ω x r hr hcov hq hfinq hdist2
  choose A hA using fun j => hhyp (x j) (2 * r j) (by linarith [hr j]) (hQ j)
  set G : E n → EuclideanSpace ℝ (Fin n × Fin n) := fun z => ∑' j, θ j z • vecL (A j)
    with hG
  have hGc : ContDiffOn ℝ 1 G Ω := fun y hy => by
    obtain ⟨U, hU, hUf⟩ := hlocfin y hy
    exact ((WhitneyPartition.hasFDerivAt_tsum_smul hθ hU hUf _).1.of_le
      (by simp)).contDiffWithinAt
  obtain ⟨a, ha⟩ := Sobolev.weighted_poincare_vector hΩ hconn hp hGc
  set I := T with hI
  have hloc := lintegral_locSum_rpow_le (x := x) (s := fun j => 2 * r j) (F := F) (A := A)
    hp _ hq hfinq hF hA
  have hloc' : ∫⁻ y in Ω, locSum x (fun j => 2 * r j) F A y ^ p ≤ S₀ * I :=
    hloc.trans (mul_le_mul' le_rfl
      (hsumΦ ι x (fun j => 2 * r j) (fun j => by linarith [hr j]) hQ hfinQ))
  have h1 : ∫⁻ y in Ω, ‖vecL (F y) - G y‖ₑ ^ p ≤ S₀ * I := by
    refine (setLIntegral_mono' hΩo.measurableSet fun y hy => ?_).trans hloc'
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [eNorm_sub_rev]
    exact enorm_G_sub_le hθ0 hθ1 hsupp (hsum y hy) (hfinq y).1
  have h2 : ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ G y‖ₑ ^ p ≤
      ENNReal.ofReal (c * K) ^ p * (S₀ * I) := by
    refine le_trans (setLIntegral_mono' hΩo.measurableSet
      (g := fun y => ENNReal.ofReal (c * K) ^ p * locSum x (fun j => 2 * r j) F A y ^ p)
      fun y hy => ?_) ?_
    swap
    · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
      exact mul_le_mul' le_rfl hloc'
    obtain ⟨U, hU, hUf⟩ := hlocfin y hy
    have hb := infDist_mul_enorm_fderiv_G_le (A := A) (F := F) hΩo (by linarith) hK hr hθ hsupp
      hsum hder hy hU hUf (hfinq y).1 fun j hj => (hdist2 j y hj).2
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow (le_trans ?_ hb) hp0
    gcongr
    exact KornProof.infDist_frontier_le_compl hΩo (KornProof.compl_nonempty hΩ) hy
  refine ⟨CofDist.matL (Matrix.of fun i j => a (i, j)), ?_⟩
  have hpt : ∀ y, ENNReal.ofReal (fnorm (F y - CofDist.matL (Matrix.of fun i j => a (i, j))) ^ p)
      ≤ 2 ^ (p - 1) * (‖vecL (F y) - G y‖ₑ ^ p + ‖G y - a‖ₑ ^ p) := by
    intro y
    rw [← ENNReal.ofReal_rpow_of_nonneg (fnorm_nonneg _) hp0, ← norm_vecL, vecL_sub, vecL_matL,
      ofReal_norm]
    refine (ENNReal.rpow_le_rpow ?_ hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    calc ‖vecL (F y) - a‖ₑ = ‖(vecL (F y) - G y) + (G y - a)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := eNorm_add_le _ _
  have hYmeas : AEMeasurable (fun y => ‖G y - a‖ₑ ^ p) (volume.restrict Ω) :=
    (((hGc.continuousOn.aemeasurable hΩo.measurableSet).sub_const a).eNorm).pow_const p
  calc ∫⁻ y in Ω, ENNReal.ofReal (fnorm (F y - CofDist.matL (Matrix.of fun i j => a (i, j))) ^ p)
      ≤ ∫⁻ y in Ω, 2 ^ (p - 1) * (‖vecL (F y) - G y‖ₑ ^ p + ‖G y - a‖ₑ ^ p) :=
        lintegral_mono hpt
    _ = 2 ^ (p - 1) * ((∫⁻ y in Ω, ‖vecL (F y) - G y‖ₑ ^ p) + ∫⁻ y in Ω, ‖G y - a‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ h2_ne, lintegral_add_right' _ hYmeas]
    _ ≤ 2 ^ (p - 1) * (S₀ * I + Cpw * (ENNReal.ofReal (c * K) ^ p * (S₀ * I))) := by
        exact mul_le_mul' le_rfl (add_le_add h1 (ha.trans (mul_le_mul' le_rfl h2)))
    _ = _ := by ring

/-- **Localization lemma** (Lemma 3.2 of the notes, `lemmamollify`), for an arbitrary
measurable matrix field `F` (not necessarily a gradient) and an arbitrary `f ≥ 0`.  If on every
pair of cubes `cube x r ⊆ cube x (lam r) ⊆ Ω` the field `F` is `L^p`-close to a constant matrix
in terms of `∫_{cube x (lam r)} f^p`, then the same holds on `Ω`. The constant depends only on
`n, p, lam, c_*, L, R`. -/
theorem localization [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ)
    (hlam : 1 < lam) (cstar : ℝ≥0∞) (hc : cstar ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (F : E n → (E n →L[ℝ] E n)) (f : E n → ℝ≥0∞),
        AEStronglyMeasurable F (volume.restrict Ω) →
        (∀ (x : E n) (r : ℝ), 0 < r → cube x (lam * r) ⊆ Ω →
          ∃ A : E n →L[ℝ] E n, ∫⁻ y in cube x r, ENNReal.ofReal (fnorm (F y - A) ^ p) ≤
            cstar * ∫⁻ y in cube x (lam * r), f y ^ p) →
        ∃ A : E n →L[ℝ] E n, ∫⁻ y in Ω, ENNReal.ofReal (fnorm (F y - A) ^ p) ≤
          C * ∫⁻ y in Ω, f y ^ p := by
  obtain ⟨C₀, C, hC, hG⟩ := localization_gen (n := n) L R hp lam hlam
  refine ⟨C * (cstar * C₀), ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hc
    (ENNReal.natCast_ne_top _)), fun Ω hΩ hconn F f hF hhyp => ?_⟩
  obtain ⟨A, hA⟩ := hG Ω hΩ hconn F (fun x r => cstar * ∫⁻ y in cube x (lam * r), f y ^ p)
    (cstar * C₀ * ∫⁻ y in Ω, f y ^ p) hF hhyp fun ι _ x r _ hQ hfinQ => by
      rw [ENNReal.tsum_mul_left, mul_assoc]
      exact mul_le_mul' le_rfl
        (tsum_setLIntegral_cube_le hΩ.isOpen.measurableSet volume _ hQ hfinQ)
  exact ⟨A, hA.trans (le_of_eq (by ring))⟩

end Rigidity.Localization
