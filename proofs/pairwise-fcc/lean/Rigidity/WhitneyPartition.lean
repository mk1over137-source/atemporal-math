/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube

/-!
# A smooth partition of unity subordinate to a Whitney covering

Given a Whitney-type family of cubes `q j = cube (x j) (r j)` covering an open set `Ω`
(the properties provided by `Rigidity.Whitney.whitney_covering` with `lam ≥ 2`, stated here as
hypotheses), we construct smooth functions `θ j ≥ 0` with
`tsupport (θ j) ⊆ ccube (x j) (3/2 * r j) ⊆ cube (x j) (2 * r j)`, `∑' j, θ j = 1` on `Ω` and
`‖Dθ j‖ ≤ K / r j`, with `K` depending only on `n`, `c` and `C` (step A.1 for Lemma 3.2 of the
notes, `lemmamollify`).

Construction: `Φ z = ∏ i, h (z i)` with a fixed smooth bump `h` on `ℝ` (`h = 1` on `[-1,1]`,
`tsupport h = [-3/2, 3/2]`), `φ j y = Φ ((r j)⁻¹ • (y - x j))`, `S = ∑' k, φ k` (locally a finite
sum on `Ω`, `S ≥ 1` on `Ω`), and `θ j = φ j * S⁻¹`.

Also provided: local finiteness of the supports on `Ω`, and differentiation of
`y ↦ ∑' j, θ j y • a j` term by term on `Ω` (`hasFDerivAt_tsum_smul`), in particular
`∑' j, fderiv ℝ (θ j) y = 0` on `Ω` (`tsum_fderiv_eq_zero`). Sums are `tsum`s; on `Ω` they are
locally finite sums.

No code is copied from the vendored library `Sobolev/DeGiorgi/`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Rigidity.WhitneyPartition

variable {n : ℕ}

/-! ### Termwise differentiation of locally finite sums -/

section LocFin

variable {V F ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
lemma tsum_eventuallyEq_sum (f : ι → V → F) (s : Finset ι) {y : V} {U : Set V}
    (hU : U ∈ 𝓝 y) (hzero : ∀ k ∉ s, ∀ z ∈ U, f k z = 0) :
    (fun z => ∑' k, f k z) =ᶠ[𝓝 y] fun z => ∑ k ∈ s, f k z := by
  filter_upwards [hU] with z hz
  exact tsum_eq_sum fun k hk => hzero k hk z hz

lemma fderiv_eq_zero_of_forall (f : V → F) {y : V} {U : Set V} (hU : U ∈ 𝓝 y)
    (hzero : ∀ z ∈ U, f z = 0) : fderiv ℝ f y = 0 := by
  have : f =ᶠ[𝓝 y] fun _ => (0 : F) := by
    filter_upwards [hU] with z hz using hzero z hz
  rw [this.fderiv_eq]; simp

/-- Termwise differentiation of a sum that is finite near `y`. -/
lemma hasFDerivAt_tsum_of_eventually (f : ι → V → F) (s : Finset ι) {y : V} {U : Set V}
    (hU : U ∈ 𝓝 y) (hzero : ∀ k ∉ s, ∀ z ∈ U, f k z = 0)
    (hd : ∀ k ∈ s, DifferentiableAt ℝ (f k) y) :
    HasFDerivAt (fun z => ∑' k, f k z) (∑' k, fderiv ℝ (f k) y) y := by
  have h1 : ∑' k, fderiv ℝ (f k) y = ∑ k ∈ s, fderiv ℝ (f k) y :=
    tsum_eq_sum fun k hk => fderiv_eq_zero_of_forall _ hU (hzero k hk)
  rw [h1]
  exact (HasFDerivAt.fun_sum fun k hk => (hd k hk).hasFDerivAt).congr_of_eventuallyEq
    (tsum_eventuallyEq_sum f s hU hzero)

lemma contDiffAt_tsum_of_eventually (f : ι → V → F) (s : Finset ι) {y : V} {U : Set V}
    (hU : U ∈ 𝓝 y) (hzero : ∀ k ∉ s, ∀ z ∈ U, f k z = 0) {m : WithTop ℕ∞}
    (hd : ∀ k ∈ s, ContDiffAt ℝ m (f k) y) :
    ContDiffAt ℝ m (fun z => ∑' k, f k z) y :=
  (ContDiffAt.sum fun k hk => hd k hk).congr_of_eventuallyEq
    (tsum_eventuallyEq_sum f s hU hzero)

omit [NormedSpace ℝ V] in
/-- If only finitely many `tsupport (θ j)` meet `U`, then all `θ j` outside a finset vanish on
`U`. -/
lemma exists_finset_of_finite {θ : ι → V → ℝ} {U : Set V}
    (hfin : {j | (tsupport (θ j) ∩ U).Nonempty}.Finite) :
    ∃ s : Finset ι, ∀ k ∉ s, ∀ z ∈ U, θ k z = 0 := by
  refine ⟨hfin.toFinset, fun k hk z hz => ?_⟩
  by_contra h
  exact hk (hfin.mem_toFinset.2 ⟨z, subset_closure h, hz⟩)

/-- **(b)** For a family `θ j` of smooth functions whose supports are locally finite at `y`, the
function `z ↦ ∑' j, θ j z • a j` is smooth at `y` and can be differentiated term by term. -/
theorem hasFDerivAt_tsum_smul {θ : ι → V → ℝ} (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) {y : V}
    {U : Set V} (hU : U ∈ 𝓝 y) (hfin : {j | (tsupport (θ j) ∩ U).Nonempty}.Finite)
    (a : ι → F) :
    ContDiffAt ℝ ∞ (fun z => ∑' j, θ j z • a j) y ∧
      HasFDerivAt (fun z => ∑' j, θ j z • a j)
        (∑' j, (fderiv ℝ (θ j) y).smulRight (a j)) y := by
  obtain ⟨s, hs⟩ := exists_finset_of_finite hfin
  have hzero : ∀ k ∉ s, ∀ z ∈ U, θ k z • a k = 0 := fun k hk z hz => by
    simp [hs k hk z hz]
  have hdiff : ∀ k, DifferentiableAt ℝ (θ k) y := fun k =>
    ((hθ k).differentiable (by simp)) y
  refine ⟨contDiffAt_tsum_of_eventually _ s hU hzero fun k _ =>
      ((hθ k).smul contDiff_const).contDiffAt, ?_⟩
  have := hasFDerivAt_tsum_of_eventually (fun k z => θ k z • a k) s hU hzero
    fun k _ => (hdiff k).smul_const (a k)
  have e : ∑' j, (fderiv ℝ (θ j) y).smulRight (a j) =
      ∑' k, fderiv ℝ (fun z => θ k z • a k) y := tsum_congr fun k => by
    exact ((hdiff k).hasFDerivAt.smul_const (a k)).fderiv.symm
  rw [e]; exact this

/-- **(c)** If moreover `∑' j, θ j = 1` near `y`, then `∑' j, fderiv ℝ (θ j) y = 0`. -/
theorem tsum_fderiv_eq_zero {θ : ι → V → ℝ} (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) {y : V}
    {U : Set V} (hU : U ∈ 𝓝 y) (hfin : {j | (tsupport (θ j) ∩ U).Nonempty}.Finite)
    (hone : ∀ᶠ z in 𝓝 y, ∑' j, θ j z = 1) :
    ∑' j, fderiv ℝ (θ j) y = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_of_finite hfin
  have h := hasFDerivAt_tsum_of_eventually θ s hU hs fun k _ =>
    ((hθ k).differentiable (by simp)) y
  have h0 : HasFDerivAt (fun z => ∑' j, θ j z) (0 : V →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hone
  exact h.unique h0

end LocFin

/-! ### The basic bump -/

/-- The one-dimensional bump: `1` on `[-1,1]`, `tsupport = [-3/2, 3/2]`. -/
def bump1 : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

lemma bump1_eq_one {t : ℝ} (ht : |t| ≤ 1) : bump1 t = 1 :=
  bump1.one_of_mem_closedBall (by simpa [Real.dist_eq, bump1] using ht)

lemma bump1_ne_zero {t : ℝ} (ht : bump1 t ≠ 0) : |t| ≤ 3 / 2 := by
  have : t ∈ tsupport bump1 := subset_closure ht
  rw [bump1.tsupport_eq] at this
  simpa [Real.dist_eq, bump1] using this

/-- The product bump on `E n`. -/
def Φ (z : E n) : ℝ := ∏ i, bump1 (z i)

lemma contDiff_Φ : ContDiff ℝ ∞ (Φ (n := n)) := by
  unfold Φ
  refine contDiff_prod fun i _ => bump1.contDiff.comp ?_
  exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff

lemma Φ_nonneg (z : E n) : 0 ≤ Φ z := Finset.prod_nonneg fun _ _ => bump1.nonneg

lemma Φ_le_one (z : E n) : Φ z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => bump1.nonneg) fun _ _ => bump1.le_one

lemma Φ_eq_one {z : E n} (hz : ∀ i, |z i| ≤ 1) : Φ z = 1 :=
  Finset.prod_eq_one fun i _ => bump1_eq_one (hz i)

lemma support_Φ_subset : Function.support (Φ (n := n)) ⊆ ccube 0 (3 / 2) := by
  intro z hz i
  have := Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ _)
  simpa using bump1_ne_zero this

lemma tsupport_Φ_subset : tsupport (Φ (n := n)) ⊆ ccube 0 (3 / 2) :=
  closure_minimal support_Φ_subset (isClosed_ccube _ _)

lemma hasCompactSupport_Φ : HasCompactSupport (Φ (n := n)) :=
  (isCompact_ccube 0 (3 / 2)).of_isClosed_subset (isClosed_tsupport _) tsupport_Φ_subset

lemma exists_bound_fderiv_Φ : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ z, ‖fderiv ℝ (Φ (n := n)) z‖ ≤ K₀ := by
  obtain ⟨K, hK⟩ := (contDiff_Φ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hasCompactSupport_Φ.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun z => (hK z).trans (le_max_left _ _)⟩

/-! ### Rescaled bumps -/

/-- The rescaled bump attached to the cube `cube x r`. -/
def φ (x : E n) (r : ℝ) (y : E n) : ℝ := Φ (r⁻¹ • (y - x))

lemma contDiff_φ (x : E n) (r : ℝ) : ContDiff ℝ ∞ (φ x r) :=
  contDiff_Φ.comp (by fun_prop)

lemma φ_nonneg (x : E n) (r : ℝ) (y : E n) : 0 ≤ φ x r y := Φ_nonneg _

lemma φ_le_one (x : E n) (r : ℝ) (y : E n) : φ x r y ≤ 1 := Φ_le_one _

lemma φ_eq_one {x : E n} {r : ℝ} (hr : 0 < r) {y : E n} (hy : y ∈ ccube x r) :
    φ x r y = 1 := by
  refine Φ_eq_one fun i => ?_
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr]; simpa using hy i

lemma tsupport_φ_subset {x : E n} {r : ℝ} (hr : 0 < r) :
    tsupport (φ x r) ⊆ ccube x (3 / 2 * r) := by
  have h := tsupport_comp_subset_preimage (Φ (n := n))
    (f := fun y : E n => r⁻¹ • (y - x)) (by fun_prop)
  refine (h.trans (preimage_mono tsupport_Φ_subset)).trans ?_
  intro y hy i
  have := hy i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
    PiLp.zero_apply, sub_zero] at this
  rw [inv_mul_le_iff₀ hr] at this; linarith

lemma ccube_subset_cube_two {x : E n} {r : ℝ} (hr : 0 < r) :
    ccube x (3 / 2 * r) ⊆ cube x (2 * r) :=
  fun _ hy i => (hy i).trans_lt (by linarith)

lemma norm_fderiv_φ_le {K₀ : ℝ} (hK₀ : ∀ z, ‖fderiv ℝ (Φ (n := n)) z‖ ≤ K₀)
    (x : E n) {r : ℝ} (hr : 0 < r) (y : E n) : ‖fderiv ℝ (φ x r) y‖ ≤ K₀ / r := by
  have hg : HasFDerivAt (fun y : E n => r⁻¹ • (y - x))
      (r⁻¹ • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹
  have hΦ := ((contDiff_Φ (n := n)).differentiable (by simp) (r⁻¹ • (y - x))).hasFDerivAt
  have h := hΦ.comp y hg
  rw [show φ x r = Φ ∘ fun y : E n => r⁻¹ • (y - x) from rfl, h.fderiv]
  calc ‖(fderiv ℝ Φ (r⁻¹ • (y - x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ (E n))‖
      ≤ ‖fderiv ℝ Φ (r⁻¹ • (y - x))‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ (E n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K₀ * r⁻¹ := by
        gcongr
        · exact (norm_nonneg _).trans (hK₀ 0)
        · exact hK₀ _
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
          calc r⁻¹ * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ r⁻¹ * 1 := by
                gcongr; exact ContinuousLinearMap.norm_id_le
            _ = r⁻¹ := mul_one _
    _ = K₀ / r := (div_eq_mul_inv _ _).symm

/-! ### Geometry of the Whitney family -/

/-- Near a point `y ∈ Ω`, only cubes `ccube (x k) (3/2 r k)` with `y ∈ cube (x k) (2 r k)` are
met. -/
lemma exists_ball_of_whitney {ι : Type*} {Ω : Set (E n)} {c : ℝ} (hc : 1 ≤ c)
    {x : ι → E n} {r : ι → ℝ} (hr : ∀ j, 0 < r j)
    (hcov : Ω = ⋃ j, closure (cube (x j) (r j)))
    (hdist : ∀ j y, y ∈ cube (x j) (2 * r j) →
      r j / c ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ ≤ c * r j)
    {y : E n} (hy : y ∈ Ω) :
    ∃ δ > 0, ∀ k, ∀ z ∈ ball y δ, z ∈ ccube (x k) (3 / 2 * r k) →
      y ∈ cube (x k) (2 * r k) := by
  have hc0 : 0 < c := by linarith
  rw [hcov, mem_iUnion] at hy
  obtain ⟨j₀, hj₀⟩ := hy
  have hy₀ : y ∈ cube (x j₀) (2 * r j₀) := fun i =>
    (closure_cube_subset _ _ hj₀ i).trans_lt (by linarith [hr j₀])
  set d := infDist y Ωᶜ
  have hd : 0 < d := lt_of_lt_of_le (div_pos (hr j₀) hc0) (hdist j₀ y hy₀).1
  refine ⟨d / (4 * c), by positivity, fun k z hz hzk => ?_⟩
  rw [mem_ball] at hz
  have hzk2 := ccube_subset_cube_two (hr k) hzk
  have h1 := (hdist k z hzk2).2
  have h2 := infDist_le_infDist_add_dist (x := y) (y := z) (s := Ωᶜ)
  rw [dist_comm] at h2
  have hδ : d / (4 * c) ≤ d / 4 := div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  -- `r k ≥ (d - δ) / c ≥ 3 δ`
  have hrk : 3 * (d / (4 * c)) ≤ r k := by
    have e : 3 * (d / (4 * c)) = (3 * d / 4) / c := by field_simp
    rw [e, div_le_iff₀ hc0]; nlinarith
  intro i
  have h3 := abs_apply_sub_le y z i
  rw [← dist_eq_norm, dist_comm] at h3
  calc |y i - x k i| = |(y i - z i) + (z i - x k i)| := by ring_nf
    _ ≤ |y i - z i| + |z i - x k i| := abs_add_le _ _
    _ < 2 * r k := by have := hzk i; linarith [hr k]

/-! ### The main construction -/

/-- **Smooth partition of unity subordinate to a Whitney covering.**  The constant `K` depends
only on `n`, `c` and `C`.  The supports satisfy the slightly stronger
`tsupport (θ j) ⊆ ccube (x j) (3/2 * r j)` (`⊆ cube (x j) (2 * r j)`), and are locally finite in
`Ω`. -/
theorem exists_whitney_partition (c : ℝ) (C : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} (Ω : Set (E n)),
      ∀ (x : ι → E n) (r : ι → ℝ), (∀ j, 0 < r j) →
      Ω = ⋃ j, closure (cube (x j) (r j)) →
      (∀ j, cube (x j) (2 * r j) ⊆ Ω) →
      (∀ y, {j | y ∈ cube (x j) (2 * r j)}.Finite ∧
        {j | y ∈ cube (x j) (2 * r j)}.ncard ≤ C) →
      (∀ j y, y ∈ cube (x j) (2 * r j) →
        r j / c ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ ≤ c * r j) →
      ∃ θ : ι → E n → ℝ, (∀ j, ContDiff ℝ ∞ (θ j)) ∧ (∀ j y, 0 ≤ θ j y) ∧
        (∀ j y, θ j y ≤ 1) ∧
        (∀ j, tsupport (θ j) ⊆ ccube (x j) (3 / 2 * r j)) ∧
        (∀ j, tsupport (θ j) ⊆ cube (x j) (2 * r j)) ∧
        (∀ y ∈ Ω, ∑' j, θ j y = 1) ∧
        (∀ j y, ‖fderiv ℝ (θ j) y‖ ≤ K / r j) ∧
        (∀ y ∈ Ω, ∃ U ∈ 𝓝 y, {j | (tsupport (θ j) ∩ U).Nonempty}.Finite) := by
  obtain ⟨K₀, hK₀, hK₀b⟩ := exists_bound_fderiv_Φ (n := n)
  have hc0 : 0 < c := by linarith
  refine ⟨K₀ * (1 + C * c ^ 2), by positivity, ?_⟩
  intro ι Ω x r hr hcov hsub hfin hdist
  set S : E n → ℝ := fun z => ∑' k, φ (x k) (r k) z with hS_def
  set θ : ι → E n → ℝ := fun j z => φ (x j) (r j) z * (S z)⁻¹ with hθ_def
  -- local structure of `S` near points of `Ω`
  have hloc : ∀ y ∈ Ω, ∃ δ > 0, ∀ k ∉ (hfin y).1.toFinset, ∀ z ∈ ball y δ,
      φ (x k) (r k) z = 0 := by
    intro y hy
    obtain ⟨δ, hδ, h⟩ := exists_ball_of_whitney hc hr hcov hdist hy
    refine ⟨δ, hδ, fun k hk z hz => ?_⟩
    by_contra hne
    exact hk ((hfin y).1.mem_toFinset.2
      (h k z hz (tsupport_φ_subset (hr k) (subset_closure hne))))
  have hS_one : ∀ y ∈ Ω, 1 ≤ S y := by
    intro y hy
    obtain ⟨δ, hδ, h⟩ := hloc y hy
    have hy' := hy
    rw [hcov, mem_iUnion] at hy'
    obtain ⟨j₀, hj₀⟩ := hy'
    have hj₀c : y ∈ ccube (x j₀) (r j₀) := closure_cube_subset _ _ hj₀
    have hmem : j₀ ∈ (hfin y).1.toFinset :=
      (hfin y).1.mem_toFinset.2 fun i => (hj₀c i).trans_lt (by linarith [hr j₀])
    rw [hS_def]
    simp only
    rw [tsum_eq_sum fun k hk => h k hk y (mem_ball_self hδ)]
    calc (1 : ℝ) = φ (x j₀) (r j₀) y := (φ_eq_one (hr j₀) hj₀c).symm
      _ ≤ _ := Finset.single_le_sum (fun k _ => φ_nonneg _ _ _) hmem
  have hS_nonneg : ∀ y, 0 ≤ S y := fun y => tsum_nonneg fun k => φ_nonneg _ _ _
  have hS_contDiff : ∀ y ∈ Ω, ContDiffAt ℝ ∞ S y := by
    intro y hy
    obtain ⟨δ, hδ, h⟩ := hloc y hy
    exact contDiffAt_tsum_of_eventually (fun k => φ (x k) (r k)) _ (ball_mem_nhds y hδ) h
      fun k _ => (contDiff_φ _ _).contDiffAt
  have htsupp : ∀ j, tsupport (θ j) ⊆ ccube (x j) (3 / 2 * r j) := fun j =>
    tsupport_mul_subset_left.trans (tsupport_φ_subset (hr j))
  have htsupp2 : ∀ j, tsupport (θ j) ⊆ cube (x j) (2 * r j) := fun j =>
    (htsupp j).trans (ccube_subset_cube_two (hr j))
  have hθΩ : ∀ j, tsupport (θ j) ⊆ Ω := fun j => (htsupp2 j).trans (hsub j)
  have hθ_contDiff : ∀ j, ContDiff ℝ ∞ (θ j) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · exact (contDiff_φ _ _).contDiffAt.mul
        ((hS_contDiff y hy).inv (by linarith [hS_one y hy]))
    · have : y ∉ tsupport (θ j) := fun h => hy (hθΩ j h)
      rw [notMem_tsupport_iff_eventuallyEq] at this
      exact contDiffAt_const.congr_of_eventuallyEq this
  refine ⟨θ, hθ_contDiff, fun j y => mul_nonneg (φ_nonneg _ _ _) (inv_nonneg.2 (hS_nonneg y)),
    fun j y => ?_, htsupp, htsupp2, fun y hy => ?_, fun j y => ?_, fun y hy => ?_⟩
  · -- `θ j ≤ 1`
    by_cases hy : y ∈ Ω
    · have h1 := hS_one y hy
      calc θ j y = φ (x j) (r j) y * (S y)⁻¹ := rfl
        _ ≤ 1 * 1 := mul_le_mul (φ_le_one _ _ _) (inv_le_one_of_one_le₀ h1)
            (inv_nonneg.2 (hS_nonneg y)) zero_le_one
        _ = 1 := one_mul 1
    · have : θ j y = 0 := by
        by_contra h
        exact hy (hθΩ j (subset_closure h))
      rw [this]; exact zero_le_one
  · -- partition of unity
    have h1 := hS_one y hy
    simp only [hθ_def]
    rw [tsum_mul_right]
    exact mul_inv_cancel₀ (by linarith)
  · -- derivative bound
    by_cases hy : y ∈ tsupport (θ j)
    swap
    · have : fderiv ℝ (θ j) y = 0 := by
        by_contra h
        exact hy (support_fderiv_subset ℝ h)
      rw [this, norm_zero]; have := hr j; positivity
    have hyΩ := hθΩ j hy
    have hyj := htsupp2 j hy
    obtain ⟨δ, hδ, h⟩ := hloc y hyΩ
    set s := (hfin y).1.toFinset
    have hS := hasFDerivAt_tsum_of_eventually (fun k => φ (x k) (r k)) s (ball_mem_nhds y hδ) h
      fun k _ => ((contDiff_φ _ _).differentiable (by simp)) y
    have h1 := hS_one y hyΩ
    have hSne : S y ≠ 0 := by linarith
    have hinv := (hasDerivAt_inv hSne).comp_hasFDerivAt y hS
    have hφ := ((contDiff_φ (x j) (r j)).differentiable (by simp) y).hasFDerivAt
    have hθd := hφ.mul hinv
    rw [show θ j = φ (x j) (r j) * ((fun t : ℝ => t⁻¹) ∘ S) from rfl, hθd.fderiv]
    set S' := ∑' k, fderiv ℝ (φ (x k) (r k)) y
    -- bound on `‖S'‖`
    have hS'eq : S' = ∑ k ∈ s, fderiv ℝ (φ (x k) (r k)) y :=
      tsum_eq_sum fun k hk => fderiv_eq_zero_of_forall _ (ball_mem_nhds y hδ) (h k hk)
    have hcard : (s.card : ℝ) ≤ C := by
      have := (hfin y).2
      rw [Set.ncard_eq_toFinset_card _ (hfin y).1] at this
      exact_mod_cast this
    have hS'b : ‖S'‖ ≤ C * c ^ 2 * K₀ / r j := by
      rw [hS'eq]
      calc ‖∑ k ∈ s, fderiv ℝ (φ (x k) (r k)) y‖
          ≤ ∑ k ∈ s, ‖fderiv ℝ (φ (x k) (r k)) y‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ s, c ^ 2 * K₀ / r j := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hyk : y ∈ cube (x k) (2 * r k) := (hfin y).1.mem_toFinset.1 hk
            have e1 := (hdist j y hyj).1
            have e2 := (hdist k y hyk).2
            have hrjk : r j ≤ c ^ 2 * r k := by
              rw [div_le_iff₀ hc0] at e1; nlinarith
            refine (norm_fderiv_φ_le hK₀b _ (hr k) y).trans ?_
            rw [div_le_div_iff₀ (hr k) (hr j)]
            nlinarith [hr j, hr k]
        _ = s.card * (c ^ 2 * K₀ / r j) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C * (c ^ 2 * K₀ / r j) := by
            gcongr
            have := hr j; positivity
        _ = C * c ^ 2 * K₀ / r j := by ring
    have hφb := norm_fderiv_φ_le hK₀b (x j) (hr j) y
    have hφy0 := φ_nonneg (x j) (r j) y
    have hφy1 := φ_le_one (x j) (r j) y
    have hinv1 : (S y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hinv2 : (S y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    calc ‖φ (x j) (r j) y • ((-(S y ^ 2)⁻¹) • S') +
          ((fun t : ℝ => t⁻¹) ∘ S) y • fderiv ℝ (φ (x j) (r j)) y‖
        ≤ φ (x j) (r j) y * ((S y ^ 2)⁻¹ * ‖S'‖) +
          (S y)⁻¹ * ‖fderiv ℝ (φ (x j) (r j)) y‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp only [norm_smul, Function.comp_apply, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg hφy0, abs_of_nonneg (inv_nonneg.2 (hS_nonneg y)),
            abs_of_nonneg (inv_nonneg.2 (pow_nonneg (hS_nonneg y) 2))]
      _ ≤ 1 * (1 * ‖S'‖) + 1 * ‖fderiv ℝ (φ (x j) (r j)) y‖ := by
          gcongr
      _ ≤ C * c ^ 2 * K₀ / r j + K₀ / r j := by linarith
      _ = K₀ * (1 + C * c ^ 2) / r j := by ring
  · -- local finiteness
    obtain ⟨δ, hδ, h⟩ := exists_ball_of_whitney hc hr hcov hdist hy
    refine ⟨ball y δ, ball_mem_nhds y hδ, (hfin y).1.subset ?_⟩
    rintro k ⟨z, hz1, hz2⟩
    exact h k z hz2 (htsupp k hz1)

end Rigidity.WhitneyPartition
