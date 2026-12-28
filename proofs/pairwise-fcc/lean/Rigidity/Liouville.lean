/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic

/-!
# Liouville's theorem on rigid maps

We formalize Theorem 1.1 (Liouville) of the lecture notes: if `Ω ⊆ ℝⁿ` is open and
`u : Ω → ℝⁿ` is `C¹` with `Du(x) ∈ SO(n)` for every `x ∈ Ω`, then `D²u = 0`; in fact `Du` is
locally constant and `u` is locally affine.

The proof follows the notes: `u` is locally `1`-Lipschitz by the mean value inequality, and so is
the local inverse (inverse function theorem), hence `u` is locally an isometry.  Differentiating
the identity `‖u y - u z‖² = ‖y - z‖²` first in `y` and then in `z` gives
`⟪Du(z) k, Du(y) h⟫ = ⟪k, h⟫`, which forces `Du(z) = Du(y)`.  (We work with inner products
instead of transposes; the determinant condition is not needed for the argument.)

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open Filter Topology Metric

namespace Rigidity

/-- A linear map `A` of `ℝⁿ` is a rotation, i.e. lies in `SO(n)`: it preserves the norm
(equivalently `AᵀA = Id`) and has determinant `1`. -/
def IsRotation {n : ℕ} (A : E n →L[ℝ] E n) : Prop :=
  (∀ v, ‖A v‖ = ‖v‖) ∧ LinearMap.det (A : E n →ₗ[ℝ] E n) = 1

section Helpers

variable {n : ℕ}

/-- A norm-preserving continuous linear endomorphism of `ℝⁿ` is a linear isometry equivalence. -/
lemma exists_equiv_of_norm_eq (A : E n →L[ℝ] E n) (h : ∀ v, ‖A v‖ = ‖v‖) :
    ∃ L : E n ≃L[ℝ] E n, (L : E n →L[ℝ] E n) = A ∧ ∀ v, ‖L.symm v‖ = ‖v‖ := by
  let li : E n →ₗᵢ[ℝ] E n := ⟨A, h⟩
  let Li := li.toLinearIsometryEquiv rfl
  refine ⟨Li.toContinuousLinearEquiv, ?_, fun v => Li.symm.norm_map v⟩
  ext v
  rfl

/-- Mean value inequality on a convex set with derivative of norm at most one. -/
lemma norm_sub_le_of_fderiv {g : E n → E n} {s : Set (E n)} (hs : Convex ℝ s)
    (hd : ∀ y ∈ s, DifferentiableAt ℝ g y) (hn : ∀ y ∈ s, ‖fderiv ℝ g y‖ ≤ 1) :
    ∀ y ∈ s, ∀ z ∈ s, ‖g y - g z‖ ≤ ‖y - z‖ := by
  have := Convex.lipschitzOnWith_of_nnNorm_fderiv_le (C := 1) hd
    (fun y hy => by simpa [← NNReal.coe_le_coe] using hn y hy) hs
  intro y hy z hz
  simpa [dist_eq_norm] using this.dist_le_mul y hy z hz

/-- If `u` is `C¹`-differentiable on an open set `B` with `Du` isometric and `u` itself an
isometry on `B`, then `Du` is constant on `B`. -/
lemma fderiv_eq_of_isometryOn {u : E n → E n} {B : Set (E n)} (hB : IsOpen B)
    (hdiff : ∀ y ∈ B, DifferentiableAt ℝ u y) (hiso : ∀ y ∈ B, ∀ v, ‖fderiv ℝ u y v‖ = ‖v‖)
    (hu : ∀ y ∈ B, ∀ z ∈ B, ‖u y - u z‖ = ‖y - z‖) :
    ∀ y ∈ B, ∀ z ∈ B, fderiv ℝ u z = fderiv ℝ u y := by
  -- differentiate in `y`
  have step1 : ∀ y ∈ B, ∀ z ∈ B, ∀ h, inner ℝ (u y - u z) (fderiv ℝ u y h) = inner ℝ (y - z) h := by
    intro y hy z hz h
    have h1 := ((hdiff y hy).hasFDerivAt.sub_const (u z)).norm_sq
    have h2 := ((hasFDerivAt_id y).sub_const z).norm_sq
    have h3 : (fun w => ‖u w - u z‖ ^ 2) =ᶠ[𝓝 y] fun w => ‖id w - z‖ ^ 2 := by
      filter_upwards [hB.mem_nhds hy] with w hw
      simp [hu w hw z hz]
    have := congrArg (fun T => T h) (h1.unique (h2.congr_of_eventuallyEq h3))
    simpa [inner_sub_left] using this
  -- differentiate in `z`
  have step2 : ∀ y ∈ B, ∀ z ∈ B, ∀ k h,
      inner ℝ (fderiv ℝ u z k) (fderiv ℝ u y h) = inner ℝ k h := by
    intro y hy z hz k h
    have h1 := ((hasFDerivAt_const (u y) z).sub (hdiff z hz).hasFDerivAt).inner ℝ
      (hasFDerivAt_const (fderiv ℝ u y h) z)
    have h2 := ((hasFDerivAt_const y z).sub (hasFDerivAt_id z)).inner ℝ
      (hasFDerivAt_const h z)
    have h3 : (fun w => inner ℝ (u y - u w) (fderiv ℝ u y h)) =ᶠ[𝓝 z]
        fun w => inner ℝ (y - id w) h := by
      filter_upwards [hB.mem_nhds hz] with w hw
      simpa using step1 y hy w hw h
    have := congrArg (fun T => T k) (h1.unique (h2.congr_of_eventuallyEq h3))
    simpa using this
  intro y hy z hz
  obtain ⟨L, hL, -⟩ := exists_equiv_of_norm_eq _ (hiso y hy)
  refine ContinuousLinearMap.ext fun k => ?_
  obtain ⟨h, hh⟩ : ∃ h, fderiv ℝ u y h = fderiv ℝ u z k - fderiv ℝ u y k :=
    ⟨L.symm (fderiv ℝ u z k - fderiv ℝ u y k), by rw [← hL]; simp⟩
  have key : inner ℝ (fderiv ℝ u z k - fderiv ℝ u y k) (fderiv ℝ u y h) = 0 := by
    rw [inner_sub_left, step2 y hy z hz, step2 y hy y hy, sub_self]
  rw [hh] at key
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp key))

end Helpers

variable {n : ℕ}

/-- **Liouville's theorem** (Theorem 1.1 in the notes), local form: if `u` is `C¹` on the open set
`Ω` and `Du(y) ∈ SO(n)` for all `y ∈ Ω`, then `Du` is locally constant. -/
theorem fderiv_eventuallyEq_of_isRotation {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n}
    (hu : ContDiffOn ℝ 1 u Ω) (hrot : ∀ x ∈ Ω, IsRotation (fderiv ℝ u x)) :
    ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, fderiv ℝ u y = fderiv ℝ u x := by
  intro x hx
  have hcd : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y := fun y hy => hu.contDiffAt (hΩ.mem_nhds hy)
  have hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy =>
    (hcd y hy).differentiableAt one_ne_zero
  have hnorm : ∀ y ∈ Ω, ‖fderiv ℝ u y‖ ≤ 1 := fun y hy =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
      simp [(hrot y hy).1 v])
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  -- `u` is `1`-Lipschitz on the ball
  have hlip := norm_sub_le_of_fderiv (g := u) (convex_ball x r)
    (fun y hy => hdiff y (hrΩ hy)) (fun y hy => hnorm y (hrΩ hy))
  -- the inverse function
  obtain ⟨L, hL, hLs⟩ := exists_equiv_of_norm_eq _ (hrot x hx).1
  have hf' : HasFDerivAt u (L : E n →L[ℝ] E n) x := by
    rw [hL]; exact (hdiff x hx).hasFDerivAt
  set e := (hcd x hx).toOpenPartialHomeomorph u hf' one_ne_zero with he
  have hecoe : (e : E n → E n) = u := rfl
  have hxe : x ∈ e.source := (hcd x hx).mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hxt : u x ∈ e.target :=
    (hcd x hx).image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  have hTopen : IsOpen (e.target ∩ e.symm ⁻¹' (ball x r)) :=
    e.isOpen_inter_preimage_symm isOpen_ball
  have hxT : u x ∈ e.target ∩ e.symm ⁻¹' (ball x r) := by
    refine ⟨hxt, ?_⟩
    simp only [Set.mem_preimage]
    rw [← hecoe, e.left_inv hxe]
    exact mem_ball_self hr
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.mp hTopen _ hxT
  -- the inverse is `1`-Lipschitz near `u x`
  have hwd : ∀ Y ∈ ball (u x) ρ, ∃ L' : E n →L[ℝ] E n, HasFDerivAt e.symm L' Y ∧ ‖L'‖ ≤ 1 := by
    intro Y hY
    obtain ⟨hY1, hY2⟩ := hρT hY
    obtain ⟨M, hc, hMs⟩ := exists_equiv_of_norm_eq _ (hrot _ (hrΩ hY2)).1
    refine ⟨(M.symm : E n →L[ℝ] E n), e.hasFDerivAt_symm hY1 ?_, ?_⟩
    · rw [hc]; exact (hdiff _ (hrΩ hY2)).hasFDerivAt
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
        simpa using (hMs v).le)
  have hwlip : ∀ Y ∈ ball (u x) ρ, ∀ Z ∈ ball (u x) ρ, ‖e.symm Y - e.symm Z‖ ≤ ‖Y - Z‖ := by
    refine norm_sub_le_of_fderiv (convex_ball _ _)
      (fun Y hY => (hwd Y hY).choose_spec.1.differentiableAt) (fun Y hY => ?_)
    obtain ⟨L', h1, h2⟩ := hwd Y hY
    rwa [h1.fderiv]
  -- `u` is an isometry near `x`
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ ball x r ∧ u y ∈ ball (u x) ρ := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hxe
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ ball x r := isOpen_ball.mem_nhds (mem_ball_self hr)
    have h3 : ∀ᶠ y in 𝓝 x, u y ∈ ball (u x) ρ :=
      (e.continuousAt hxe).eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
    filter_upwards [h1, h2, h3] with y a b c using ⟨a, b, c⟩
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hiso : ∀ y ∈ ball x δ, ∀ z ∈ ball x δ, ‖u y - u z‖ = ‖y - z‖ := by
    intro y hy z hz
    obtain ⟨a1, a2, a3⟩ := hδB y hy
    obtain ⟨b1, b2, b3⟩ := hδB z hz
    apply le_antisymm (hlip y a2 z b2)
    have := hwlip _ a3 _ b3
    rwa [← hecoe, e.left_inv a1, e.left_inv b1] at this
  have hconst := fderiv_eq_of_isometryOn isOpen_ball
    (fun y hy => hdiff y (hrΩ (hδB y hy).2.1))
    (fun y hy v => (hrot y (hrΩ (hδB y hy).2.1)).1 v) hiso
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with y hy
  exact hconst x (mem_ball_self hδ) y hy

/-- **Liouville's theorem** (Theorem 1.1 in the notes): if `u` is `C¹` on the open set `Ω` and
`Du ∈ SO(n)` pointwise, then `D²u = 0` on `Ω`. -/
theorem fderiv_fderiv_eq_zero_of_isRotation {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n}
    (hu : ContDiffOn ℝ 1 u Ω) (hrot : ∀ x ∈ Ω, IsRotation (fderiv ℝ u x)) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ u) x = 0 := by
  intro x hx
  have h := fderiv_eventuallyEq_of_isRotation hΩ hu hrot x hx
  rw [Filter.EventuallyEq.fderiv_eq h]
  simp

/-- **Liouville's theorem**, affine form: `u` is affine in a neighbourhood of each point of `Ω`. -/
theorem eventually_eq_affine_of_isRotation {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n}
    (hu : ContDiffOn ℝ 1 u Ω) (hrot : ∀ x ∈ Ω, IsRotation (fderiv ℝ u x)) :
    ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, u y = u x + fderiv ℝ u x (y - x) := by
  intro x hx
  have hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy =>
    (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.mp
    ((fderiv_eventuallyEq_of_isRotation hΩ hu hrot x hx).and (hΩ.mem_nhds hx))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  have hconv := convex_ball x r
  have hd : DifferentiableOn ℝ (fun w => u w - fderiv ℝ u x w) (ball x r) := fun w hw =>
    ((hdiff w (hrB w hw).2).sub (fderiv ℝ u x).differentiableAt).differentiableWithinAt
  have hf' : ∀ w ∈ ball x r, fderivWithin ℝ (fun w => u w - fderiv ℝ u x w) (ball x r) w = 0 := by
    intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw,
      fderiv_fun_sub (hdiff w (hrB w hw).2) (fderiv ℝ u x).differentiableAt,
      (hrB w hw).1]
    simp
  have h : u y - fderiv ℝ u x y = u x - fderiv ℝ u x x :=
    hconv.is_const_of_fderivWithin_eq_zero hd hf' hy (mem_ball_self hr)
  rw [map_sub]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- Bridge to matrices: `A` is a rotation in the sense of `IsRotation` iff its matrix in the
standard basis lies in `SO(n)`, i.e. `Fᵀ F = Id` and `det F = 1`. -/
theorem isRotation_iff_toMatrix_mem_specialOrthogonalGroup (A : E n →L[ℝ] E n) :
    IsRotation A ↔
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A : E n →ₗ[ℝ] E n) ∈
        Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff',
    LinearMap.det_toMatrix]
  refine and_congr ?_ Iff.rfl
  have h1 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A : E n →ₗ[ℝ] E n) =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ) (A : E n →ₗ[ℝ] E n) :=
    rfl
  rw [h1, ← map_star, ← map_mul, EmbeddingLike.map_eq_one_iff,
    ContinuousLinearMap.norm_map_iff_adjoint_comp_self]
  have key : ∀ w, (star (A : E n →ₗ[ℝ] E n)) w = ContinuousLinearMap.adjoint A w := fun w => by
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_eq_toCLM_adjoint]
    rfl
  constructor
  · intro h
    ext v : 1
    simpa [key] using DFunLike.congr_fun h v
  · intro h
    ext v : 1
    simpa [key] using DFunLike.congr_fun h v

end Rigidity
