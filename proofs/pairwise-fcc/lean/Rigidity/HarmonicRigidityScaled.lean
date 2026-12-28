/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicRigidity

/-!
# Harmonic rigidity on arbitrary cubes (scaled Lemma 3.6)

`Rigidity.Harmonic.harmonic_rigidity` is stated on the fixed cubes `(-2,2)ⁿ ⊃ (-1/2,1/2)ⁿ`.
Here we transfer it, by translation and dilation, to `cube x₀ (2r) ⊃ cube x₀ (r/2)` with the
same constant (`harmonic_rigidity_cube`).  The proof applies the unscaled lemma to
`w̃ y = r⁻¹ w (x₀ + r y)`, whose derivative is `Dw (x₀ + r y)`; the Jacobian factor `r⁻ⁿ`
appears on both sides with the power `1/p` and cancels.

Auxiliary lemmas (for `φ y = x₀ + r • y`, `r ≠ 0`):
* `fderiv_comp_affine`: `D (g ∘ φ) y = r • Dg (φ y)` (no differentiability needed);
* `laplacian_comp_affine`: `Δ (g ∘ φ) y = r² Δg (φ y)`;
* `HarmonicAt.comp_affine`, `HarmonicOnNhd.comp_affine`: harmonicity is preserved;
* `mem_cube_affine_iff`, `integrableOn_cube_comp_affine_iff`, `setIntegral_cube_comp_affine`:
  change of variables on cubes.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Filter Topology Set
open scoped Laplacian

noncomputable section

namespace Rigidity
namespace Harmonic

variable {n : ℕ}

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of `y ↦ g (x₀ + r • y)`, valid for every `g` (if `r ≠ 0`). -/
lemma fderiv_comp_affine (g : E n → F) (x₀ : E n) {r : ℝ} (hr : r ≠ 0) (y : E n) :
    fderiv ℝ (fun y => g (x₀ + r • y)) y = r • fderiv ℝ g (x₀ + r • y) := by
  let iso : E n ≃L[ℝ] E n := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have hiso : ∀ v, iso v = r • v := fun v => rfl
  have h1 : (fun y => g (x₀ + r • y)) = (fun z => g (x₀ + z)) ∘ iso := by
    funext y; simp [hiso]
  rw [h1, iso.comp_right_fderiv, fderiv_comp_add_left]
  ext v
  simp [hiso]

/-- Laplacian of `y ↦ g (x₀ + r • y)`. -/
lemma laplacian_comp_affine (g : E n → ℝ) (x₀ : E n) {r : ℝ} (hr : r ≠ 0) (y : E n) :
    Δ (fun y => g (x₀ + r • y)) y = r ^ 2 * Δ g (x₀ + r • y) := by
  have h1 : fderiv ℝ (fun y => g (x₀ + r • y)) =
      fun y => r • fderiv ℝ g (x₀ + r • y) := funext (fderiv_comp_affine g x₀ hr)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => g (x₀ + r • y))) y =
      r • r • fderiv ℝ (fderiv ℝ g) (x₀ + r • y) := by
    rw [h1]
    rw [show (fun y => r • fderiv ℝ g (x₀ + r • y)) = r • fun y => fderiv ℝ g (x₀ + r • y)
      from rfl, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_affine _ x₀ hr]
  rw [Mollifier.laplacian_eq_sum, Mollifier.laplacian_eq_sum, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma HarmonicAt.comp_affine {g : E n → ℝ} {x₀ y : E n} {r : ℝ} (hr : r ≠ 0)
    (h : InnerProductSpace.HarmonicAt g (x₀ + r • y)) :
    InnerProductSpace.HarmonicAt (fun y => g (x₀ + r • y)) y := by
  have hφ : Continuous fun y : E n => x₀ + r • y := by fun_prop
  refine ⟨h.1.comp y (by fun_prop), ?_⟩
  have := (hφ.tendsto y).eventually h.2
  filter_upwards [this] with z hz
  rw [laplacian_comp_affine g x₀ hr z]
  simp only [Pi.zero_apply] at hz ⊢
  rw [hz, mul_zero]

lemma HarmonicOnNhd.comp_affine {g : E n → ℝ} {U : Set (E n)} {x₀ : E n} {r : ℝ} (hr : r ≠ 0)
    (h : InnerProductSpace.HarmonicOnNhd g U) :
    InnerProductSpace.HarmonicOnNhd (fun y => g (x₀ + r • y))
      ((fun y => x₀ + r • y) ⁻¹' U) :=
  fun _ hy => HarmonicAt.comp_affine hr (h _ hy)

end Affine

section Cube

lemma mem_cube_affine_iff (x₀ y : E n) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    x₀ + r • y ∈ cube x₀ (r * s) ↔ y ∈ cube 0 s := by
  simp only [cube, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hr]
  exact forall_congr' fun i => mul_lt_mul_iff_right₀ hr

lemma indicator_cube_comp_affine (f : E n → ℝ) (x₀ : E n) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (cube 0 s).indicator (fun y => f (x₀ + r • y)) =
      fun y => (cube x₀ (r * s)).indicator f (x₀ + r • y) := by
  funext y
  by_cases hy : y ∈ cube 0 s
  · rw [indicator_of_mem hy, indicator_of_mem ((mem_cube_affine_iff x₀ y hr s).2 hy)]
  · rw [indicator_of_notMem hy,
      indicator_of_notMem (fun h => hy ((mem_cube_affine_iff x₀ y hr s).1 h))]

lemma integrableOn_cube_comp_affine_iff (f : E n → ℝ) (x₀ : E n) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun y => f (x₀ + r • y)) (cube 0 s) ↔ IntegrableOn f (cube x₀ (r * s)) := by
  rw [← integrable_indicator_iff (measurableSet_cube _ _),
    ← integrable_indicator_iff (measurableSet_cube _ _), indicator_cube_comp_affine f x₀ hr s,
    integrable_comp_smul_iff volume (fun z => (cube x₀ (r * s)).indicator f (x₀ + z)) hr.ne']
  constructor
  · intro h
    simpa using h.comp_add_left (-x₀)
  · intro h
    exact h.comp_add_left x₀

lemma setIntegral_cube_comp_affine (f : E n → ℝ) (x₀ : E n) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∫ y in cube 0 s, f (x₀ + r • y) = (r ^ n)⁻¹ * ∫ x in cube x₀ (r * s), f x := by
  rw [← integral_indicator (measurableSet_cube _ _),
    ← integral_indicator (measurableSet_cube _ _), indicator_cube_comp_affine f x₀ hr s,
    Measure.integral_comp_smul volume (fun z => (cube x₀ (r * s)).indicator f (x₀ + z)) r,
    integral_add_left_eq_self, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hr n)), smul_eq_mul]

end Cube

/-- **Lemma 3.6 on arbitrary cubes.**  With the constant `c` of `harmonic_rigidity`: for every
cube `x₀ + (-2r,2r)ⁿ` and every `w` with harmonic components there and `‖Dw‖_F ∈ L^p`, there is
`A` with
`(∫_{x₀+(-r/2,r/2)ⁿ} ‖Dw - A‖_F^p)^{1/p} ≤ c (∫_{x₀+(-2r,2r)ⁿ} dist(Dw, SO(n))^p)^{1/p}`. -/
theorem harmonic_rigidity_cube (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E n) (r : ℝ), 0 < r → ∀ (w : E n → E n),
      (∀ i, InnerProductSpace.HarmonicOnNhd (fun x => w x i) (cube x₀ (2 * r))) →
      IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ p) (cube x₀ (2 * r)) →
      IntegrableOn (fun x => distSO (fderiv ℝ w x) ^ p) (cube x₀ (2 * r)) ∧
      ∃ A : E n →L[ℝ] E n,
        (∫ x in cube x₀ (r / 2), fnorm (fderiv ℝ w x - A) ^ p) ^ (1 / p) ≤
          c * (∫ x in cube x₀ (2 * r), distSO (fderiv ℝ w x) ^ p) ^ (1 / p) := by
  obtain ⟨c, hc, H⟩ := harmonic_rigidity n hp
  refine ⟨c, hc, fun x₀ r hr w hw hint => ?_⟩
  have hr0 : r ≠ 0 := hr.ne'
  have h2r : 2 * r = r * 2 := mul_comm _ _
  have hr2 : r / 2 = r * (1 / 2) := by ring
  set w' : E n → E n := fun y => r⁻¹ • w (x₀ + r • y) with hw'
  have hDw' : ∀ y, fderiv ℝ w' y = fderiv ℝ w (x₀ + r • y) := by
    intro y
    have : w' = r⁻¹ • fun y => w (x₀ + r • y) := rfl
    rw [this, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_affine w x₀ hr0,
      smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hharm : ∀ i, InnerProductSpace.HarmonicOnNhd (fun x => w' x i) (cube (0 : E n) 2) := by
    intro i y hy
    have heq : (fun x => w' x i) = r⁻¹ • fun y => (fun x => w x i) (x₀ + r • y) := by
      funext x; simp [hw', smul_eq_mul]
    rw [heq]
    refine InnerProductSpace.HarmonicAt.const_smul ?_
    refine HarmonicAt.comp_affine hr0 (hw i _ ?_)
    rw [h2r]; exact (mem_cube_affine_iff x₀ y hr 2).2 hy
  have hint' : IntegrableOn (fun x => fnorm (fderiv ℝ w' x) ^ p) (cube (0 : E n) 2) := by
    simp_rw [hDw']
    exact (integrableOn_cube_comp_affine_iff (fun x => fnorm (fderiv ℝ w x) ^ p) x₀ hr 2).2
      (h2r ▸ hint)
  obtain ⟨hI, A, hA⟩ := H w' hharm hint'
  simp_rw [hDw'] at hI hA
  refine ⟨?_, A, ?_⟩
  · rw [h2r]
    exact (integrableOn_cube_comp_affine_iff (fun x => distSO (fderiv ℝ w x) ^ p) x₀ hr 2).1 hI
  · rw [setIntegral_cube_comp_affine (fun x => fnorm (fderiv ℝ w x - A) ^ p) x₀ hr,
      setIntegral_cube_comp_affine (fun x => distSO (fderiv ℝ w x) ^ p) x₀ hr,
      ← hr2, ← h2r] at hA
    have ha : 0 < (r ^ n)⁻¹ := inv_pos.2 (pow_pos hr n)
    have hp0 : 0 < p := by linarith
    have I1 : 0 ≤ ∫ x in cube x₀ (r / 2), fnorm (fderiv ℝ w x - A) ^ p :=
      setIntegral_nonneg (measurableSet_cube _ _) fun x _ => Real.rpow_nonneg (fnorm_nonneg _) _
    have I2 : 0 ≤ ∫ x in cube x₀ (2 * r), distSO (fderiv ℝ w x) ^ p :=
      setIntegral_nonneg (measurableSet_cube _ _) fun x _ => Real.rpow_nonneg (distSO_nonneg _) _
    rw [Real.mul_rpow ha.le I1, Real.mul_rpow ha.le I2] at hA
    have hb : 0 < ((r ^ n)⁻¹) ^ (1 / p) := Real.rpow_pos_of_pos ha _
    have : ((r ^ n)⁻¹) ^ (1 / p) *
        (∫ x in cube x₀ (r / 2), fnorm (fderiv ℝ w x - A) ^ p) ^ (1 / p) ≤
        ((r ^ n)⁻¹) ^ (1 / p) *
        (c * (∫ x in cube x₀ (2 * r), distSO (fderiv ℝ w x) ^ p) ^ (1 / p)) := by
      linarith
    exact le_of_mul_le_mul_left this hb

end Harmonic
end Rigidity
