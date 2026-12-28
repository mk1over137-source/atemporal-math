-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornCube
import Rigidity.CubeQ
import Rigidity.HarmonicEstimates
import Rigidity.HarmonicDeriv
import Rigidity.HarmonicMatrix

/-!
# Harmonic part of Korn's inequality: estimate on one cube

Proof of Theorem 2.1, harmonic part, for a single Whitney cube: if `w` is harmonic on
`x + [-4r, 4r]ⁿ`, then on `x + (-r, r)ⁿ`
`|D²w|² ≤ C r^{-(n+2)} ∫_{x + (-4r,4r)ⁿ} |Ew|²`.
(Chain: `Ew` harmonic ⇒ sup bound on `x + (-2r,2r)ⁿ`; `Korn.korn_cube` there gives an affine `a`
with `‖w - a‖_∞ ≲ r ‖Ew‖_∞`; interior Hessian estimate `norm_fderiv_fderiv_le_of_harmonic_cube`.)

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric

noncomputable section

namespace Rigidity.KornProof

open Rigidity.BabyKorn

variable {d : ℕ}

/-- `|Ew|²` (Frobenius), `Ew = (Dw + Dwᵀ)/2`, with `(Dw)ᵢⱼ = ∂ᵢ wⱼ`. -/
def symSq (w : E d → E d) (x : E d) : ℝ :=
  ∑ i, ∑ j, ((pd i (fun y => w y j) x + pd j (fun y => w y i) x) / 2) ^ 2

/-- `∑ₖ ‖D²wₖ‖²` (operator norms of the Hessians of the components). -/
def hessSq (w : E d → E d) (x : E d) : ℝ :=
  ∑ k, ‖fderiv ℝ (fderiv ℝ (fun y => w y k)) x‖ ^ 2

lemma symSq_nonneg (w : E d → E d) (x : E d) : 0 ≤ symSq w x := by
  unfold symSq; positivity

lemma hessSq_nonneg (w : E d → E d) (x : E d) : 0 ≤ hessSq w x := by
  unfold hessSq; positivity

/-- The entry `(Ew)ᵢⱼ = (∂ᵢ wⱼ + ∂ⱼ wᵢ) / 2`. -/
def symEnt (w : E d → E d) (i j : Fin d) (x : E d) : ℝ :=
  (pd i (fun y => w y j) x + pd j (fun y => w y i) x) / 2

lemma symSq_eq (w : E d → E d) (x : E d) : symSq w x = ∑ i, ∑ j, symEnt w i j x ^ 2 := rfl

lemma symEnt_sq_le_symSq (w : E d → E d) (x : E d) (i j : Fin d) :
    symEnt w i j x ^ 2 ≤ symSq w x := by
  rw [symSq_eq]
  calc symEnt w i j x ^ 2 ≤ ∑ j', symEnt w i j' x ^ 2 :=
        Finset.single_le_sum (f := fun j' => symEnt w i j' x ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', symEnt w i' j' x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Partial derivatives of a function harmonic on `s` are continuous on `s`. -/
lemma continuousOn_pd_of_harmonic {f : E d → ℝ} {s : Set (E d)}
    (hf : InnerProductSpace.HarmonicOnNhd f s) (i : Fin d) : ContinuousOn (pd i f) s := by
  intro z hz
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := (hf z hz).1.fderiv_right (m := 1) (by norm_num)
  exact (h1.continuousAt.clm_apply continuousAt_const).continuousWithinAt

lemma continuousOn_symEnt {w : E d → E d} {s : Set (E d)}
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) s) (i j : Fin d) :
    ContinuousOn (symEnt w i j) s :=
  ((continuousOn_pd_of_harmonic (hw j) i).add (continuousOn_pd_of_harmonic (hw i) j)).div_const 2

lemma continuousOn_symSq {w : E d → E d} {s : Set (E d)}
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) s) :
    ContinuousOn (symSq w) s := by
  have : symSq w = fun x => ∑ i, ∑ j, symEnt w i j x ^ 2 := rfl
  rw [this]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_symEnt hw i j).pow 2

lemma harmonicOnNhd_symEnt {w : E d → E d} {U : Set (E d)} (hU : IsOpen U)
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) U) (i j : Fin d) :
    InnerProductSpace.HarmonicOnNhd (symEnt w i j) U := by
  have h := ((Harmonic.harmonicOnNhd_pd hU (hw j) i).add
    (Harmonic.harmonicOnNhd_pd hU (hw i) j)).const_smul (c := (1 / 2 : ℝ))
  convert h using 1
  ext z
  simp [symEnt]
  ring

/-- The constant in the sup bound for `|Ew|²`. -/
def symConst (d : ℕ) : ℝ := (Mollifier.fbSup / Mollifier.bumpMass d) ^ 2 * 8 ^ d

lemma symConst_nonneg : 0 ≤ symConst d := by
  unfold symConst; positivity

/-- Sup bound for `|Ew|²` on `x + (-2r, 2r)ⁿ` by its integral on `x + (-4r, 4r)ⁿ`. -/
lemma symSq_le_integral [NeZero d] {w : E d → E d} {x : E d} {r : ℝ} (hr : 0 < r)
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (ccube x (4 * r)))
    {z : E d} (hz : z ∈ cube x (2 * r)) :
    symSq w z ≤ d ^ 2 * symConst d * (r ^ d)⁻¹ * ∫ y in cube x (4 * r), symSq w y := by
  have hw' : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (cube x (4 * r)) :=
    fun k => (hw k).mono (cube_subset_ccube _ _)
  have hint : ∀ f : E d → ℝ, ContinuousOn f (ccube x (4 * r)) → IntegrableOn f (cube x (4 * r)) :=
    fun f hf => (hf.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
  have hent : ∀ i j, symEnt w i j z ^ 2 ≤
      symConst d * (r ^ d)⁻¹ * ∫ y in cube x (4 * r), symSq w y := by
    intro i j
    have hz' : z ∈ cube x (4 * r / 2) := by
      have : 4 * r / 2 = 2 * r := by ring
      rwa [this]
    have hi2 : IntegrableOn (fun y => symEnt w i j y ^ 2) (cube x (4 * r)) :=
      hint _ ((continuousOn_symEnt hw i j).pow 2)
    have h1 := Harmonic.abs_rpow_le_of_harmonic (by positivity : 0 < 4 * r)
      (harmonicOnNhd_symEnt (isOpen_cube _ _) hw' i j) (p := 2) (by norm_num)
      (by simpa [Real.rpow_two, sq_abs] using hi2) hz'
    simp only [Real.rpow_two, sq_abs] at h1
    have h2 : ∫ y in cube x (4 * r), symEnt w i j y ^ 2 ≤ ∫ y in cube x (4 * r), symSq w y :=
      setIntegral_mono_on hi2 (hint _ (continuousOn_symSq hw)) (measurableSet_cube _ _)
        fun y _ => symEnt_sq_le_symSq w y i j
    have hZ := Mollifier.bumpMass_pos (n := d)
    have hK : 0 ≤ (Mollifier.fbSup / ((4 * r / 4) ^ d * Mollifier.bumpMass d)) ^ 2 *
        (2 * (4 * r)) ^ ((d : ℝ) * (2 - 1)) := by
      have := Mollifier.fbSup_nonneg; positivity
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_))
    rw [show (d : ℝ) * (2 - 1) = (d : ℕ) by ring, Real.rpow_natCast, symConst]
    field_simp
    ring
  rw [symSq_eq]
  calc ∑ i, ∑ j, symEnt w i j z ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d,
        symConst d * (r ^ d)⁻¹ * ∫ y in cube x (4 * r), symSq w y :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = _ := by simp; ring

lemma adjoint_apply_single (A : E d →L[ℝ] E d) (i j : Fin d) :
    ContinuousLinearMap.adjoint A (EuclideanSpace.single j 1) i =
      A (EuclideanSpace.single i 1) j := by
  have h1 : ∀ (v : E d) (k : Fin d), v k = inner ℝ (EuclideanSpace.single k (1 : ℝ)) v :=
    fun v k => by simp [EuclideanSpace.inner_single_left]
  rw [h1, h1 (A _), real_inner_comm, ContinuousLinearMap.adjoint_inner_left]

/-- `‖Dw + Dwᵀ‖ ≤ 2 |Ew|`. -/
lemma norm_fderiv_add_adjoint_le {w : E d → E d} {z : E d} (hd : DifferentiableAt ℝ w z) :
    ‖fderiv ℝ w z + ContinuousLinearMap.adjoint (fderiv ℝ w z)‖ ≤ 2 * √(symSq w z) := by
  refine (opNorm_le_fnorm _).trans (le_of_eq ?_)
  refine (pow_left_inj₀ (fnorm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [fnorm_sq_eq_sum_apply, mul_pow, Real.sq_sqrt (symSq_nonneg _ _), symSq_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_apply, PiLp.add_apply, adjoint_apply_single]
  have e1 := Harmonic.fderiv_apply_eq_pd hd i j
  have e2 := Harmonic.fderiv_apply_eq_pd hd j i
  simp only [Harmonic.e] at e1 e2
  unfold Harmonic.comp at e1 e2
  rw [e1, e2, symEnt]
  ring

/-- Average of a function bounded by `B` on a cube. -/
lemma setAverage_abs_le {f : E d → ℝ} {x : E d} {ρ B : ℝ} (hρ : 0 < ρ)
    (hf : ∀ z ∈ cube x ρ, |f z| ≤ B) : ⨍ z in cube x ρ, |f z| ≤ B := by
  have hvol : (volume : Measure (E d)).real (cube x ρ) = (2 * ρ) ^ d := by
    simpa [Measure.real] using volume_cube_toReal x hρ.le
  have hfin : volume (cube x ρ) < ⊤ := by
    rw [volume_cube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (f := fun z => |f z|) hfin
    (fun z hz => by simpa using hf z hz)
  rw [setAverage_eq, smul_eq_mul, hvol]
  rw [hvol] at h1
  have hpos : 0 < (2 * ρ) ^ d := by positivity
  calc ((2 * ρ) ^ d)⁻¹ * ∫ z in cube x ρ, |f z| ≤ ((2 * ρ) ^ d)⁻¹ * (B * (2 * ρ) ^ d) := by
        gcongr; exact (le_abs_self _).trans (by simpa using h1)
    _ = B := by field_simp

/-- **Harmonic part of Korn, one cube**, from a sup bound `B` for `|Ew|²` on `x + (-2r, 2r)ⁿ`:
`|D²w|² ≤ C r⁻² B` on `x + (-r, r)ⁿ`. -/
lemma hessSq_le_of_symSq_le {w : E d → E d} {x : E d} {r : ℝ} (hr : 0 < r)
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (ccube x (4 * r)))
    {B : ℝ} (hB0 : 0 ≤ B) (hBd : ∀ z ∈ cube x (2 * r), symSq w z ≤ B) :
    ∀ y ∈ cube x r, hessSq w y ≤ 100 * d ^ 11 * Harmonic.hessConst d ^ 2 * (r ^ 2)⁻¹ * B := by
  intro y hy
  set δ := 2 * √B with hδ
  have hU : IsOpen (cube x (4 * r)) := isOpen_cube _ _
  have hw' : ∀ k, InnerProductSpace.HarmonicOnNhd (Harmonic.comp w k) (cube x (4 * r)) :=
    fun k => (hw k).mono (cube_subset_ccube _ _)
  -- (ii) `‖Dw + Dwᵀ‖ ≤ δ` on `x + (-2r, 2r)ⁿ`
  have hsub : ccube x (2 * r) ⊆ cube x (4 * r) := fun z hz i => by
    have := hz i; linarith
  have hδbd : ∀ z ∈ cube x (2 * r),
      ‖fderiv ℝ w z + ContinuousLinearMap.adjoint (fderiv ℝ w z)‖ ≤ δ := by
    intro z hz
    refine (norm_fderiv_add_adjoint_le (Harmonic.differentiableAt_of_comp hU hw'
      (hsub (cube_subset_ccube _ _ hz)))).trans ?_
    rw [hδ]
    gcongr
    exact hBd z hz
  -- (iii) Korn on the cube, after translation
  set c := cubeCenter d (4 * r)
  set s := x - c with hs
  have hQ : Korn.Q d (4 * r) = cube c (2 * r) := by
    rw [Korn.Q_eq_cube]; congr 1; ring
  have hmem : ∀ z, z ∈ ccube c (2 * r) → z + s ∈ ccube x (2 * r) := fun z hz i => by
    have := hz i; simp only [hs, PiLp.add_apply, PiLp.sub_apply]
    convert this using 2; ring
  have hmem' : ∀ z, z ∈ cube c (2 * r) → z + s ∈ cube x (2 * r) := fun z hz i => by
    have := hz i; simp only [hs, PiLp.add_apply, PiLp.sub_apply]
    convert this using 2; ring
  have hwC : ContDiffOn ℝ 1 w (cube x (4 * r)) :=
    contDiffOn_euclidean.2 fun k => (Harmonic.contDiffOn_of_harmonic hU (hw' k)).of_le (by simp)
  have hu : ContDiffOn ℝ 1 (fun z => w (z + s)) (closure (Korn.Q d (4 * r))) := by
    refine hwC.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => ?_
    rw [hQ] at hz
    exact hsub (hmem z (closure_cube_subset _ _ hz))
  have hδu : ∀ z ∈ Korn.Q d (4 * r), ‖fderiv ℝ (fun z => w (z + s)) z +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun z => w (z + s)) z)‖ ≤ δ := by
    intro z hz
    rw [fderiv_comp_add_right]
    rw [hQ] at hz
    exact hδbd _ (hmem' z hz)
  obtain ⟨A, b, -, hAb⟩ := Korn.korn_cube (by positivity) hu hδu
  -- (iv) interior Hessian estimate, componentwise
  have hk : ∀ k, ‖fderiv ℝ (fderiv ℝ (fun z => w z k)) y‖ ≤
      Harmonic.hessConst d * 5 * d ^ 5 * r⁻¹ * δ := by
    intro k
    have hy' : y ∈ cube x (2 * r / 2) := by rwa [show 2 * r / 2 = r by ring]
    have h1 := Harmonic.norm_fderiv_fderiv_le_of_harmonic_cube (by positivity : 0 < 2 * r)
      ((hw k).mono fun z hz i => by have := hz i; linarith)
      ((EuclideanSpace.proj k : E d →L[ℝ] ℝ).comp A) (b k - A s k) hy'
    have h2 : ⨍ z in cube x (2 * r),
        |w z k - (((EuclideanSpace.proj k : E d →L[ℝ] ℝ).comp A) z + (b k - A s k))| ≤
        5 * d ^ 5 * (4 * r) * δ := by
      refine setAverage_abs_le (by positivity) fun z hz => ?_
      have hz' : z - s ∈ Korn.Q d (4 * r) := by
        rw [hQ]
        intro i
        have := hz i; simp only [hs, PiLp.sub_apply]
        convert this using 2; ring
      have h3 := hAb _ hz'
      simp only [sub_add_cancel] at h3
      refine le_trans (le_of_eq ?_) ((abs_le_norm _ k).trans h3)
      simp [map_sub]
      ring_nf
    have hH := Harmonic.hessConst_nonneg d
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    field_simp
    ring
  -- (v) square and sum
  have hk2 : ∀ k, ‖fderiv ℝ (fderiv ℝ (fun z => w z k)) y‖ ^ 2 ≤
      100 * d ^ 10 * Harmonic.hessConst d ^ 2 * (r ^ 2)⁻¹ * B := by
    intro k
    refine (pow_le_pow_left₀ (by positivity) (hk k) 2).trans (le_of_eq ?_)
    rw [hδ, mul_pow, mul_pow (2 : ℝ), Real.sq_sqrt hB0]
    field_simp
    ring
  unfold hessSq
  refine (Finset.sum_le_sum fun k _ => hk2 k).trans (le_of_eq ?_)
  simp
  ring

/-- **Harmonic part of Korn, one cube.** -/
theorem hessSq_le_cube [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : E d → E d) (x : E d) (r : ℝ), 0 < r →
      (∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (ccube x (4 * r))) →
      ∀ y ∈ cube x r, hessSq w y ≤ C * (r ^ (d + 2))⁻¹ * ∫ z in cube x (4 * r), symSq w z := by
  refine ⟨100 * d ^ 13 * Harmonic.hessConst d ^ 2 * symConst d, by
    have := symConst_nonneg (d := d); positivity, ?_⟩
  intro w x r hr hw y hy
  set S := ∫ z in cube x (4 * r), symSq w z with hS
  have hS0 : 0 ≤ S := setIntegral_nonneg (measurableSet_cube _ _) fun z _ => symSq_nonneg w z
  have hB0 : 0 ≤ d ^ 2 * symConst d * (r ^ d)⁻¹ * S := by
    have := symConst_nonneg (d := d); positivity
  refine (hessSq_le_of_symSq_le hr hw hB0 (fun z hz => symSq_le_integral hr hw hz) y hy).trans
    (le_of_eq ?_)
  rw [pow_add]
  field_simp

end Rigidity.KornProof
