/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# The cofactor matrix and the Piola identity

Self-contained (Mathlib only).  For `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`:

* `Piola.cof F := (Matrix.adjugate F)ᵀ`, the cofactor matrix, `cof F = D det F`;
* `Piola.jac u x`, the Jacobian matrix `(∂_j u_i (x))_{ij}`;
* `Piola.cof_apply`: `cof F a j = ∑_{σ, σ a = j} sign σ ∏_{i ≠ a} F i (σ i)`;
* `Piola.transpose_mul_cof : Fᵀ * cof F = det F • 1`, `Piola.cof_eq_self_of_rotation`;
* `Piola.jacC v x`: Jacobian of a field given by scalar components (`C²` hypotheses are on these);
* `Piola.div_cof_jacC_eq_zero`, `Piola.div_cof_jac_eq_zero` (Piola identity, Lemma 3.3 of the
  notes, classical version): if `u` is `C²` near `x` then `∑_j ∂_j (cof Du)_{aj} (x) = 0` for
  every row `a`.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open Matrix Finset Equiv

noncomputable section

namespace Piola

variable {n : ℕ}

/-- The cofactor matrix `cof F = (adjugate F)ᵀ`; it is the derivative `D det F`. -/
def cof (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (Matrix.adjugate F)ᵀ

/-- The `j`-th standard basis vector of `ℝⁿ`. -/
abbrev e (j : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1

/-- The Jacobian matrix `(jac u x) i j = ∂_j u_i (x)`. -/
def jac (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ u x (e j) i

lemma cof_apply_eq_adjugate (F : Matrix (Fin n) (Fin n) ℝ) (a j : Fin n) :
    cof F a j = Matrix.adjugate F j a := rfl

/-- `F ^T * cof F = det F • 1`. -/
theorem transpose_mul_cof (F : Matrix (Fin n) (Fin n) ℝ) :
    Fᵀ * cof F = F.det • (1 : Matrix _ _ ℝ) := by
  unfold cof
  rw [← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one]

/-- `F * (cof F)ᵀ = det F • 1`. -/
theorem mul_transpose_cof (F : Matrix (Fin n) (Fin n) ℝ) :
    F * (cof F)ᵀ = F.det • (1 : Matrix _ _ ℝ) := by
  unfold cof
  rw [Matrix.transpose_transpose, Matrix.mul_adjugate]

/-- For a rotation `R` (`Rᵀ R = 1`, `det R = 1`) one has `cof R = R`. -/
theorem cof_eq_self_of_rotation (R : Matrix (Fin n) (Fin n) ℝ) (h1 : Rᵀ * R = 1) (h2 : R.det = 1) :
    cof R = R := by
  have h3 : R * Rᵀ = 1 := mul_eq_one_comm.mp h1
  have := transpose_mul_cof R
  rw [h2, one_smul] at this
  calc cof R = (R * Rᵀ) * cof R := by rw [h3, one_mul]
    _ = R := by rw [Matrix.mul_assoc, this, Matrix.mul_one]

/-- Leibniz formula for the cofactor: `cof F a j = ∑_{σ, σ a = j} sign σ ∏_{i ≠ a} F i (σ i)`. -/
theorem cof_apply (F : Matrix (Fin n) (Fin n) ℝ) (a j : Fin n) :
    cof F a j = ∑ σ : Perm (Fin n),
      if σ a = j then (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ univ.erase a, F i (σ i) else 0 := by
  rw [cof_apply_eq_adjugate, Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
  simp only [Matrix.transpose_apply, Matrix.updateRow_apply]
  have : ∏ x ∈ univ.erase a, (if x = a then (Pi.single j (1:ℝ) : Fin n → ℝ) (σ x) else F x (σ x))
      = ∏ i ∈ univ.erase a, F i (σ i) :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  rw [this]
  by_cases h : σ a = j
  · simp [h, Units.smul_def, zsmul_eq_mul]
  · simp [h]


section Analytic

variable {v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Jacobian matrix of a vector field given by its scalar components `v i`:
`(jacC v x) i j = ∂_j (v i) (x)`. -/
def jacC (v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (v i) x (e j)

/-- Evaluation `ℓ ↦ ℓ e_j` as a continuous linear functional on `(E →L ℝ)`. -/
def ev (j : Fin n) : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (e j)

/-- The entries of the Jacobian are differentiable at `x` when the components are `C²` at `x`. -/
lemma hasFDerivAt_jacC (hv : ∀ i, ContDiffAt ℝ 2 (v i) x) (i j : Fin n) :
    HasFDerivAt (fun y => jacC v y i j) ((ev j).comp (fderiv ℝ (fderiv ℝ (v i)) x)) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (v i)) x := (hv i).fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ (v i)) (fderiv ℝ (fderiv ℝ (v i)) x) x :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt
  exact (ev j).hasFDerivAt.comp x h2

/-- Derivative of the `σ`-th term of the Leibniz expansion of `cof (jacC v y) a j`. -/
def dterm (v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a j : Fin n) (σ : Perm (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if σ a = j then (Equiv.Perm.sign σ : ℝ) •
    ∑ i ∈ univ.erase a, (∏ k ∈ (univ.erase a).erase i, jacC v x k (σ k)) •
      (ev (σ i)).comp (fderiv ℝ (fderiv ℝ (v i)) x)
  else 0

lemma hasFDerivAt_term (hv : ∀ i, ContDiffAt ℝ 2 (v i) x) (a j : Fin n) (σ : Perm (Fin n)) :
    HasFDerivAt (fun y => if σ a = j then (Equiv.Perm.sign σ : ℝ) *
      ∏ i ∈ univ.erase a, jacC v y i (σ i) else 0) (dterm v x a j σ) x := by
  unfold dterm
  split_ifs
  · exact (HasFDerivAt.finsetProd (fun i _ => hasFDerivAt_jacC hv i (σ i))).const_mul _
  · exact hasFDerivAt_const _ _

lemma hasFDerivAt_cof_jacC (hv : ∀ i, ContDiffAt ℝ 2 (v i) x) (a j : Fin n) :
    HasFDerivAt (fun y => cof (jacC v y) a j) (∑ σ : Perm (Fin n), dterm v x a j σ) x := by
  have := HasFDerivAt.fun_sum (u := (univ : Finset (Perm (Fin n))))
    (fun σ _ => hasFDerivAt_term hv a j σ)
  simpa only [cof_apply] using this

/-- **Piola identity** (classical form, Lemma 3.3 of the notes), for a vector field given by its
scalar components `v i`: if all `v i` are `C²` near `x`, then
`∑_j ∂_j (cof Dv)_{a j} (x) = 0` for every row `a`. -/
theorem div_cof_jacC_eq_zero (hv : ∀ i, ContDiffAt ℝ 2 (v i) x) (a : Fin n) :
    ∑ j, fderiv ℝ (fun y => cof (jacC v y) a j) x (e j) = 0 := by
  have hsymm := fun i => (hv i).isSymmSndFDerivAt (by simp)
  simp_rw [fun j => (hasFDerivAt_cof_jacC hv a j).fderiv]
  simp only [_root_.sum_apply, dterm]
  rw [Finset.sum_comm]
  have step : ∀ σ : Perm (Fin n), ∑ j, (if σ a = j then (Equiv.Perm.sign σ : ℝ) •
      ∑ i ∈ univ.erase a, (∏ k ∈ (univ.erase a).erase i, jacC v x k (σ k)) •
        (ev (σ i)).comp (fderiv ℝ (fderiv ℝ (v i)) x) else 0) (e j)
      = ∑ i ∈ univ.erase a, (Equiv.Perm.sign σ : ℝ) *
        ((∏ k ∈ (univ.erase a).erase i, jacC v x k (σ k)) *
          fderiv ℝ (fderiv ℝ (v i)) x (e (σ a)) (e (σ i))) := by
    intro σ
    rw [Finset.sum_eq_single (σ a)]
    · simp only [↓reduceIte, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, ev, ContinuousLinearMap.apply_apply, Finset.mul_sum]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hia : i ≠ a := Finset.ne_of_mem_erase hi
  set f : Perm (Fin n) → ℝ := fun σ => (Equiv.Perm.sign σ : ℝ) *
        ((∏ k ∈ (univ.erase a).erase i, jacC v x k (σ k)) *
          fderiv ℝ (fderiv ℝ (v i)) x (e (σ a)) (e (σ i))) with hf
  have hneg : ∀ σ, f (σ * Equiv.swap a i) = - f σ := by
    intro σ
    simp only [hf, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hia.symm, Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hp : ∏ k ∈ (univ.erase a).erase i, jacC v x k (σ (Equiv.swap a i k))
        = ∏ k ∈ (univ.erase a).erase i, jacC v x k (σ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ i := Finset.ne_of_mem_erase hk
      have hk2 : k ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [Equiv.swap_apply_of_ne_of_ne hk2 hk1]
    rw [hp, hsymm i (e (σ i)) (e (σ a))]
    push_cast
    ring
  have h1 : ∑ σ, f σ = ∑ σ, f (σ * Equiv.swap a i) :=
    (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a i)) _ _ (fun _ => rfl)).symm
  rw [Finset.sum_congr rfl fun σ _ => hneg σ, Finset.sum_neg_distrib] at h1
  linarith

/-- The Jacobian of `u` is the Jacobian of its components. -/
lemma jac_eq_jacC (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu : DifferentiableAt ℝ u x) :
    jac u x = jacC (fun i y => u y i) x := by
  ext i j
  have : HasFDerivAt (fun y => u y i) ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).comp (fderiv ℝ u x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  simp [jac, jacC, this.fderiv]

/-- **Piola identity** (classical form, Lemma 3.3 of the notes): if `u` is `C²` near `x`, then
`∑_j ∂_j (cof Du)_{a j} (x) = 0` for every row `a`. -/
theorem div_cof_jac_eq_zero {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (a : Fin n) :
    ∑ j, fderiv ℝ (fun y => cof (jac u y) a j) x (e j) = 0 := by
  have hc : ∀ i, ContDiffAt ℝ 2 (fun y => u y i) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu
  have hev : ∀ᶠ y in nhds x, jac u y = jacC (fun i y => u y i) y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact jac_eq_jacC u (hy.differentiableAt (by simp))
  have := div_cof_jacC_eq_zero hc a
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy => by simp only [hy])

/-- Piola identity on an open set: `u ∈ C²(Ω)`. -/
theorem div_cof_jac_eq_zero_of_contDiffOn {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (a : Fin n) :
    ∑ j, fderiv ℝ (fun y => cof (jac u y) a j) x (e j) = 0 :=
  div_cof_jac_eq_zero (hu.contDiffAt (hΩ.mem_nhds hx)) a

end Analytic

end Piola
