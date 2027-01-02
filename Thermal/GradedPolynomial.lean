/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Graded
public import Thermal.ShiftPolynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Backward shifts on weighted polynomial spaces

The real part of a positive inner product on complex polynomials determines
the norm and the block adjoints. The homogeneous blocks are automatically
finite dimensional, and every polynomial has a finite degree cutoff.
-/

open MvPolynomial
open scoped InnerProductSpace

noncomputable section
namespace Thermal.Polynomial
variable {n : ℕ} [cd : InnerProductSpace.Core ℝ (MvPolynomial (Fin n) ℂ)]

/-- The normed additive group on polynomials induced by the given inner product core. -/
abbrev pNorm :
    NormedAddCommGroup (MvPolynomial (Fin n) ℂ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
attribute [local instance] pNorm

/-- The real inner product space on polynomials defined by the same core. -/
abbrev pInner :
    InnerProductSpace ℝ (MvPolynomial (Fin n) ℂ) :=
  InnerProductSpace.ofCore cd.toCore
attribute [local instance] pInner

omit cd in
theorem complete_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (hf : Module.Finite ℝ V) : CompleteSpace V :=
  FiniteDimensional.completeSpace ℝ V

/-- The grading by total degree, with completeness deduced block by block. -/
def grading
    (orth : ∀ {k l : ℕ}, k ≠ l → ∀ {p q : MvPolynomial (Fin n) ℂ},
      p.IsHomogeneous k → q.IsHomogeneous l → ⟪p, q⟫_ℝ = 0) :
    Grading (MvPolynomial (Fin n) ℂ) where
  H d := (homogeneousSubmodule (Fin n) ℂ d).restrictScalars ℝ
  full := by
    refine top_unique fun p _ => ?_
    rw [← sum_homogeneousComponent p]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i (homogeneousComponent_mem i p)
  complete d := by
    let V := homogeneousSubmodule (Fin n) ℂ d
    have : Module.Finite ℂ V := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
    have : Module.Finite ℝ V := Module.Finite.trans ℂ V
    exact complete_block (V.restrictScalars ℝ) this
  orth := fun {_ _} h {_ _} hp hq => orth h hp hq

/-- Multiplication by a coordinate in the norm defined by the given core. -/
def coordinate (i : Fin n)
    (iso : ∀ p : MvPolynomial (Fin n) ℂ, ⟪X i * p, X i * p⟫_ℝ = ⟪p, p⟫_ℝ) :
    MvPolynomial (Fin n) ℂ →ₗᵢ[ℝ] MvPolynomial (Fin n) ℂ where
  toLinearMap := LinearMap.mulLeft ℝ (X i)
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact iso p

variable (orth : ∀ {k l : ℕ}, k ≠ l → ∀ {p q : MvPolynomial (Fin n) ℂ},
    p.IsHomogeneous k → q.IsHomogeneous l → ⟪p, q⟫_ℝ = 0)
  (iso : ∀ (i : Fin n) (p : MvPolynomial (Fin n) ℂ), ⟪X i * p, X i * p⟫_ℝ = ⟪p, p⟫_ℝ)

theorem coordinate_raises (i : Fin n) : (grading orth).Raises (coordinate i (iso i)) := by
  intro k p hp
  change IsHomogeneous (X i * p) (k + 1)
  change IsHomogeneous p k at hp
  rw [mul_comm]
  exact hp.mul (isHomogeneous_X ℂ i)

omit cd in
/-- Real form of the commutator before choosing the weighted scalar product. -/
theorem angular_X_mul_real (γ : ℝ) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    angular (γ : ℂ) i (X i * p) = X i * (angular (γ : ℂ) i p +
      ((1 - γ) • p + γ • ∑ j, rename (Equiv.swap i j) p)) := by
  rw [angular_X_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.coe_smul, Complex.coe_smul]

variable {γ : ℝ}
  (ha : ∀ (i : Fin n) (p q : MvPolynomial (Fin n) ℂ),
    ⟪angular (γ : ℂ) i p, q⟫_ℝ = ⟪p, angular (γ : ℂ) i q⟫_ℝ)
  (hs : ∀ (i j : Fin n) (p q : MvPolynomial (Fin n) ℂ),
    ⟪rename (Equiv.swap i j) p, q⟫_ℝ = ⟪p, rename (Equiv.swap i j) q⟫_ℝ)

/-- The entire algebraic polynomial shift system. No backward operator or
Hilbert completion of the polynomial space is required as an input. -/
def system : ShiftSystem (Fin n) (MvPolynomial (Fin n) ℂ) γ where
  M i := coordinate i (iso i)
  B i := (grading orth).backward _ (coordinate_raises orth iso i)
  X i := (angular (γ : ℂ) i).restrictScalars ℝ
  S i j := (rename (R := ℂ) (Equiv.swap i j)).toLinearMap.restrictScalars ℝ
  adj i := (grading orth).adj _ (coordinate_raises orth iso i)
  symmX i := ha i
  inRange i p := angular_range (γ : ℂ) i p
  comm i p := angular_X_mul_real γ i p
  symmS i j := hs i j
  swap i j p := by
    change rename (Equiv.swap i j) (X j * p) = X i * rename (Equiv.swap i j) p
    rw [map_mul, rename_X, Equiv.swap_apply_right]

/-- The coordinate adjoint kills a polynomial once the number of shifts exceeds its degree. -/
theorem backward_cutoff (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    ((grading orth).backward _ (coordinate_raises orth iso i) ^ (p.totalDegree + 1)) p = 0 := by
  let B := (grading orth).backward _ (coordinate_raises orth iso i)
  let d := p.totalDegree + 1
  calc
    _ = (B ^ d) (∑ j ∈ Finset.range d, homogeneousComponent j p) :=
      congrArg (B ^ d) (sum_homogeneousComponent p).symm
    _ = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have h : (B ^ (j + 1)) (homogeneousComponent j p) = 0 :=
        (grading orth).cutoff _ (coordinate_raises orth iso i) (homogeneousComponent_mem j p)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [hk, add_comm _ k, pow_add, mul_apply_eq_comp, h, map_zero]

end Thermal.Polynomial
