/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.GradedPolynomial
public import Thermal.AngularAdjoint

@[expose] public section

/-!
# Weighted polynomial shifts for the circle

Haar rotation gives the homogeneous grading. The backward maps are built
from the preceding block, using the actual weighted scalar product.
-/

open MeasureTheory MvPolynomial
open scoped InnerProductSpace

noncomputable section

namespace Thermal.Weighted

variable {n : ℕ} (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 ≤ γ)

theorem orth_re {k l : ℕ} (h : k ≠ l) {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous l) :
    (pairing ν γ p q).re = 0 :=
  congrArg Complex.re (pairing_orthogonal ν γ hp hq h)

omit [ν.IsHaarMeasure] in
theorem iso_re (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    (pairing ν γ (X i * p) (X i * p)).re = (pairing ν γ p p).re :=
  congrArg Complex.re (pairing_X ν γ i p p)

/-- The adjoint of coordinate multiplication on the actual weighted polynomial space. -/
def backward (i : Fin n) : Module.End ℝ (MvPolynomial (Fin n) ℂ) :=
  letI cd := core ν hγ n
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  letI := InnerProductSpace.ofCore cd.toCore
  (Polynomial.grading (cd := cd) (orth_re ν)).backward _
    (Polynomial.coordinate_raises (cd := cd) (orth_re ν) (iso_re ν) i)

theorem backward_adj (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    (pairing ν γ p (X i * q)).re = (pairing ν γ (backward ν hγ i p) q).re := by
  let cd := core ν hγ n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  exact (Polynomial.grading (cd := cd) (orth_re ν)).adj _
    (Polynomial.coordinate_raises (cd := cd) (orth_re ν) (iso_re ν) i) p q

/-- The degree cutoff holds without symmetry of the input. -/
theorem backward_cutoff (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    (backward ν hγ i ^ (p.totalDegree + 1)) p = 0 :=
  Polynomial.backward_cutoff (cd := core ν hγ n) (orth_re ν) (iso_re ν) p i

variable (hpos : 0 < γ)

/-- All four operators on the original polynomial domain. -/
def shiftSystem (n : ℕ) :
    letI cd := core ν hpos.le n
    letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
    letI := InnerProductSpace.ofCore cd.toCore
    ShiftSystem (Fin n) (MvPolynomial (Fin n) ℂ) γ := by
  letI cd := core ν hpos.le n
  exact Polynomial.system (cd := cd) (orth_re ν) (iso_re ν)
    (fun i p q => congrArg Complex.re (Angle.angular_adjoint ν hpos i p q))
    (fun i j p q => congrArg Complex.re (pairing_swap ν γ i j p q))

/-- The analytic degree identity on the full polynomial domain for any symmetric p. -/
theorem polynomial_degree (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ i j, rename (Equiv.swap i j) p = p) :
    (pairing ν γ p (∑ i, X i * pderiv i p)).re =
      ∑ k ∈ Finset.range p.totalDegree,
        (γ * (pairing ν γ (∑ i, (backward ν hpos.le i ^ (k + 1)) p)
          (∑ i, (backward ν hpos.le i ^ (k + 1)) p)).re +
        (1 - γ) * ∑ i, (pairing ν γ ((backward ν hpos.le i ^ (k + 1)) p)
          ((backward ν hpos.le i ^ (k + 1)) p)).re) := by
  let cd := core ν hpos.le n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  let A := shiftSystem ν hpos n
  have h := shift_identity A (g := p) hp p.totalDegree (backward_cutoff ν hpos.le p)
  have hX (i : Fin n) : A.X i p = X i * pderiv i p :=
    Polynomial.angular_invariant (γ : ℂ) i (hp i)
  simp_rw [hX, ← real_inner_self_eq_norm_sq] at h
  rw [← inner_sum] at h
  exact h

end Thermal.Weighted
