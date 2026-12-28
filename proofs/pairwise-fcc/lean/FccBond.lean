module

public import FccSpec
public import Mathlib.Data.Sym.Sym2

/-! Unit-edge length variations and the long-bond targets. -/

@[expose] public section

open scoped Classical RealInnerProductSpace

noncomputable section

namespace Fcc

/-- Unoriented pairs of points, allowing repetition until unit length is imposed. -/
abbrev Edge := Sym2 Point

/-- Unoriented unit edge with both endpoints on the lattice. -/
def unitBond (e : Edge) : Prop :=
  ∃ i ∈ lattice, ∃ j ∈ lattice, ‖j - i‖ = 1 ∧ e = s(i, j)

/-- First variation of unit length, written symmetrically in the endpoints. -/
def edgeForm (w : Point → Point) : Edge → ℝ :=
  Sym2.lift ⟨fun i j => inner ℝ (j - i) (w j - w i), by
    intro i j
    dsimp only
    rw [← neg_sub i j, ← neg_sub (w i) (w j), inner_neg_left, inner_neg_right, neg_neg]⟩

/-- First variation of the distance from the origin to v for nonzero v. -/
def longForm (v : Point) (w : Point → Point) : ℝ :=
  inner ℝ v (w v - w 0) / ‖v‖

/-- One array expresses the long variation for every velocity field. -/
def represents (v : Point) (E : Finset Edge) (c : Edge → ℝ) : Prop :=
  ∀ w : Point → Point, longForm v w = ∑ e ∈ E, c e * edgeForm w e

/-- Both endpoints are within the cell diameter of the reference segment. -/
def nearSegment (v : Point) (e : Edge) : Prop :=
  ∀ x ∈ e, ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (t • v) ≤ Real.sqrt 2

/-- Uniform support, mass, dilation and covariance requirements of P26. -/
def family (C : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ) : Prop :=
  ∀ v ∈ lattice, 1 < ‖v‖ →
    (∀ e ∈ E v, unitBond e ∧ nearSegment v e ∧ ‖c v e‖ ≤ C) ∧
    (∀ e ∉ E v, c v e = 0) ∧
    represents v (E v) (c v) ∧
    (∑ e ∈ E v, |c v e|) ≤ C * ‖v‖ ∧
    (∑ e ∈ E v, c v e) = ‖v‖ ∧
    ∀ R : Point ≃ₗᵢ[ℝ] Point, R '' lattice = lattice →
      ∀ e : Edge, c (R v) (Sym2.map R e) = c v e

/-- P26 existence of an equivariant reconstruction at every lattice scale. -/
def reconstructionClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ E c, family C E c

/-- Sharp lower bound on coefficient mass for any unit-edge representation. -/
def dilationClaim : Prop :=
  ∀ (v : Point) (E : Finset Edge) (c : Edge → ℝ),
    (∀ e ∈ E, unitBond e) → represents v E c →
      (∑ e ∈ E, c e) = ‖v‖ ∧ ‖v‖ ≤ ∑ e ∈ E, |c e|

/-- Sum of local coefficients weighted by the traversed lengths. -/
def combined (n : ℕ) (l : ℕ → ℝ) (b : ℕ → Edge → ℝ) (e : Edge) : ℝ :=
  ∑ i ∈ Finset.range n, l i * b i e

/-- Finite integration of a local representation with an edge residence bound. -/
def sliceClaim : Prop :=
  ∀ (v : Point) (E : Finset Edge) (n : ℕ) (l : ℕ → ℝ) (b : ℕ → Edge → ℝ)
    (u : ℕ → (Point → Point) → ℝ) (C D : ℝ),
    (∀ i < n, 0 ≤ l i) → (∑ i ∈ Finset.range n, l i) = ‖v‖ →
    (∀ i < n, (∑ e ∈ E, |b i e|) ≤ C) → 0 ≤ C →
    (∀ e ∈ E, (∑ i ∈ Finset.range n, if b i e = 0 then 0 else l i) ≤ D) →
    (∀ w, u n w - u 0 w = longForm v w) →
    (∀ i < n, ∀ w, u (i + 1) w - u i w = l i * ∑ e ∈ E, b i e * edgeForm w e) →
      represents v E (combined n l b) ∧
      (∑ e ∈ E, |combined n l b e|) ≤ C * ‖v‖ ∧
      ∀ e ∈ E, |combined n l b e| ≤ C * D

end Fcc
