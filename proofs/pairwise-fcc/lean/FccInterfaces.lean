module

public import FccStress
public import FccEstimates
public import FccStack

/-! Finite straight-segment partition, infinite shell balance and arbitrary cell cuts. -/

@[expose] public section

open Filter
open scoped Classical Topology

noncomputable section

namespace Fcc

/-- Reference segment parametrized by arclength for nonzero v. -/
def along (v : Point) (t : ℝ) : Point := (t / ‖v‖) • v

/-- P24–P25 partition with a common interpolant and cellwise edge data. -/
def segmented (K : ℝ) (v : Point) (n : ℕ) (t : ℕ → ℝ) (E : Finset Edge)
    (b : ℕ → Edge → ℝ) (u : (Point → Point) → Point → Point) : Prop :=
  t 0 = 0 ∧ t n = ‖v‖ ∧
  (∀ e ∈ E, unitBond e ∧ nearSegment v e) ∧
  (∀ w, Set.EqOn (u w) w lattice ∧ ∀ P : Finset Point, unitCell P →
    (P : Set Point) ⊆ lattice → interpolates (u w) P) ∧
  ∀ i < n, t i < t (i + 1) ∧ (∑ e ∈ E, |b i e|) ≤ K ∧
    (∀ w, ∀ s ∈ Set.Icc (t i) (t (i + 1)),
      inner ℝ v (u w (along v s) - u w (along v (t i))) / ‖v‖ =
        (s - t i) * ∑ e ∈ E, b i e * edgeForm w e) ∧
    ∀ e ∈ E, b i e ≠ 0 → ∀ x ∈ e, ∀ s ∈ Set.Icc (t i) (t (i + 1)),
      dist x (along v s) ≤ Real.sqrt 2

/-- Existence of straight-segment data with a uniform local mass bound. -/
def partitionClaim : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ v ∈ lattice, 1 < ‖v‖ →
    ∃ n t E b u, segmented K v n t E b u

/-- P31 translated ideal shell sum at a fixed unoriented unit edge. -/
def idealClaim : Prop :=
  ∀ (C : ℝ) E c, family C E c → ∀ (r : ℝ) (S : Finset Point), 1 < r →
    (S : Set Point) = {v ∈ lattice | ‖v‖ = r} → ∀ e : Edge, unitBond e →
    HasSum (fun z : lattice => ∑ v ∈ S, emitted E c (fun x => z.val + x) v e)
      ((S.card : ℝ) * r / 6)

/-- n by n by n copies of a motif along the given period basis. -/
def cellCut (A : BasisMap) (B : Finset Point) (n : ℕ) : Finset Point :=
  B.biUnion fun x => (Finset.univ : Finset (Fin 3 → Fin n)).image fun j =>
    x + A (grid fun i => ((j i).val : ℤ))

/-- P41 cardinality, outgoing summability and the energy limit of period boxes. -/
def cutClaim : Prop :=
  ∀ κ α : ℝ, 0 < κ → 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
    ∀ (A : BasisMap) (B : Finset Point), validBasis A B →
      (∀ n, (cellCut A B n).card = B.card * n ^ 3) ∧
      (∀ x ∈ B, Summable (outgoing V (crystal A B) x)) ∧
      Tendsto (fun n => energy V (cellCut A B n) / (cellCut A B n).card)
        atTop (𝓝 (periodEnergy V A B))

/-- Conditional implication from four explicit inputs to the P02 target. -/
def assemblyTarget : Prop :=
  latticeSumClaim → lowerClaim → upperClaim → limitClaim → mainClaim

end Fcc
