module

public import FccBond
public import FccClaim
public import FccCharts

/-! Ordered roots and unoriented contact coefficients, P30–P33. -/

@[expose] public section

open scoped Classical

noncomputable section

namespace Fcc

/-- Unordered contacts of distinct atoms. -/
def actualEdges (α : ℝ) (X : Finset Point) : Finset Edge :=
  (X.offDiag.filter fun p => dist p.1 p.2 ≤ 1 + α).image fun p => s(p.1, p.2)


/-- Contribution of one ordered reference bond to an unoriented physical edge. -/
def emitted (E : Point → Finset Edge) (c : Point → Edge → ℝ)
    (u : Point → Point) (v : Point) (e : Edge) : ℝ :=
  ∑ f ∈ E v, if Sym2.map u f = e then c v f else 0

/-- Active centre and noncontact length within its available radius. -/
def retained (α L : ℝ) (X : Finset Point) (x v : Point) : Prop :=
  2 ≤ chartRadius α L X x ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ chartRadius α L X x

/-- Total retained contributions to one contact from a list of displacements. -/
def received (α L : ℝ) (X : Finset Point) (E : Point → Finset Edge)
    (c : Point → Edge → ℝ) (u : Point → Point → Point) (S : Finset Point) (e : Edge) : ℝ :=
  ∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then emitted E c (u x) v e else 0

/-- Both endpoints lie at depth at least four times the cutoff scale. -/
def deepEdge (B : Finset Point) (r : ℝ) (e : Edge) : Prop :=
  ∀ x ∈ e, ∀ y ∈ B, 40000 * r ≤ dist x y

/-- Interior shell identity and the global absolute error bound at the boundary. -/
def shellBalance (α L C : ℝ) (X : Finset Point) (E : Point → Finset Edge)
    (c : Point → Edge → ℝ) (u : Point → Point → Point) : Prop :=
  ∀ (r : ℝ) (S : Finset Point), 1 < r → (S : Set Point) = {v ∈ lattice | ‖v‖ = r} →
    let A := received α L X E c u S
    let t := (S.card : ℝ) * r / 6
    (∀ e ∈ actualEdges α X, deepEdge (bad α L X) r e → A e = t) ∧
    (∑ e ∈ actualEdges α X, |A e - t|) ≤ C * S.card * r ^ 4 * (bad α L X).card

/-- Physical energy change minus its reconstructed linear part. -/
def bondError (V : ℝ → ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ)
    (u : Point → Point) (x v : Point) : ℝ :=
  V (dist (u v) x) - V ‖v‖ -
    deriv V ‖v‖ * ∑ e ∈ E v, c v e * (edgeLength u e - 1)

/-- P30–P33 target for common charts and coefficients with aggregate error control. -/
def stressClaim : Prop :=
  ∃ (L C : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ),
    16 < L ∧ 0 < C ∧ family C E c ∧
    ∀ κ : ℝ, 0 < κ → ∃ a : ℝ, 0 < a ∧ C * a < 1 / 10 ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ X : Finset Point, X.Nonempty →
      separated α X → ∃ u : Point → Point → Point,
        (∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) C X x (u x)) ∧
        shellBalance α L C X E c u ∧
        ∀ V : ℝ → ℝ, admissible κ α V →
          ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
            (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then
              |bondError V E c (u x) x v| else 0) ≤ C * α ^ ((1 : ℝ) / 4) * strain α X

/-- Joint ball-limit and periodic targets under a common smallness threshold. -/
def limitClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a : ℝ, 0 < a ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ballClaim V ∧ periodicClaim V

end Fcc
