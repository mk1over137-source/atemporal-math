module

public import FccClaim
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Quantified targets for P03–04, P07–08 and P34–39. All energies indexed by a root
count ordered pairs. The total energy and the strain already contain the factor one half. -/

@[expose] public section

open Filter
open scoped Classical Topology

noncomputable section

namespace Fcc

/-- P03, including the endpoint shared by both intervals. -/
def tailClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 / 10 →
    ∀ V : ℝ → ℝ, admissible κ α V →
      Tendsto (deriv V) atTop (𝓝 0) ∧
      (∀ r : ℝ, Real.sqrt (7 / 2) ≤ r →
        |deriv V r| ≤ α * (r ^ 9)⁻¹ / 9 ∧ |V r| ≤ α * (r ^ 8)⁻¹ / 72) ∧
      (∀ r ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)),
        |V r| + |deriv V r| ≤ C * α ^ ((1 : ℝ) / 4)) ∧
      V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ≤ C * α ^ ((1 : ℝ) / 4)

def spaced (Y : Set Point) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 9 / 10 ≤ dist x y

/-- P04 for arbitrary sets, including infinite packings. -/
def packingClaim : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ Y : Set Point, spaced Y → ∀ z : Point, ∀ t : ℝ, 0 ≤ t →
    (Y ∩ Metric.closedBall z t).Finite ∧
    ((Y ∩ Metric.closedBall z t).ncard : ℝ) ≤ C * (1 + t) ^ 3) ∧
  ∀ γ : ℝ, 3 < γ → ∃ C : ℝ, 0 < C ∧ ∀ Y : Set Point, spaced Y →
    ∀ z : Point, ∀ T : ℝ, 1 ≤ T →
      let f := fun x : {x : Point // x ∈ Y ∧ T ≤ dist x z} => dist x.val z ^ (-γ)
      Summable f ∧ (∑' x, f x) ≤ C * T ^ (3 - γ)

def shellCountClaim : Prop :=
  (∀ v ∈ lattice, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ)) ∧
  (∀ r : ℝ, {v ∈ lattice | ‖v‖ = r}.Finite) ∧
  {v ∈ lattice | ‖v‖ = 1}.ncard = 12 ∧
  {v ∈ lattice | ‖v‖ = Real.sqrt 2}.ncard = 6 ∧
  {v ∈ lattice | ‖v‖ = Real.sqrt 3}.ncard = 24

/-- A common summable majorant gives the uniform convergence in P04. -/
def latticeSumClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ (C : ℝ) (g : Vec → ℝ), 0 < C ∧ Summable g ∧
    ∀ α : ℝ, 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
      Summable (fun v : Vec => V ‖v.val‖) ∧
      (∀ v : Vec, ‖v.val‖ * |V ‖v.val‖| ≤ g v) ∧
      |bulk V + 6| ≤ C * α ^ ((1 : ℝ) / 4) ∧
      |deriv V 1| ≤ C * α ^ ((1 : ℝ) / 4)

def coreDegree (α : ℝ) (X : Finset Point) (x : Point) : ℕ :=
  (X.filter fun y => y ≠ x ∧ dist x y ≤ 1 - α).card

/-- P07. Each maximal-degree deletion pays its own cost. The total estimate
also records the surviving population, including the singleton case. -/
def pruningClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      bulk V < 0 ∧ ∀ X : Finset Point, X.Nonempty →
        (∀ x ∈ X, 1 ≤ coreDegree α X x →
          (∀ y ∈ X, coreDegree α X y ≤ coreDegree α X x) →
          let k : ℝ := coreDegree α X x
          1 / (2 * α) ≤ k / α - C * (k + 1) ∧
          k / α - C * (k + 1) ≤ energy V X - energy V (X.erase x)) ∧
        ∃ Y ⊆ X, Y.Nonempty ∧ separated α Y ∧
          energy V Y - Y.card * bulk V + ((X.card : ℝ) - Y.card) / (2 * α) ≤
            energy V X - X.card * bulk V

/-- P08 without exposure, so P38 can use the degree bound on an enlarged set. -/
def degreeClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, separated α X →
      (∀ x ∈ X, (contacts α X x).card ≤ 12 ∧
        ∀ y ∈ contacts α X x, |dist x y - 1| ≤ α) ∧
      ((deficient α X).card : ℝ) ≤ missing α X

/-- P34. At a deep root we charge *all* actual partners above the distortion
threshold. This dominates the cost of the omitted partners in any covering chart. -/
def tailCost (V : ℝ → ℝ) (X : Finset Point) (x : Point) (δ R : ℝ) : ℝ :=
  let q := Real.sqrt (7 / 2)
  let far := fun y => if R < 2 then q < dist x y else (1 - δ) * R ≤ dist x y
  (∑ y ∈ X.filter far, |V (dist x y)|) +
    ∑' v : Vec, if (if R < 2 then q else R) < ‖v.val‖ then |V ‖v.val‖| else 0

def omittedClaim : Prop :=
  ∀ κ D : ℝ, 0 < κ → 0 < D → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ L : ℝ, 16 < L → ∀ X : Finset Point, X.Nonempty → separated α X →
        let R := chartRadius α L X
        let cost := fun x => tailCost V X x (D * α) (R x)
        (∀ x ∈ X, 2 ≤ R x → Real.sqrt (7 / 2) < (1 - D * α) * R x ∧
          cost x ≤ C * α * (R x ^ 5)⁻¹) ∧
        (∑ x ∈ X, cost x) ≤ C * α * (bad α L X).card

def middleDifference (V : ℝ → ℝ) (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  let q := Real.sqrt (7 / 2)
  (∑ y ∈ X.filter (fun y => 1 + α < dist x y ∧ dist x y ≤ q), V (dist x y)) -
    ∑' v : Vec, if 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ q then V ‖v.val‖ else 0

/-- P35 and the first inequality in P37, with one geometric radius in both bounds. -/
def assemblyClaim : Prop :=
  ∃ L : ℝ, 16 < L ∧ ∀ κ : ℝ, 0 < κ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ X : Finset Point, X.Nonempty → separated α X →
        let b : ℝ := (bad α L X).card
        let gain := 2 * Real.sqrt α * hexCount α L X
        gain - C * α ^ ((1 : ℝ) / 4) * missing α X - C * α ^ ((5 : ℝ) / 4) * b ≤
          (∑ x ∈ collar α L X, middleDifference V α X x) ∧
        missing α X + 2 * κ * strain α X + gain -
            C * α ^ ((1 : ℝ) / 4) * (missing α X + strain α X) - C * α * b ≤
          2 * (energy V X - X.card * bulk V)

/-- P36, with the shell coefficient sum expanded into a sum over individual vectors.
Both contact sums are ordered. -/
def cancellationClaim : Prop :=
  ∀ κ α : ℝ, 0 < κ → 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
    HasSum (fun v : Vec => if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      (-2 * deriv V 1) ∧
    ∀ X : Finset Point, separated α X →
      missing α X + deriv V 1 * (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1)) +
          2 * κ * strain α X ≤
        12 * (X.card : ℝ) + (∑ x ∈ X, ∑ y ∈ contacts α X x, V (dist x y))

def ballUnion (X : Finset Point) : Set Point := ⋃ x ∈ X, Metric.closedBall x 1

/-- P38. Exposure is separate from the quantitative surface estimate. -/
def exposureClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      (∀ y ∈ frontier (ballUnion X), (∃ x ∈ X, dist x y = 1) ∧
        ∀ x ∈ X, 1 ≤ dist x y ∧ (dist x y = 1 → x ∈ deficient α X)) ∧
      (deficient α X).Nonempty

/-- Mathlib uses the square of the covering diameter. Multiply by π/4 for the
Euclidean area convention of P38, with explicit finiteness before taking real values. -/
def areaClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      let Ω := ballUnion X
      let H := MeasureTheory.Measure.hausdorffMeasure 2 (frontier Ω)
      let vol := MeasureTheory.volume Ω
      let area := Real.pi / 4 * H.toReal
      let iso := (36 * Real.pi) ^ ((1 : ℝ) / 3) * vol.toReal ^ ((2 : ℝ) / 3)
      H ≠ ⊤ ∧ vol ≠ ⊤ ∧ area ≤ 4 * Real.pi * (deficient α X).card ∧ iso ≤ area ∧
        4 * Real.pi * ((1 - α) / 2) ^ 2 * (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤ iso

def surfaceClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      (1 - α) ^ 2 * (X.card : ℝ) ^ ((2 : ℝ) / 3) / 4 ≤ ((deficient α X).card : ℝ) ∧
      ((deficient α X).card : ℝ) ≤ missing α X

def lowerClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ X : Finset Point, X.Nonempty →
        c * (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤ energy V X - X.card * bulk V

/-- P39 in the basis from P18. -/
def basisBox (n : ℕ) : Finset Point :=
  (Finset.univ : Finset (Fin 3 → Fin n)).image fun i =>
    (Real.sqrt 2)⁻¹ • grid ![(i 0).val + ((i 1).val : ℤ),
      (i 0).val + ((i 2).val : ℤ), (i 1).val + ((i 2).val : ℤ)]

def boxLossClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (basisBox n).card = n ^ 3 ∧ (basisBox n : Set Point) ⊆ lattice ∧
    ∀ v ∈ lattice, (((basisBox n).filter fun x => x + v ∉ basisBox n).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.sqrt 6 * ‖v‖

def upperClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧
    ∀ α : ℝ, 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ n : ℕ, 1 ≤ n →
        |energy V (basisBox n) - (n : ℝ) ^ 3 * bulk V| ≤ C * (n : ℝ) ^ 2 ∧
        ∀ N : ℕ, n ^ 3 ≤ N → N < (n + 1) ^ 3 →
          ∃ X : Finset Point, basisBox n ⊆ X ∧ X ⊆ basisBox (n + 1) ∧ X.card = N ∧
            |energy V X - N * bulk V| ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)

end Fcc
