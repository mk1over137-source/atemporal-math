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

/-- P03 asks for decay of V and its derivative at infinity, uniform middle interval bounds and
an upper bound on the shell gap. -/
def tailClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 / 10 →
    ∀ V : ℝ → ℝ, admissible κ α V →
      Tendsto (deriv V) atTop (𝓝 0) ∧
      (∀ r : ℝ, Real.sqrt (7 / 2) ≤ r →
        |deriv V r| ≤ α * (r ^ 9)⁻¹ / 9 ∧ |V r| ≤ α * (r ^ 8)⁻¹ / 72) ∧
      (∀ r ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)),
        |V r| + |deriv V r| ≤ C * α ^ ((1 : ℝ) / 4)) ∧
      V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ≤ C * α ^ ((1 : ℝ) / 4)

/-- Distinct points of a possibly infinite set are at least 9/10 apart. -/
def spaced (Y : Set Point) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 9 / 10 ≤ dist x y

/-- P04 asks for cubic bounds on closed ball counts and summable inverse power tails of order
T^(3−γ) for γ > 3. -/
def packingClaim : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ Y : Set Point, spaced Y → ∀ z : Point, ∀ t : ℝ, 0 ≤ t →
    (Y ∩ Metric.closedBall z t).Finite ∧
    ((Y ∩ Metric.closedBall z t).ncard : ℝ) ≤ C * (1 + t) ^ 3) ∧
  ∀ γ : ℝ, 3 < γ → ∃ C : ℝ, 0 < C ∧ ∀ Y : Set Point, spaced Y →
    ∀ z : Point, ∀ T : ℝ, 1 ≤ T →
      let f := fun x : {x : Point // x ∈ Y ∧ T ≤ dist x z} => dist x.val z ^ (-γ)
      Summable f ∧ (∑' x, f x) ≤ C * T ^ (3 - γ)

/-- P04 asks for integral squared lattice lengths, finite shells and counts 12, 6 and 24 at
radii 1, √2 and √3. -/
def shellCountClaim : Prop :=
  (∀ v ∈ lattice, ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ)) ∧
  (∀ r : ℝ, {v ∈ lattice | ‖v‖ = r}.Finite) ∧
  {v ∈ lattice | ‖v‖ = 1}.ncard = 12 ∧
  {v ∈ lattice | ‖v‖ = Real.sqrt 2}.ncard = 6 ∧
  {v ∈ lattice | ‖v‖ = Real.sqrt 3}.ncard = 24

/-- P04 asks for lattice summability, a common summable first moment majorant and bounds of
order α^(1/4) on the bulk error and contact slope. -/
def latticeSumClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ (C : ℝ) (g : Vec → ℝ), 0 < C ∧ Summable g ∧
    ∀ α : ℝ, 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
      Summable (fun v : Vec => V ‖v.val‖) ∧
      (∀ v : Vec, ‖v.val‖ * |V ‖v.val‖| ≤ g v) ∧
      |bulk V + 6| ≤ C * α ^ ((1 : ℝ) / 4) ∧
      |deriv V 1| ≤ C * α ^ ((1 : ℝ) / 4)

/-- The number of other sites at distance at most 1 − α from the given point. -/
def coreDegree (α : ℝ) (X : Finset Point) (x : Point) : ℕ :=
  (X.filter fun y => y ≠ x ∧ dist x y ≤ 1 - α).card

/-- P07 asks for negative bulk energy, a drop of at least 1/(2α) per maximal positive degree
deletion and a nonempty separated remainder with the accumulated excess bound. -/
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

/-- P08 asks for at most twelve contacts per site, contact length errors at most α and a
deficiency count bounded by the total missing contacts. -/
def degreeClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, separated α X →
      (∀ x ∈ X, (contacts α X x).card ≤ 12 ∧
        ∀ y ∈ contacts α X x, |dist x y - 1| ≤ α) ∧
      ((deficient α X).card : ℝ) ≤ missing α X

/-- The absolute outgoing cost beyond √(7/2) for R < 2. Otherwise count all actual distances at
least (1 − δ)R and ideal lengths greater than R. -/
def tailCost (V : ℝ → ℝ) (X : Finset Point) (x : Point) (δ R : ℝ) : ℝ :=
  let q := Real.sqrt (7 / 2)
  let far := fun y => if R < 2 then q < dist x y else (1 - δ) * R ≤ dist x y
  (∑ y ∈ X.filter far, |V (dist x y)|) +
    ∑' v : Vec, if (if R < 2 then q else R) < ‖v.val‖ then |V ‖v.val‖| else 0

/-- P34 asks for a tail cost of order α/R⁵ at each deep site and a total bounded by a constant
times α times the number of bad sites. -/
def omittedClaim : Prop :=
  ∀ κ D : ℝ, 0 < κ → 0 < D → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ L : ℝ, 16 < L → ∀ X : Finset Point, X.Nonempty → separated α X →
        let R := chartRadius α L X
        let cost := fun x => tailCost V X x (D * α) (R x)
        (∀ x ∈ X, 2 ≤ R x → Real.sqrt (7 / 2) < (1 - D * α) * R x ∧
          cost x ≤ C * α * (R x ^ 5)⁻¹) ∧
        (∑ x ∈ X, cost x) ≤ C * α * (bad α L X).card

/-- Actual outgoing noncontact energy minus its lattice counterpart through radius √(7/2), with
lower cutoffs 1 + α and 1 excluded. -/
def middleDifference (V : ℝ → ℝ) (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  let q := Real.sqrt (7 / 2)
  (∑ y ∈ X.filter (fun y => 1 + α < dist x y ∧ dist x y ≤ q), V (dist x y)) -
    ∑' v : Vec, if 1 < ‖v.val‖ ∧ ‖v.val‖ ≤ q then V ‖v.val‖ else 0

/-- P35 and P37 ask for lower bounds on the collar energy difference and twice the total excess
using a single geometric radius. -/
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

/-- P36 asks for the nonunit lattice slope sum with weight r/6 to equal −2V′(1) and for the
quadratic lower bound on ordered contact energy. -/
def cancellationClaim : Prop :=
  ∀ κ α : ℝ, 0 < κ → 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
    HasSum (fun v : Vec => if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      (-2 * deriv V 1) ∧
    ∀ X : Finset Point, separated α X →
      missing α X + deriv V 1 * (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1)) +
          2 * κ * strain α X ≤
        12 * (X.card : ℝ) + (∑ x ∈ X, ∑ y ∈ contacts α X x, V (dist x y))

/-- The union of the closed unit balls centred at the sites of the finite configuration. -/
def ballUnion (X : Finset Point) : Set Point := ⋃ x ∈ X, Metric.closedBall x 1

/-- P38 asks that boundary points have nearest sites at distance one, all such sites be
deficient and the deficient set be nonempty. -/
def exposureClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      (∀ y ∈ frontier (ballUnion X), (∃ x ∈ X, dist x y = 1) ∧
        ∀ x ∈ X, 1 ≤ dist x y ∧ (dist x y = 1 → x ∈ deficient α X)) ∧
      (deficient α X).Nonempty

/-- P38 asks for finite volume and boundary measure, the isoperimetric lower bound and an area
bound from deficient sites. The factor π/4 converts squared diameters to Euclidean area. -/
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

/-- P38 asks for at least (1 − α)² N^(2/3)/4 deficient sites, with their count bounded by the
total missing contacts. -/
def surfaceClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∀ X : Finset Point, X.Nonempty → separated α X →
      (1 - α) ^ 2 * (X.card : ℝ) ^ ((2 : ℝ) / 3) / 4 ≤ ((deficient α X).card : ℝ) ∧
      ((deficient α X).card : ℝ) ≤ missing α X

/-- P38 asks for a uniform positive lower bound of order N^(2/3) on the energy excess of every
nonempty finite configuration. -/
def lowerClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ X : Finset Point, X.Nonempty →
        c * (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤ energy V X - X.card * bulk V

/-- The FCC box with integer coordinates from 0 through n − 1 in the basis of P18. -/
def basisBox (n : ℕ) : Finset Point :=
  (Finset.univ : Finset (Fin 3 → Fin n)).image fun i =>
    (Real.sqrt 2)⁻¹ • grid ![(i 0).val + ((i 1).val : ℤ),
      (i 0).val + ((i 2).val : ℤ), (i 1).val + ((i 2).val : ℤ)]

/-- P39 asks for n³ lattice sites in the box and at most n²√6 times the displacement length in
lost outgoing partners. -/
def boxLossClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (basisBox n).card = n ^ 3 ∧ (basisBox n : Set Point) ⊆ lattice ∧
    ∀ v ∈ lattice, (((basisBox n).filter fun x => x + v ∉ basisBox n).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.sqrt 6 * ‖v‖

/-- P39 asks for absolute excess of order n² on basis boxes and order N^(2/3) on suitable N-site
fillings between consecutive boxes. -/
def upperClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧
    ∀ α : ℝ, 0 < α → α < 1 / 10 → ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ n : ℕ, 1 ≤ n →
        |energy V (basisBox n) - (n : ℝ) ^ 3 * bulk V| ≤ C * (n : ℝ) ^ 2 ∧
        ∀ N : ℕ, n ^ 3 ≤ N → N < (n + 1) ^ 3 →
          ∃ X : Finset Point, basisBox n ⊆ X ∧ X ⊆ basisBox (n + 1) ∧ X.card = N ∧
            |energy V X - N * bulk V| ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)

end Fcc
