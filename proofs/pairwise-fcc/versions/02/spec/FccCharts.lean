module

public import FccSpec
public import FccBond
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Geometry targets for P09–P14, P16–P23 and P27–P29. These are specifications.
The rooted layers and cell estimates use Goel §§2 and 4.1. The octahedral
interpolation follows Flatley–Theil Definition 3.10.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

noncomputable section

namespace Fcc

abbrev OrthogonalMap := Point ≃ₗᵢ[ℝ] Point

def isRotation (R : OrthogonalMap) : Prop :=
  LinearMap.det R.toLinearEquiv.toLinearMap = 1

def star (P : Set Point) (z : Point) : Set Point := {w ∈ P | dist w z = 1}

def stacking (σ : ℤ → Fin 3) : Prop := σ 0 = 0 ∧ ∀ i, σ i ≠ σ (i + 1)

def layerPoint (σ : ℤ → Fin 3) (k i j : ℤ) : Point :=
  let t : ℝ := (σ k).val / 3
  WithLp.toLp 2 ![(i : ℝ) + t + ((j : ℝ) + t) / 2,
    ((j : ℝ) + t) * Real.sqrt 3 / 2, (k : ℝ) * Real.sqrt (2 / 3)]

def barlow (σ : ℤ → Fin 3) : Set Point := {z | ∃ k i j, z = layerPoint σ k i j}

def layerH (σ : ℤ → Fin 3) (k : ℤ) : ℕ :=
  if σ (k - 1) = σ (k + 1) then 1 else 0

def layerCount (σ : ℤ → Fin 3) (a : ℕ) (s : ℝ) : ℕ :=
  {z : Point | (∃ k i j : ℤ, k.natAbs = a ∧ z = layerPoint σ k i j) ∧ ‖z‖ ^ 2 = s}.ncard

def shellTable (σ : ℤ → Fin 3) : Prop :=
  let m := layerH σ (-1) + layerH σ 1
  let row := fun a => (layerCount σ a 2, layerCount σ a (8 / 3), layerCount σ a 3)
  row 0 = (0, 0, 6) ∧ row 1 = (6, 0, 12) ∧ row 2 = (0, m, 6 - 3 * m) ∧
    ∀ z ∈ barlow σ, 1 < ‖z‖ →
      ‖z‖ ^ 2 = 2 ∨ ‖z‖ ^ 2 = 8 / 3 ∨ ‖z‖ ^ 2 = 3 ∨ 11 / 3 ≤ ‖z‖ ^ 2

def layerShellClaim : Prop :=
  ∀ σ : ℤ → Fin 3, stacking σ → shellTable σ

/-- The function outside P carries no geometric information. -/
def fixedPatch (α ε C : ℝ) (X : Finset Point) (x : Point) : Prop :=
  ∃ (σ : ℤ → Fin 3) (P : Finset Point) (u : Point → Point) (A R : OrthogonalMap),
    stacking σ ∧ shellTable σ ∧ u 0 = x ∧ Set.InjOn u P ∧
    barlow σ ∩ Metric.closedBall 0 12 ⊆ P ∧
    (P : Set Point) ⊆ barlow σ ∩ Metric.closedBall 0 13 ∧
    (X : Set Point) ∩ Metric.closedBall x 12 ⊆ u '' P ∧
    u '' P ⊆ (X : Set Point) ∩ Metric.closedBall x 13 ∧
    (∀ z ∈ P, dist (u z) (x + A z) ≤ ε) ∧
    (∀ z ∈ P, ‖z‖ ≤ 9 → Set.BijOn u (star (barlow σ) z) (contacts α X (u z))) ∧
    (∀ z ∈ P, ‖z‖ ≤ 5 → dist (u z) (x + R z) ≤ C * α) ∧
    (∀ k i j, ‖layerPoint σ k i j‖ ≤ 1 →
      hexType α X (u (layerPoint σ k i j)) = layerH σ k) ∧
    Set.BijOn u {z ∈ barlow σ | 1 < ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (7 / 2)}
      {y ∈ (X : Set Point) | 1 + α < dist y x ∧ dist y x ≤ Real.sqrt (7 / 2)}

def patchClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
    (∀ x ∈ good α L X, fixedPatch α ε C X x) ∧
    ((bad α L X).card : ℝ) = (X \ good α L X).card + hexCount α L X ∧
    ((X \ good α L X).card : ℝ) ≤ C * (deficient α X).card ∧
    ((deficient α X).card : ℝ) ≤ missing α X

def unitClique (P : Finset Point) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → dist i j = 1

def unitCell (P : Finset Point) : Prop :=
  (P.card = 4 ∧ unitClique P) ∨
  (P.card = 6 ∧ ∀ i ∈ P, ∃ j ∈ P, dist i j = Real.sqrt 2 ∧
    ∀ k ∈ P, k ≠ i → k ≠ j → dist i k = 1)

def cellClaim : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : Finset Point, unitCell P →
    (∀ w : Point → Point,
      (∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → inner ℝ (j - i) (w j - w i) = 0) →
      ∃ (b : Point) (A : Point →ₗ[ℝ] Point), (∀ z, inner ℝ z (A z) = 0) ∧
        ∀ z ∈ P, w z = b + A z) ∧
    (∀ (u : Point → Point) (d : ℝ), 0 ≤ d →
      (∀ z ∈ P, dist (u z) z ≤ ε) →
      (∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → |dist (u i) (u j) - 1| ≤ d) →
      ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
        ∀ z ∈ P, dist (u z) (b + R z) ≤ C * d)

abbrev FramedSite := Point × OrthogonalMap

def orbit (A : OrthogonalMap) : Set OrthogonalMap :=
  {R | ∃ g : OrthogonalMap, isRotation g ∧ g '' lattice = lattice ∧ R = g.trans A}

def frameGap (R S : OrthogonalMap) : ℝ :=
  ‖R.toContinuousLinearEquiv.toContinuousLinearMap - S.toContinuousLinearEquiv.toContinuousLinearMap‖

def frameSystem (α C : ℝ) (X G : Finset Point) (A : Point → OrthogonalMap)
    (step : FramedSite → Point → FramedSite) : Prop :=
  ∀ x ∈ G, isRotation (A x) ∧ ∀ R ∈ orbit (A x),
    Set.BijOn (fun v => (step (x, R) v).1) (star lattice 0) (contacts α X x) ∧
    ∀ v ∈ star lattice 0,
      let p := step (x, R) v
      dist p.1 (x + R v) ≤ C * α ∧
      (p.1 ∈ G → p.2 ∈ orbit (A p.1) ∧ frameGap R p.2 ≤ C * α ∧
        ∀ S ∈ orbit (A p.1), frameGap R S ≤ C * α → S = p.2)

def transportClaim : Prop :=
  ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧ C * a < 1 / 10 ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      let G := X \ bad α L X
      ∃ A step, frameSystem α C X G A step ∧
        ∀ x ∈ G, ∀ R ∈ orbit (A x), ∀ T : ℝ, 10 ≤ T →
        (∀ y ∈ bad α L X, 100 * T ≤ dist x y) →
        ∀ p q : List Point, (∀ z ∈ p, z ∈ star lattice 0) → (∀ z ∈ q, z ∈ star lattice 0) →
        p.length ≤ ⌈20 * T⌉₊ → q.length ≤ ⌈20 * T⌉₊ → p.sum = q.sum →
          p.foldl step (x, R) = q.foldl step (x, R)

def latticePatch (T : ℝ) : Set Point := lattice ∩ Metric.ball 0 T

def innerSite (T : ℝ) (z : Point) : Prop :=
  z ∈ latticePatch T ∧ star lattice z ⊆ latticePatch T

def affinePiece (u : Point → Point) (P : Finset Point) : Prop :=
  ∃ (A : Point →ₗ[ℝ] Point) (b : Point), ∀ z ∈ convexHull ℝ (P : Set Point), u z = b + A z

def interpolates (u : Point → Point) (P : Finset Point) : Prop :=
  (P.card = 4 → affinePiece u P) ∧
    (P.card = 6 →
      let c := (6 : ℝ)⁻¹ • ∑ z ∈ P, z
      u c = (6 : ℝ)⁻¹ • ∑ z ∈ P, u z ∧
      ∀ F : Finset Point, F ⊆ P → F.card = 3 → unitClique F → affinePiece u (insert c F))

def construction (α T C : ℝ) (X : Finset Point) (u : Point → Point) : Prop :=
  let P := latticePatch (6 * T + 2)
  Set.MapsTo u P X ∧
  (∀ z ∈ P, ∀ w ∈ star lattice z ∩ P, u w ∈ contacts α X (u z)) ∧
  ContinuousOn u (Metric.ball 0 (6 * T)) ∧
  (∀ z ∈ Metric.ball (0 : Point) (6 * T), ∃ F : Finset Point,
    unitCell F ∧ (F : Set Point) ⊆ P ∧ z ∈ convexHull ℝ (F : Set Point)) ∧
  (∀ F : Finset Point, unitCell F → (F : Set Point) ⊆ P →
    interpolates u F ∧ ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
      ∀ z ∈ F, dist (u z) (b + R z) ≤ C * α) ∧
  (∀ᵐ z ∂volume.restrict (Metric.ball (0 : Point) (6 * T)),
    DifferentiableAt ℝ u z ∧ ∃ R : OrthogonalMap, isRotation R ∧
      ‖fderiv ℝ u z - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ C * α)

def ballEstimates (α T C : ℝ) (u : Point → Point) : Prop :=
  ∀ (a : Point) (t : ℝ), 0 < t → Metric.ball a t ⊆ Metric.ball 0 (6 * T) →
    let μ := volume.restrict (Metric.ball a t)
    let m := average μ u
    Integrable u μ ∧ dist (u a) m ≤ C * α * t ∧ ∃ R : OrthogonalMap, isRotation R ∧
      let err := fun z => ‖u z - m - R (z - a)‖ ^ 2
      Integrable err μ ∧ average μ err ≤ (C * α * t) ^ 2

def chart (α T C : ℝ) (X : Finset Point) (x : Point) (u : Point → Point) : Prop :=
  u 0 = x ∧ construction α T C X u ∧ ballEstimates α T C u ∧
  Set.InjOn u (Metric.ball 0 T) ∧
  (∀ z ∈ Metric.ball (0 : Point) T, ∀ w ∈ Metric.ball (0 : Point) T,
    |dist (u z) (u w) - dist z w| ≤ C * α * dist z w) ∧
  (∀ z, innerSite T z → Set.BijOn u (star lattice z) (contacts α X (u z))) ∧
  (X : Set Point) ∩ Metric.closedBall x (T / 4) ⊆ u '' latticePatch T

def chartClaim : Prop :=
  ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧ C * a < 1 / 10 ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
    ∀ x ∈ X, ∀ T : ℝ, 10 ≤ T →
    (∀ y ∈ bad α L X, 100 * T ≤ dist y x) →
    ∃ u, chart α T C X x u

def matchesStars (u w : Point → Point) (p q : Point) (R : OrthogonalMap) : Prop :=
  R '' lattice = lattice ∧ ∀ z ∈ star lattice p, u z = w (q + R (z - p))

def overlapClaim : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (α T U C : ℝ), 0 < α → 0 < C → C * α < a →
    ∀ (X : Finset Point) (x y : Point) (u w : Point → Point),
    chart α T C X x u → chart α U C X y w →
    ∀ p q, innerSite T p → innerSite U q → u p = w q →
    (∃! R, matchesStars u w p q R) ∧
      ∀ R, matchesStars u w p q R → ∀ s ∈ star lattice p, innerSite T s →
        innerSite U (q + R (s - p)) → matchesStars u w s (q + R (s - p)) R

def centreClaim : Prop :=
  ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧ C * a < 1 / 10 ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, X.Nonempty → separated α X →
      (bad α L X).Nonempty ∧ ((collar α L X).card : ℝ) ≤ C * (bad α L X).card ∧
      ∃ u : Point → Point → Point, ∀ x ∈ X, 2 ≤ chartRadius α L X x →
        chart α (40 * chartRadius α L X x) C X x (u x) ∧
        hexType α X x = 0 ∧ ∀ y ∈ contacts α X x, hexType α X y = 0

def edgeLength (u : Point → Point) (e : Edge) : ℝ :=
  Metric.diam (u '' {z | z ∈ e})

def localStrain (α r : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  strain α (X.filter fun y => dist y x ≤ 8 * r)

def alignedBounds (C Q : ℝ) (u : Point → Point) (v : Point) (E : Finset Edge) : Prop :=
  ∃ R : OrthogonalMap, isRotation R ∧
    let W := fun z => R.symm (u z) - z
    let D := fun z => ‖fderiv ℝ u z - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2
    IntegrableOn D (Metric.ball 0 (4 * ‖v‖)) ∧
    (∫ z in Metric.ball 0 (4 * ‖v‖), D z) ≤ C * Q ∧
    dist (W v) (W 0) ^ 2 ≤ C * ‖v‖ * Q ∧ (∑ e ∈ E, edgeLength W e ^ 2) ≤ C * Q

def lengthClaim : Prop :=
  ∀ (v z : Point), v ≠ 0 →
    let d := ‖v + z‖ - ‖v‖
    let err := d - inner ℝ v z / ‖v‖
    err = (‖z‖ ^ 2 - d ^ 2) / (2 * ‖v‖) ∧ err ∈ Set.Icc 0 (‖z‖ ^ 2 / (2 * ‖v‖))

def bondStrainClaim : Prop :=
  ∀ B : ℝ, 0 < B → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (α T : ℝ), 0 < α → α < a → ∀ (X : Finset Point) (x : Point) (u : Point → Point),
    separated α X → chart α T B X x u → ∀ v ∈ lattice, 1 < ‖v‖ → 40 * ‖v‖ ≤ T →
    ∀ (E : Finset Edge) (c : Edge → ℝ), represents v E c →
    (∀ e ∈ E, unitBond e ∧ nearSegment v e ∧ |c e| ≤ B) →
      let Q := localStrain α ‖v‖ X x
      let d := dist (u v) x - ‖v‖
      alignedBounds C Q u v E ∧
      |d - ∑ e ∈ E, c e * (edgeLength u e - 1)| ≤ C * Q ∧ d ^ 2 ≤ C * ‖v‖ * Q

end Fcc
