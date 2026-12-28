module

public import FccRingCompletion
public import FccRingAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
noncomputable section
open Real
namespace Fcc.Goel.Ring

/-- Contact frame with normal of length √3/2. -/
structure Axes (v u n : E3) : Prop where
  /-- Unit central direction. -/
  vv : inner ℝ v v = 1
  /-- Unit starting contact. -/
  uu : inner ℝ u u = 1
  /-- Mutual contact. -/
  vu : inner ℝ v u = 1/2
  /-- Normal perpendicular to the central direction. -/
  vn : inner ℝ v n = 0
  /-- Normal perpendicular to the starting contact. -/
  un : inner ℝ u n = 0
  /-- Squared radius of the projected circle. -/
  nn : inner ℝ n n = 3/4

/-- A point of the contact circle based at the chosen contact. -/
def turn (v u n : E3) (t : ℝ) : E3 :=
  cos t • u + ((1 - cos t)/2) • v + sin t • n

/-- Tangent direction with length equal to the projected radius. -/
def turnN (v u n : E3) (t : ℝ) : E3 :=
  cos t • n - sin t • (u - (1/2 : ℝ) • v)

/-- Contacts of a given vector within the shell. -/
def link (S : Set E3) (v : E3) := {w ∈ S | inner ℝ w v = 1/2}

/-- The four hypotheses of the local classification. -/
structure Shell (S : Set E3) : Prop where
  /-- The shell consists of twelve vectors. -/
  card : S.ncard = 12
  /-- Each shell vector has norm one. -/
  unit : ∀ v ∈ S, ‖v‖ = 1
  /-- The contact value and the strict gap for noncontacts. -/
  sep : S.Pairwise fun v w => inner ℝ v w = 1/2 ∨ inner ℝ v w < 1/8
  /-- Every shell vector has at least four contacts. -/
  many : ∀ v ∈ S, 4 ≤ (link S v).ncard

/-- An empty arc of length less than a half turn with both endpoints present. -/
structure Arc (S : Set E3) (v u n : E3) (x : ℝ) : Prop where
  /-- The central vector is in the shell. -/
  mem : v ∈ S
  /-- The initial contact belongs to the link. -/
  start : u ∈ link S v
  /-- The defining frame equations. -/
  axes : Axes v u n
  /-- Positive angular length. -/
  pos : 0 < x
  /-- Shorter than a half turn. -/
  small : x < π
  /-- The endpoint belongs to the link. -/
  last : turn v u n x ∈ link S v
  /-- No other member of the link lies strictly inside. -/
  empty : ∀ t, 0 < t → t < x → turn v u n t ∉ link S v

/-- Four successive gaps of a based contact circle. -/
structure ListFour (S : Set E3) (v u n : E3) (a b c d : ℝ) : Prop where
  /-- The gaps add to a full turn. -/
  total : a + b + c + d = 2 * π
  /-- Empty arc from the base contact. -/
  first : Arc S v u n a
  /-- Empty arc starting at the second contact. -/
  second : Arc S v (turn v u n a) (turnN v u n a) b
  /-- Empty arc starting at the third contact. -/
  third : Arc S v (turn v u n (a+b)) (turnN v u n (a+b)) c
  /-- Empty arc ending at the starting point. -/
  fourth : Arc S v (turn v u n (a+b+c)) (turnN v u n (a+b+c)) d
  /-- Every contact is one of these four starting points. -/
  covers : ∀ p ∈ link S v, p = u ∨ p = turn v u n a ∨ p = turn v u n (a+b) ∨
    p = turn v u n (a+b+c)

end Fcc.Goel.Ring

