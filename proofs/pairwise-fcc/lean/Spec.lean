-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import BitGrid
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

-- Credit: @bigdog69-lab
namespace RingsCheck

/-- Lower bound for one angle doubling. -/
def step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656

/-- Initial estimate at the reduced scale. -/
def start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)

/-- Ten doublings with an allowance for rounding. -/
def bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592

/-- Radial and angular compatibility inequality. -/
def allowed (x y c : ℕ) : Prop :=
  281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
    281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)

/-- Four corner tests for an angular bound. -/
def certify (l r s t k : ℕ) : Prop :=
  k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
    (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))

/-- Cyclic reindexing. -/
def roll {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩

/-- Nondecreasing longitude condition. -/
def ordered {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Monotone a ∧ ∀ i, a i ≤ 131072

/-- Certified angular inequalities for distinct indices. -/
def directed {n : ℕ} (x b : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)

/-- Radial, quota, symmetry and angle conditions. -/
def root {n : ℕ} (cap quota : ℕ) (score : (Fin n → ℕ) → ℕ) (x b : Fin n → ℕ) : Prop :=
  (∀ i, x i < cap) ∧ (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ quota ∧
  (∀ p : Fin n, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) ∧
  ordered b ∧ directed x b

/-- Radial label at the chosen threshold. -/
def label (threshold p : ℕ) : ℕ :=
  if p < 274 then 0 else if p < 740 then 1 else if p < threshold then 2 else 3

/-- Base-four encoding of the labels. -/
def score {n : ℕ} (threshold : ℕ) (x : Fin n → ℕ) : ℕ :=
  (List.ofFn (fun i => label threshold (x i))).foldl (fun b c => 4*b+c) 0

/-- Cutoff, quota, label threshold and prefix range. -/
structure Config where
  /-- Radial cutoff. -/
  cap : ℕ
  /-- Maximum permitted count. -/
  quota : ℕ
  /-- Threshold for the last label. -/
  threshold : ℕ
  /-- Inclusive start of the prefix range. -/
  lower : ℕ
  /-- Exclusive end of the prefix range. -/
  upper : ℕ

/-- Leading four score digits. -/
def value {n : ℕ} (C : Config) (x : Fin n → ℕ) : ℕ :=
  score C.threshold x / 4^(n-4)

/-- Admissible configuration in a prefix range. -/
def candidate {n : ℕ} (C : Config) (x b : Fin n → ℕ) : Prop :=
  root C.cap C.quota (score C.threshold) x b ∧
  C.lower ≤ value C x ∧ (C.upper < 256 → value C x < C.upper)

/-- Packed radial endpoints, child indices and angular bounds. -/
structure Table where
  /-- Number of intervals. -/
  width : ℕ
  /-- Packed lower endpoints. -/
  starts : ℕ
  /-- Packed upper endpoints. -/
  stops : ℕ
  /-- Packed child identifiers. -/
  children : ℕ
  /-- Packed angular bounds. -/
  gaps : ℕ

/-- Inclusive lower endpoint. -/
def low (A : Table) (u : ℕ) := Nat.land (Nat.shiftRight A.starts (Nat.mul 12 u)) 4095

/-- Exclusive upper endpoint. -/
def high (A : Table) (u : ℕ) := Nat.land (Nat.shiftRight A.stops (Nat.mul 12 u)) 4095

/-- First child identifier. -/
def leftId (A : Table) (u : ℕ) := byteAt A.children (Nat.mul 2 u)

/-- Second child identifier. -/
def rightId (A : Table) (u : ℕ) := byteAt A.children (Nat.add (Nat.mul 2 u) 1)

/-- Seventeen-bit angular bound for a pair. -/
def weight (A : Table) (u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight A.gaps (Nat.mul 17 (Nat.add (Nat.mul A.width u) v))) 131071

/-- Endpoint and subdivision conditions. -/
def validChild (A : Table) (u : ℕ) : Prop :=
  high A u ≤ 2269 ∧ leftId A u < A.width ∧ rightId A u < A.width ∧
    low A (leftId A u) ≤ low A u ∧ low A (rightId A u) ≤ high A (leftId A u) ∧
      high A u ≤ high A (rightId A u)

/-- Angular certification for one pair. -/
def approved (A : Table) (u v : ℕ) : Prop :=
  certify (low A u) (high A u) (low A v) (high A v) (weight A u v)

/-- Local and pairwise certification. -/
def valid (A : Table) : Prop :=
  0 < A.width ∧ A.width ≤ 256 ∧ low A 0 = 0 ∧
    (∀ u, u < A.width → validChild A u) ∧
      ∀ u, u < A.width → ∀ v, v < A.width → approved A u v

/-- Membership in a packed box. -/
def inside {n : ℕ} (A : Table) (x : Fin n → ℕ) (w : ℕ) : Prop :=
  ∀ i : Fin n, byteAt w i.val < A.width ∧
    low A (byteAt w i.val) ≤ x i ∧ x i < high A (byteAt w i.val)

/-- Exclusion of all admissible candidates from a box. -/
def safe (n : ℕ) (A : Table) (C : Config) (w : ℕ) : Prop :=
  ∀ x b : Fin n → ℕ, candidate C x b → inside A x w → False

end RingsCheck
