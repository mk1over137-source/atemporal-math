import WritheCorollaries

/-!
# Spot checks

Values that can be compared with the paper and with the literature.
-/

namespace Writhe

open Letter

/-- The empty word is the Hopf link. Its signature is `-1` for linking number `1`. -/
example : TwoComponents [] ∧ linking [] false = 1 ∧ signature [] false = -1 ∧
    linking [] true = -1 ∧ signature [] true = 1 := by decide

/-- `R` and `L` give the trefoils `S(3, 1)` and `S(3, 2)`. The marked end does not return, so
these words are not counted. -/
example : ¬TwoComponents [R] ∧ ¬TwoComponents [L] ∧ twoBridge [R] = (3, 1) ∧
    twoBridge [L] = (3, 2) := by decide

/-- `RR` is the torus link of type `(2, 4)`. Its linking numbers are `±2`. -/
example : twoBridge [R, R] = (4, 1) ∧ linking [R, R] false = 2 ∧ linking [R, R] true = -2 ∧
    signature [R, R] false = -3 ∧ signature [R, R] true = 1 := by decide

/-- `RL` is the figure eight knot and is not counted. -/
example : ¬TwoComponents [R, L] ∧ twoBridge [R, L] = (5, 3) := by decide

/-- The Whitehead link has determinant 8 and linking number zero. -/
example : TwoComponents [R, L, R] ∧ twoBridge [R, L, R] = (8, 3) ∧
    ∀ s, linking [R, L, R] s = 0 := by decide

/-- `LRL` has `M = D = -1` and `S = -10`. -/
example : ∀ s, selfSum [L, R, L] s = -1 ∧ imbalance [L, R, L] = -1 ∧ score [L, R, L] s = -10 := by
  decide

/-- The two predictions for the Hopf link are `±14` in units of one seventh. -/
example : score [] true = 0 ∧ predicted [] false = 14 ∧ predicted [] true = -14 := by decide

/-- For `R^(N-2)` with `N` even the predictions are `10N - 6` and `-4N - 6`. Here `N = 8`. -/
example : predicted (List.replicate 6 R) false = 10 * 8 - 6 ∧
    predicted (List.replicate 6 R) true = -4 * 8 - 6 := by decide

/-- The example of odd length after Theorem 10 with `S = 0`. -/
example : ∀ s, selfSum [R, L, L, L, R, L, L, L, L, L, L] s = 3 ∧
    imbalance [R, L, L, L, R, L, L, L, L, L, L] = -7 ∧
    score [R, L, L, L, R, L, L, L, L, L, L] s = 0 := by decide

/-- The numbers of two-component words and of links with up to seven crossings. -/
example : (List.range 6).map (fun n => (W n).card) = [1, 0, 2, 2, 6, 10] := by decide

example : (List.range 6).map (fun n => (palindromes n).card) = [1, 0, 2, 2, 4, 2] := by decide

/-! ### Classical formulas

The sums of Shinohara and Tuler give the signature and the linking number of `S(p, q)` for even
`p` and odd `q`. The two orientations correspond to `q` and `q - p`. These sums use only
`(p, q)`, so they test the crossings, the signs and the smoothings of the model. -/

/-- Shinohara's sum for the signature, in the normalization of the paper. -/
def shinohara (p : ℕ) (q : ℤ) : ℤ :=
  -((List.range (p - 1)).map fun i => (-1) ^ (((i + 1) * q / p) % 2).toNat).sum

/-- Tuler's sum for the linking number. -/
def tuler (p : ℕ) (q : ℤ) : ℤ :=
  ((List.range (p / 2)).map fun i => (-1) ^ (((2 * i + 1) * q / p) % 2).toNat).sum

/-- The model agrees with the classical sums on one word, for both orientations. -/
def Agrees (w : Word) : Prop :=
  let x := fun s => (signature w s, linking w s)
  let y := fun q : ℤ => (shinohara (twoBridge w).1 q, tuler (twoBridge w).1 q)
  let q : ℤ := (twoBridge w).2
  (x true = y q ∧ x false = y (q - (twoBridge w).1)) ∨
    (x false = y q ∧ x true = y (q - (twoBridge w).1))

instance (w : Word) : Decidable (Agrees w) := by unfold Agrees; infer_instance

/-- All two-component words of length at most eight. -/
theorem classical_check : ∀ n ∈ List.range 9, ∀ w ∈ W n, Agrees w := by decide +kernel

end Writhe
