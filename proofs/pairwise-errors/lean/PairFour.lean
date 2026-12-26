/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairFourData

/-!
# The best constant for four states
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors


/-- The six renamings. -/
def ren4 : List (Ltr → Ltr) :=
  [fun | .a => .a | .b => .b | .c => .c | .e => .e,
   fun | .a => .a | .b => .c | .c => .b | .e => .e,
   fun | .a => .a | .b => .e | .c => .b | .e => .c,
   fun | .a => .b | .b => .c | .c => .a | .e => .e,
   fun | .a => .b | .b => .e | .c => .a | .e => .c,
   fun | .a => .c | .b => .e | .c => .a | .e => .b]

lemma cert4_ok : cert4.ok 2 = true := by decide +kernel

lemma cert4_sum : cert4.sumOK (-12) 16 (-9) 8 ren4 [.a, .b, .c, .e] = true := by decide +kernel

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The letters as indices of four states. -/
def ofFin4 (X : Fin 4 → Matrix d d 𝕜) : Ltr → Matrix d d 𝕜
  | .a => X 0
  | .b => X 1
  | .c => X 2
  | .e => X 3

/-- The renaming for a pair. -/
def pair4 : Fin 4 × Fin 4 → (Ltr → Ltr)
  | (0, 1) => fun | .a => .a | .b => .b | .c => .c | .e => .e
  | (0, 2) => fun | .a => .a | .b => .c | .c => .b | .e => .e
  | (0, 3) => fun | .a => .a | .b => .e | .c => .b | .e => .c
  | (1, 2) => fun | .a => .b | .b => .c | .c => .a | .e => .e
  | (1, 3) => fun | .a => .b | .b => .e | .c => .a | .e => .c
  | _ => fun | .a => .c | .b => .e | .c => .a | .e => .b

lemma pairs_four : ∀ p ∈ pairs (Fin 4),
    p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by decide

lemma simplexConst_four : simplexConst 4 = (3 + 2 * √2) / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : √(1 - 2 / 4 : ℝ) = √2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  rw [simplexConst, h]
  nlinarith

lemma majorants_four : HasMajorants (Fin 4) d 𝕜 (16 * √2 - 12) (8 * √2 - 9) := by
  have h2 : (√2 : ℝ) ^ 2 = ((2 : ℤ) : ℝ) := by push_cast; exact Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  intro X hX hX2
  have hY (l : Ltr) : (ofFin4 X l)ᴴ = ofFin4 X l := by cases l <;> simp [ofFin4, hX]
  have hY2 (l : Ltr) : ofFin4 X l * ofFin4 X l = 1 := by cases l <;> simp [ofFin4, hX2]
  refine ⟨fun p => cert4.val (ofFin4 X ∘ pair4 p) √2, fun p hp => ?_, ?_⟩
  · have h1 := Cert.val_sub (X := ofFin4 X ∘ pair4 p) (fun l => hY _) (fun l => hY2 _) h0 h2 cert4_ok
    have h3 := Cert.val_add (X := ofFin4 X ∘ pair4 p) (fun l => hY _) (fun l => hY2 _) h0 h2 cert4_ok
    have hp' := pairs_four p hp
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨h1, h3⟩
  · have hs := Cert.sum_val (X := ofFin4 X) (s := √2) cert4_ok cert4_sum
    have hp : pairs (Fin 4) = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [ren4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    refine Eq.trans hs ?_
    simp only [ofFin4, Fin.sum_univ_four]
    push_cast
    congr 1
    · congr 1; ring
    · rw [add_assoc, add_assoc]; congr 1; ring

variable {A : Fin 4 → Matrix d d 𝕜}

/-- **Four states.** The least error is at most `(1 + √(1/2))² = 2.914…` times the sum of the six
pair errors, without a condition on the error. -/
theorem optError_four (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst 4 * pairSum A := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := mul_le_mul_of_nonneg_left (majorants_four.mul_optError_le hA)
    (by positivity : 0 ≤ (3 + 2 * √2) / 8)
  simp only [Fintype.card_fin] at h
  push_cast at h
  rw [simplexConst_four]
  linear_combination h + 4 * optError A * h2

/-- **Four states, larger errors.** The same certificate with all signs changed. -/
theorem optError_four_upper (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ (7 - √2) / 12 * ∑ i, rtr (A i) + (1 + √2) / 12 * pairSum A := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := mul_le_mul_of_nonneg_left (majorants_four.neg.mul_optError_le hA)
    (by positivity : 0 ≤ (1 + √2) / 48)
  simp only [Fintype.card_fin] at h
  push_cast at h
  linear_combination h + (2 / 3 * ∑ i, rtr (A i) - optError A) * h2

end PairErrors
