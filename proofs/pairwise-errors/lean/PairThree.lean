/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairThreeData

/-!
# The best constant for three states
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors


/-- The three renamings. -/
def ren3 : List (Ltr → Ltr) :=
  [fun | .a => .a | .b => .b | .c => .c | .e => .e,
   fun | .a => .a | .b => .c | .c => .b | .e => .e,
   fun | .a => .b | .b => .c | .c => .a | .e => .e]

lemma cert3_ok : cert3.ok 3 = true := by decide +kernel

lemma cert3_sum : cert3.sumOK 0 3 (-4) 3 ren3 [.a, .b, .c] = true := by decide +kernel

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The letters as indices of three states. The fourth letter stands for the identity. -/
def ofFin3 (X : Fin 3 → Matrix d d 𝕜) : Ltr → Matrix d d 𝕜
  | .a => X 0
  | .b => X 1
  | .c => X 2
  | .e => 1

/-- The renaming for a pair. -/
def pair3 : Fin 3 × Fin 3 → (Ltr → Ltr)
  | (0, 1) => fun | .a => .a | .b => .b | .c => .c | .e => .e
  | (0, 2) => fun | .a => .a | .b => .c | .c => .b | .e => .e
  | _ => fun | .a => .b | .b => .c | .c => .a | .e => .e

lemma pairs_three : ∀ p ∈ pairs (Fin 3), p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 2) := by decide

lemma simplexConst_three : simplexConst 3 = (4 + 2 * √3) / 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : √(1 - 2 / 3 : ℝ) = √3 / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  rw [simplexConst, h]
  nlinarith

lemma majorants_three : HasMajorants (Fin 3) d 𝕜 (3 * √3) (3 * √3 - 4) := by
  have h3 : (√3 : ℝ) ^ 2 = ((3 : ℤ) : ℝ) := by push_cast; exact Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg _
  intro X hX hX2
  have hY (l : Ltr) : (ofFin3 X l)ᴴ = ofFin3 X l := by cases l <;> simp [ofFin3, hX]
  have hY2 (l : Ltr) : ofFin3 X l * ofFin3 X l = 1 := by cases l <;> simp [ofFin3, hX2]
  refine ⟨fun p => cert3.val (ofFin3 X ∘ pair3 p) √3, fun p hp => ?_, ?_⟩
  · have h1 := Cert.val_sub (X := ofFin3 X ∘ pair3 p) (fun l => hY _) (fun l => hY2 _) h0 h3 cert3_ok
    have h2 := Cert.val_add (X := ofFin3 X ∘ pair3 p) (fun l => hY _) (fun l => hY2 _) h0 h3 cert3_ok
    have hp' : p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 2) := pairs_three p hp
    rcases hp' with rfl | rfl | rfl <;> exact ⟨h1, h2⟩
  · have hs := Cert.sum_val (X := ofFin3 X) (s := √3) cert3_ok cert3_sum
    have hp : pairs (Fin 3) = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hp, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [ren3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    refine Eq.trans hs ?_
    simp only [ofFin3, Fin.sum_univ_three]
    push_cast
    congr 1
    · congr 1; ring
    · rw [add_assoc]; congr 1; ring

variable {A : Fin 3 → Matrix d d 𝕜}

/-- **Three states.** The least error is at most `(1 + √(1/3))² = 2.488…` times the sum of the
three pair errors, without a condition on the error. -/
theorem optError_three (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst 3 * pairSum A := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := mul_le_mul_of_nonneg_left (majorants_three.mul_optError_le hA)
    (by positivity : 0 ≤ (4 + 2 * √3) / 12)
  simp only [Fintype.card_fin] at h
  push_cast at h
  rw [simplexConst_three]
  linear_combination h + optError A * h3

/-- **Three states, larger errors.** The same certificate with all signs changed. -/
theorem optError_three_upper (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ (5 - √3) / 12 * ∑ i, rtr (A i) + (1 + √3) / 6 * pairSum A := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := mul_le_mul_of_nonneg_left (majorants_three.neg.mul_optError_le hA)
    (by positivity : 0 ≤ (1 + √3) / 24)
  simp only [Fintype.card_fin] at h
  push_cast at h
  linear_combination h + ((∑ i, rtr (A i)) / 4 - optError A / 2) * h3

end PairErrors
