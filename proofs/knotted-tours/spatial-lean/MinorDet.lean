/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorPack

/-! # Expanding a determinant over independent row and column choices

Each of three row cycles and the column cycle has three choices. The
sum over all choices is a multiple of an odd determinant, with the exact
power of two controlled by the factor 512 in each entry.
-/

namespace ExchangeMinor

open Matrix Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] {q : ℕ}

private theorem det_columns (M : Fin q → Fin q → Y → ℤ) :
    (of fun i j => ∑ y, M i j y).det =
    ∑ f : Fin q → Y, (of fun i j => M i j (f j)).det := by
  simp only [det_apply',of_apply,Fintype.prod_sum,mul_sum]
  exact sum_comm

private theorem det_rows (M : Fin q → Fin q → X → ℤ) :
    (of fun i j => ∑ x, M i j x).det =
    ∑ f : Fin q → X, (of fun i j => M i j (f i)).det := by
  have h := det_columns (fun j i x => M i j x)
  rw [← det_transpose]
  refine h.trans ?_
  apply sum_congr rfl
  intro f _
  exact det_transpose (of fun i j => M i j (f i))

/-- Expansion along every row followed by every column. -/
theorem det_both (M : Fin q → Fin q → X → Y → ℤ) :
    (of fun i j => ∑ x, ∑ y, M i j x y).det =
    ∑ f : Fin q → X, ∑ g : Fin q → Y, (of fun i j => M i j (f i) (g j)).det := by
  rw [det_rows (fun i j x => ∑ y, M i j x y)]
  exact sum_congr rfl fun f _ => det_columns (fun i j y => M i j (f i) y)

/-- A family of choices with average numerator 2⁹ times each entry
of an odd determinant contains one determinant of valuation at most 9q. -/
theorem low_valuation (M : Fin q → Fin q → X → Y → ℤ)
    (H : Matrix (Fin q) (Fin q) ℤ) (hh : (H.det : ZMod 2) ≠ 0)
    (he : ∀ i j, ∑ x, ∑ y, M i j x y = 512 * H i j) :
    ∃ f : Fin q → X, ∃ g : Fin q → Y,
      ¬ (2 : ℤ) ^ (9*q+1) ∣ (of fun i j => M i j (f i) (g j)).det := by
  by_contra! bad
  have hd : (2 : ℤ) ^ (9*q+1) ∣
      ∑ f : Fin q → X, ∑ g : Fin q → Y, (of fun i j => M i j (f i) (g j)).det :=
    dvd_sum fun f _ => dvd_sum fun g _ => bad f g
  have eq : (of fun i j => ∑ x, ∑ y, M i j x y) = (512 : ℤ) • H := by
    ext i j
    exact he i j
  rw [← det_both,eq,det_smul,Fintype.card_fin,show (512 : ℤ) = 2 ^ 9 by decide,← pow_mul,
    pow_succ] at hd
  obtain ⟨k,hk⟩ := hd
  rw [mul_assoc] at hk
  have hm := mul_left_cancel₀ (show (2 : ℤ) ^ (9*q) ≠ 0 by positivity) hk
  exact hh ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k,by simpa using hm⟩)

/-- Choices for the three row triangles. -/
abbrev Options := Fin 3 × Fin 3 × Fin 3

/-- Select one of three rotations of each of four cycles. -/
def selected {V : Type*} (x : Fin 4 → Fin 3 → V) (s : Options) (t : Fin 3) : Fin 4 → V :=
  ![x 0 s.1,x 1 s.2.1,x 2 s.2.2,x 3 t]

private theorem separate (F G : Fin 3 → Fin 3 → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a c * G b d) = (∑ a, ∑ c, F a c) * (∑ b, ∑ d, G b d) := by
  simp_rw [← mul_sum,← sum_mul,← mul_sum,← sum_mul]

/-- The entry before the factor two, expanded in each of its four slots. -/
theorem sum_entry {V : Type*} (L : V → V → ℤ)
    (x y : Fin 4 → Fin 3 → V) :
    (∑ s : Options, ∑ t : Fin 3, 2 * entry L (selected x s 0) (selected y (0,0,0) t)) =
      2 * entry (fun u v => ∑ a, ∑ b, L (u a) (v b)) x y := by
  let F (i j : Fin 4) (a c : Fin 3) := L (x i a) (x j c)
  let G (i : Fin 4) (b d : Fin 3) := L (x i b) (y 3 d)
  have e : (∑ a, ∑ b, ∑ c, ∑ d, F 1 2 b c * G 0 a d) =
      (∑ b, ∑ c, F 1 2 b c) * (∑ a, ∑ d, G 0 a d) := by
    rw [sum_comm]
    exact separate _ _
  simp only [← mul_sum]
  simp only [Options,Fintype.sum_prod_type,entry,sum_sub_distrib]
  exact congrArg (fun z => (2:ℤ) * z) (congrArg₂ (· - ·) (separate (F 0 2) (G 1)) e)

end ExchangeMinor
