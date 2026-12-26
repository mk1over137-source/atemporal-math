/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourCopies
import FourBlocks
import FourGap
import FourPeriod
import ShuffleCS

/-! # The four-window characteristic function bound -/
open Trigap
open scoped BigOperators
namespace FourWalk
noncomputable section

/-- A vector of m bits for each of g groups. -/
abbrev Bits (g m : ℕ) := Fin g → Fin m → Bool

/-- Four independent vectors of bits. -/
abbrev Input (g m : ℕ) := Fin 4 → Bits g m

/-- A copy of the vectors on each side of the four differences. -/
abbrev Both (g m : ℕ) := Fin 4 → Bits g m × Bits g m

variable {g m : ℕ}

/-- The only terms that remain after taking a difference in each role.
The common magnitude b is permitted to differ from one. -/
def Blocks (b : ℝ) (f : Input g m → ℝ) : Prop :=
  ∃ a : Fin g → ℝ, (∀ i, a i = 1 ∨ a i = -1) ∧
    ∀ p : Both g m, ShuffleCS.cube (X := fun _ : Fin 4 => Bits g m) f p =
      b * ∑ i, a i * ∏ j : Fin 4, ∑ k : Fin m, delta ((p j).1 i k,(p j).2 i k)

variable {b : ℝ}

theorem Blocks.expectation {f : Input g m → ℝ} (h : Blocks b f) (t : ℝ) :
    (𝔼 p : Both g m, phase
      (t * ShuffleCS.cube (X := fun _ : Fin 4 => Bits g m) f p)) =
      (T m (b*t) : ℂ)^g := by
  obtain ⟨a,ha,he⟩ := h
  rw [← block_char (b*t) a ha]
  apply Fintype.expect_equiv (copies g m)
  intro p
  simp only [he,copies_product]
  congr 1
  ring

theorem power_bound {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → Input g m → ℝ)
    (h : ∀ ω, Blocks b (f ω)) (t : ℝ) :
    ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ^ 16 ≤ T m (b*t) ^ g := by
  obtain ⟨r,hr,he⟩ := ShuffleCS.decouple (X := fun _ : Fin 4 => Bits g m) (by decide) f t
  simp_rw [fun ω => (h ω).expectation t] at he
  rw [Finset.expect_const Finset.univ_nonempty,← Complex.ofReal_pow,Complex.ofReal_inj] at he
  exact hr.trans_eq he.symm

/-- The window size uses the distance of b*t from the integers.
At resonant frequencies the block hypothesis gives no decay. -/
theorem block_decay {Ω : Type} [Fintype Ω] [Nonempty Ω] {t : ℝ}
    (ht : 0 < |b*t - (round (b*t) : ℝ)|) (hm : m = width |b*t - (round (b*t) : ℝ)|)
    (f : Ω → Input g m → ℝ) (h : ∀ ω, Blocks b (f ω)) :
    ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ≤ Real.exp (-(g:ℝ)/4294967296) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : 16 ≠ 0)).mp
  refine (power_bound f h t).trans ?_
  have he : Real.exp (-(g:ℝ)/4294967296) ^ 16 = Real.exp (-(1/268435456)) ^ g := by
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he]
  apply pow_le_pow_left₀ (T_nonneg _ _)
  rw [T_fold,hm]
  apply (T_gap ht (abs_sub_round _)).trans
  linarith only [Real.add_one_le_exp (-(1/268435456))]

end
end FourWalk
