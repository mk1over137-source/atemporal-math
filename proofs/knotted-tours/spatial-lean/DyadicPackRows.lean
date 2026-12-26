/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackRetention
import DyadicPackTotal

/-! # Simultaneous choice of the rows for two frequencies -/

namespace DyadicPack

open Finset Trigap
open scoped BigOperators
noncomputable section

variable {I : Type*} {N r M h : ℕ} {η δ α t t' : ℝ}

/-- Test one row at frequency t on a given bit-difference outcome. -/
def test (C : I → Fin N → ℤ) (M : ℕ) (t : ℝ) (x : Bits (Fin N)) (i : I) : Prop :=
  torus (lin (fun j => t*C i j) x) ≤ 1/(4*(M:ℝ))

/-- The integer minor obtained from two lists, repetitions allowed. -/
def submatrix (C : I → Fin N → ℤ) (s : Fin r → I) (b : Fin r → Fin N) :
    Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => C (s i) (b j)

/-- Conditional probability of a low-valuation minor for a fixed row list. -/
def score (C : I → Fin N → ℤ) (h : ℕ) (s : Fin r → I) : ℝ :=
  𝔼 b : Fin r → Fin N, flag (¬ (2:ℤ)^(h+1) ∣ (submatrix C s b).det)

/-- The real coefficients on the selected rows, before sampling columns. -/
def restricted (C : I → Fin N → ℤ) (s : Fin r → I) (t : ℝ)
    (i : Fin r) (j : Fin N) : ℝ := t*C (s i) j

variable [Fintype I]

/-- Outcomes meeting the inner condition of the exceptional-frequency event. -/
def good (w : Law I) (C : I → Fin N → ℤ) (M : ℕ) (η t : ℝ) : Finset (Bits (Fin N)) :=
  univ.filter fun x => w.avg (fun i => flag (¬ test C M t x i)) ≤ η

/-- At least a δ fraction of all independent bit differences satisfy the
inner high-probability condition. -/
def exceptional (w : Law I) (C : I → Fin N → ℤ) (M : ℕ) (η δ t : ℝ) : Prop :=
  δ ≤ (#(good w C M η t) : ℝ) / Fintype.card (Bits (Fin N))

variable {w : Law I} {C : I → Fin N → ℤ}

private theorem half {s : Fin r → I} (he : exceptional w C M η δ t)
    (hk : #(good w C M η t) ≤ 2 * #(kept (good w C M η t) (test C M t) s)) :
    δ/2 ≤ chance M (restricted C s t) := by
  classical
  let U := univ.filter (fun x : Bits (Fin N) =>
    Hits M (fun i => lin (restricted C s t i) x))
  have hs : kept (good w C M η t) (test C M t) s ⊆ U :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,(kept_iff.mp hx).2⟩
  have hh : (#(good w C M η t) : ℝ) ≤ 2 * #U := by
    exact_mod_cast hk.trans (Nat.mul_le_mul_left 2 (card_le_card hs))
  rw [chance,expect_eq_sum_div_card,sum_boole,card_univ]
  change δ/2 ≤ (#U : ℝ) / _
  have hp : 0 < (Fintype.card (Bits (Fin N)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [exceptional,le_div_iff₀ hp] at he
  rw [le_div_iff₀ hp]
  linarith

theorem common_rows (hη : 0 ≤ η) (hsmall : 8*r*η < α)
    (hC : α ≤ (w.iid r).avg (score C h))
    (he : exceptional w C M η δ t) (he' : exceptional w C M η δ t') :
    ∃ s : Fin r → I, α/2 ≤ score C h s ∧ δ/2 ≤ chance M (restricted C s t) ∧
      δ/2 ≤ chance M (restricted C s t') := by
  have hg (s : Fin r → I) : score C h s ≤ 1 := by
    by_cases hN : Nonempty (Fin r → Fin N)
    · exact expect_le univ_nonempty fun _ _ => flag_le _
    · have := not_nonempty_iff.mp hN
      simp [score]
  obtain ⟨s,hs,hu,hv⟩ := select w (score C h) hg hC hη hsmall
    (good w C M η t) (good w C M η t') (test C M t) (test C M t')
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2)
  exact ⟨s,hs,half he hu,half he' hv⟩

end
end DyadicPack
