/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import AdjacentExpansion
import AdjacentPhase
import AdjacentTriangle

/-! # An exponential estimate from adjacent-rank switches -/
open Trigap Finset
open scoped BigOperators
namespace Adjacency
noncomputable section

variable {r : ℕ}

/-- Only the diagonal coefficients have prescribed magnitude.
The entries strictly above the diagonal are unrestricted. -/
def Triangular (f : Input r → ℝ) : Prop :=
  ∃ a : Fin r → Fin r → ℝ, Expansion f a ∧
    (∀ i j, j < i → a i j = 0) ∧ ∀ i, a i i = 1 ∨ a i i = -1

theorem decay {f : Input r → ℝ} (h : Triangular f) (t : ℝ) :
    ‖𝔼 x, phase (t * f x)‖ ≤ Real.exp (-(r:ℝ) * |t - (round t:ℝ)|^2 / 2) := by
  obtain ⟨a,ha,hu,hd⟩ := h
  have he := triangle a hu t _ (Real.exp_pos _).le (fun i x => signed (hd i) t x)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : 4 ≠ 0)).mp
  refine (fourth ha.mixed t).trans (he.trans_eq ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem average (f : Ω → Input r → ℝ) (cost : Ω → ℝ) (t : ℝ)
    (hc : ∀ w, 0 ≤ cost w) (h : ∀ w, Triangular (f w) ∨ 1 ≤ cost w) :
    ‖𝔼 w, 𝔼 x, phase (t * f w x)‖ ≤
      Real.exp (-(r:ℝ) * |t - (round t:ℝ)|^2 / 2) + 𝔼 w, cost w := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  rw [← Fintype.expect_const (ι := Ω) (Real.exp _), ← expect_add_distrib]
  apply expect_le_expect
  intro w _
  rcases h w with hw|hw
  · exact (decay hw t).trans (le_add_of_nonneg_right (hc w))
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  refine (expect_le univ_nonempty fun _ _ => ?_).trans (hw.trans (le_add_of_nonneg_left
    (Real.exp_pos _).le))
  exact (Complex.norm_exp_ofReal_mul_I _).le

end
end Adjacency
