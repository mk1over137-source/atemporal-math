/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackAverage

/-! # Selecting a common sample for two families of tests -/

namespace DyadicPack

open Finset
noncomputable section

variable {I Ω : Type*} [Fintype I] {r : ℕ} {ε α : ℝ}

theorem retention (w : Law I) {U : Finset Ω} {F : Ω → I → Prop} (hε : 0 ≤ ε)
    (h : ∀ x ∈ U, w.avg (fun i => flag (¬ F x i)) ≤ ε) :
    (w.iid r).avg (fun s => flag (2*#(kept U F s) < #U)) ≤ 2*r*ε := by
  by_cases hp : 0 < #U
  · have he (s : Fin r → I) :
        flag (2*#(kept U F s) < #U) * #U ≤ 2 * misses U F s := by
      unfold flag
      split
      next h =>
        have hh : 2*(#(kept U F s):ℝ) < #U := by exact_mod_cast h
        linarith [kept_size U F s]
      next =>
        have hg : 0 ≤ misses U F s :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _
        linarith
    have hl := (w.iid r).mono he
    rw [Law.avg,Law.avg] at hl
    simp only [← mul_assoc,← sum_mul] at hl
    have hm := misses_mean (r := r) w U F h
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hp : (0:ℝ) < #U)
    unfold Law.avg at *
    refine hl.trans ?_
    simp_rw [mul_comm _ (2:ℝ),mul_assoc,← mul_sum]
    linarith
  have he (s : Fin r → I) : flag (2*#(kept U F s) < #U) = 0 := by
    unfold flag
    simp [Nat.eq_zero_of_not_pos hp]
  simp only [he,Law.const]
  positivity

/-- A score of mean at least α and values at most one can be retained
above α/2 while keeping half of each test family. -/
theorem select (w : Law I) (G : (Fin r → I) → ℝ)
    (hG : ∀ s, G s ≤ 1) (havg : α ≤ (w.iid r).avg G)
    (hε : 0 ≤ ε) (hsmall : 8*r*ε < α)
    (U V : Finset Ω) (F F' : Ω → I → Prop)
    (h : ∀ x ∈ U, w.avg (fun i => flag (¬ F x i)) ≤ ε)
    (h' : ∀ x ∈ V, w.avg (fun i => flag (¬ F' x i)) ≤ ε) :
    ∃ s, α/2 ≤ G s ∧ #U ≤ 2*#(kept U F s) ∧ #V ≤ 2*#(kept V F' s) := by
  by_contra! hn
  have ha : 0 ≤ α := by
    have hu : 0 ≤ 8*r*ε := by positivity
    linarith
  have hf (s : Fin r → I) : G s ≤ α/2 + flag (2*#(kept U F s) < #U) +
      flag (2*#(kept V F' s) < #V) := by
    unfold flag
    split <;> split <;> try linarith [hG s]
    next h₁ h₂ =>
      by_contra! hc
      exact h₂ (hn s (by linarith) (by omega))
  have hl := havg.trans ((w.iid r).mono hf)
  have hh := retention (r := r) w hε h
  have hh' := retention (r := r) w hε h'
  unfold Law.avg at hl hh hh'
  simp only [mul_add,sum_add_distrib] at hl
  rw [← sum_mul,Law.total] at hl
  linarith

end
end DyadicPack
