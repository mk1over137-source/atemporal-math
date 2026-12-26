/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleMarkTail

/-! # The order estimate from the sixfold identity -/
open Finset Equiv Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A] {n : ℕ}

variable {Z D : Type*} [Fintype Z] [Nonempty Z] [Fintype D] [DecidableEq D]

omit [Nonempty I] [Nonempty A] in
private theorem extra (η M : ℝ) (t : Fin n → Fin n → Fin n → ℝ)
    (e : Fin 3 × I × A ↪ Fin n) :
    ((deficient η M (fun x : Perm (Fin n) × Z => table t e x.1)).dens : ℝ) =
    ((deficient η M (table t e)).dens : ℝ) := by
  rw [← expect_indicator_one,← expect_indicator_one,← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro x _
  simp [Set.indicator,deficient]

/-- Exceptional final-role differences are defined using all injective triples. -/
def exceptional (η M : ℝ) (t : Bits D → Fin n → Fin n → Fin n → ℝ) : Finset (Bits D) :=
  univ.filter fun d => (𝔼 z : Fin 3 ↪ Fin n, score M (t d) z) ≤ η

/-- No sampling or concentration hypothesis. The geometric input is the
sixfold mixed difference identity. The extra variable Z allows arbitrary
independent choices on unused slots. -/
theorem shuffle [DecidableEq I] [DecidableEq A] (e : Fin 3 × I × A ↪ Fin n)
    (f : Perm (Fin n) × Z → Input A A A D I → ℝ) (r : ℝ)
    (t : Bits D → Fin n → Fin n → Fin n → ℝ)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × A × A))
    (hn : n ≤ 6 * Fintype.card I * Fintype.card A)
    (h : ∀ ω x, r * mixed (f ω) x = grouped (fun d => table (t d) e ω.1) x) :
    ‖𝔼 ω, 𝔼 x, phase (r * f ω x)‖ ^ 64 ≤ (exceptional η M t).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * Fintype.card I) := by
  apply order_bound f r (fun ω d => table (t d) e ω.1) _ hM hV h
  intro d hd
  rw [extra]
  apply deficient_bound _ _ hn hη
  exact le_of_lt (lt_of_not_ge fun he => hd (mem_filter.mpr ⟨mem_univ _,he⟩))

end
end ShuffleCS
