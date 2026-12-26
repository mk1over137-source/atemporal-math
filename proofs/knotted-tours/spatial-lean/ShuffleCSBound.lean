/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSExp

/-! # The conditional order bound

The inputs still to supply in the knot application are the sixfold
identity, and the shuffle tail bound outside the chosen exceptional
set of final-role differences. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

private theorem except {X : Type*} [Fintype X] [Nonempty X] (p : Finset X) (F : X → ℝ)
    {B : ℝ} (hp : 0 ≤ B) (hu : ∀ x, F x ≤ 1) (hg : ∀ x, x ∉ p → F x ≤ B) :
    (𝔼 x, F x) ≤ (p.dens : ℝ) + B := by
  classical
  have h (x : X) : F x ≤ (p : Set X).indicator (1 : X → ℝ) x + B := by
    by_cases hx : x ∈ p
    · simpa [hx] using (hu x).trans (le_add_of_nonneg_right hp)
    · simpa [hx] using hg x hx
  have he := expect_le_expect (s := univ) fun x _ => h x
  rwa [expect_add_distrib,expect_indicator_one,Fintype.expect_const] at he

variable {Ω A B C D I : Type*} [Fintype Ω] [Nonempty Ω]
  [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Fewer than an η/2 fraction of the triples are marked. -/
def deficient (η M : ℝ) (t : Ω → I → A → B → C → ℝ) : Finset Ω :=
  univ.filter fun ω => (∑ i, (#(marked M (t ω i)) : ℝ)) <
    η * Fintype.card I * Fintype.card (A × B × C) / 2

/-- Rate after summing the shuffle error and the product bound. -/
def rate (η κ : ℝ) : ℝ := min κ (η / 36864)

theorem rate_pos {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) : 0 < rate η κ :=
  lt_min hκ (by positivity)

private theorem shuffle_average (t : Ω → I → A → B → C → ℝ) {η M κ : ℝ}
    (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × B × C))
    (ht : ((deficient η M t).dens : ℝ) ≤ Real.exp (-κ * Fintype.card I)) :
    (𝔼 ω, ∏ i, masked (t ω i)) ≤ 2 * Real.exp (-rate η κ * Fintype.card I) := by
  have hb (ω : Ω) (hω : ω ∉ deficient η M t) :
      ∏ i, masked (t ω i) ≤ Real.exp (-(η / 36864) * Fintype.card I) := by
    apply marked_product (t ω) hM hV
    simpa only [deficient,mem_filter,mem_univ,true_and,not_lt] using hω
  have hp := except _ _ (by positivity) (fun ω => masked_product_le (t ω)) hb
  apply hp.trans
  rw [two_mul]
  refine add_le_add (ht.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_le_exp.mpr ?_)
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)

/-- Conditional order bound for all frequencies. Ω parametrizes the
initial shuffle and any unused bits, p the exceptional set of common
difference inputs. The probability hypotheses are on the shuffle only. -/
theorem order_bound [Fintype D] [DecidableEq D] [DecidableEq I]
    (f : Ω → Input A B C D I → ℝ) (r : ℝ)
    (t : Ω → Bits D → I → A → B → C → ℝ)
    (p : Finset (Bits D)) {η M κ : ℝ}
    (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × B × C))
    (h : ∀ ω x, r * mixed (f ω) x = grouped (t ω) x)
    (ht : ∀ d, d ∉ p → ((deficient η M (fun ω => t ω d)).dens : ℝ) ≤
      Real.exp (-κ * Fintype.card I)) :
    ‖𝔼 ω, 𝔼 x, phase (r * f ω x)‖ ^ 64 ≤
      (p.dens : ℝ) + 2 * Real.exp (-rate η κ * Fintype.card I) := by
  apply (grouped_bound f r t h).trans
  rw [expect_comm]
  apply except p _ (by positivity)
  · intro d
    have he := expect_le_expect (s := univ) (fun ω _ => masked_product_le (t ω d))
    rwa [Fintype.expect_const] at he
  · exact fun d hd => shuffle_average (fun ω => t ω d) hM hV (ht d hd)

end
end ShuffleCS
