/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleMarkSwap

/-! # The shuffle exception in the six-group estimate -/
open Finset Equiv Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A] {n : ℕ}

/-- Evaluating the phase at the three images of the shuffled slots. -/
def table (t : Fin n → Fin n → Fin n → ℝ) (e : Fin 3 × I × A ↪ Fin n)
    (x : Perm (Fin n)) (i : I) (a b c : A) : ℝ :=
  t (x (e (0,i,a))) (x (e (1,i,b))) (x (e (2,i,c)))

variable {η M : ℝ} (t : Fin n → Fin n → Fin n → ℝ) (e : Fin 3 × I × A ↪ Fin n)

theorem deficient_eq : (deficient η M (table t e) : Set (Perm (Fin n))) =
    {x | fraction M t e x < η/2} := by
  ext x
  rw [mem_coe,deficient,mem_filter,and_iff_right (mem_univ _),Set.mem_ofPred,fraction,
    expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul, div_lt_iff₀ (by positivity)]
  rw [← univ_product_univ, sum_product]
  have hm (i : I) : (∑ p : A × A × A, score M t (x ∘ triple e (i,p))) =
      (#(marked M (table t e x i)) : ℝ) := by
    change (∑ p : A × A × A, if 1/(4*M) < torus (table t e x i p.1 p.2.1 p.2.2)
      then (1:ℝ) else 0) = _
    rw [sum_boole]
    rfl
  simp_rw [hm, Fintype.card_prod, Nat.cast_mul]
  ring_nf

theorem deficient_bound (hn : n ≤ 6 * Fintype.card I * Fintype.card A)
    (hη : 0 < η) (h : η ≤ 𝔼 z : Fin 3 ↪ Fin n, score M t z) :
    ((deficient η M (table t e)).dens : ℝ) ≤
      Real.exp (-(η^2/(8*36^2)) * Fintype.card I) := by
  have hp : 0 < n := Fin.pos (e (Classical.arbitrary _))
  have hpos : Fintype.card I ≤ n := by
    let a : A := Classical.arbitrary _
    have hh : Function.Injective (fun i : I => e (0,i,a)) :=
      fun _ _ hi => congrArg (fun p => p.2.1) (e.injective hi)
    simpa using Fintype.card_le_of_injective _ hh
  rw [← expect_indicator_one, deficient_eq]
  have hu := ExchangeMinor.exponential_bound hp (by norm_num : (0:ℝ) < 36)
    (fraction_swap M t e hn) hη ((fraction_mean M t e).symm ▸ h)
  apply hu.trans
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast hpos) (neg_nonpos.mpr (by positivity))

end
end ShuffleCS
