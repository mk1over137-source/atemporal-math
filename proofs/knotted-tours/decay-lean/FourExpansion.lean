/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourChange
import FourMissing
import FourMultilinear

/-! # Eliminating every term which misses a window -/
open ShuffleCS
namespace FourWalk
noncomputable section
variable {g m : ℕ}

/-- One signed product per group plus an arbitrary finite sum of terms
each missing at least one role. -/
def Expansion (b : ℝ) (f : Input g m → ℝ) : Prop :=
  ∃ (a : Fin g → ℝ) (r : ℕ) (e : Fin r → Input g m → ℝ),
    (∀ i, a i = 1 ∨ a i = -1) ∧
    (∀ i, ∃ j, ∀ x y : Input g m, (∀ k, k ≠ j → x k = y k) → e i x = e i y) ∧
    ∀ x, f x = b * (∑ i, a i * ∏ j : Fin 4, weight i (x j)) + ∑ i, e i x

private theorem change_sum {ι : Type} [Fintype ι] (f : ι → Input g m → ℝ) (p : Both g m) :
    change (fun x => ∑ i, f i x) p = ∑ i, change (f i) p := cube_sum f p

theorem Expansion.blocks {b : ℝ} {f : Input g m → ℝ} (h : Expansion b f) : Blocks b f := by
  obtain ⟨a,r,e,ha,hm,he⟩ := h
  refine ⟨a,ha,?_⟩
  intro p
  have hz (i : Fin r) : change (e i) p = 0 := by
    obtain ⟨j,hj⟩ := hm i
    exact missing _ j hj p
  change FourWalk.change f p = _
  rw [funext he,change_add,change_sum e]
  simp only [hz, Finset.sum_const_zero,add_zero]
  rw [change_smul, change_sum (fun i x => a i * ∏ j : Fin 4, weight i (x j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [change_smul,FourWalk.change,pure_term (fun _ => weight i)]
  simp_rw [weight_diff]

end
end FourWalk
