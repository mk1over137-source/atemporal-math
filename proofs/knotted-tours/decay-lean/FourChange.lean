/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourDecay

/-! # Surviving terms in a mixed difference -/
open scoped BigOperators
namespace FourWalk
open ShuffleCS
noncomputable section

variable {g m : ℕ}

/-- Four-term differences for fixed group and window sizes. -/
def change (f : Input g m → ℝ) (p : Both g m) : ℝ :=
  cube (X := fun _ : Fin 4 => Bits g m) f p

theorem change_add (f h : Input g m → ℝ) (p : Both g m) :
    change (fun x => f x + h x) p = change f p + change h p := by
  simp only [change,cube]
  abel

theorem change_smul (c : ℝ) (f : Input g m → ℝ) (p : Both g m) :
    change (fun x => c * f x) p = c * change f p := by
  simp only [change,cube,mul_sub]

/-- Bit sum in one window. -/
def weight (i : Fin g) (x : Bits g m) : ℝ := ∑ k, if x i k then 1 else 0

theorem weight_diff (i : Fin g) (x y : Bits g m) :
    weight i x - weight i y = ∑ k, delta (x i k,y i k) := by
  simp [weight,delta,Finset.sum_sub_distrib]

end
end FourWalk
