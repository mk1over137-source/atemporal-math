/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase
import TrigapFactor

/-! # Fold the four-walk frequency to its distance from an integer -/

namespace FourWalk
open Real

private theorem integral_walk {m : ℕ} (w : Sample m) :
    ∃ z : ℤ, walk w = z := by
  refine ⟨∑ i, ((if (w i).1 then 1 else 0) - (if (w i).2 then 1 else 0)),?_⟩
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold delta
  split_ifs <;> norm_num

private theorem integral_product {m : ℕ} (w : Quad m) :
    ∃ z : ℤ, product w = z := by
  obtain ⟨a,ha⟩ := integral_walk w.1
  obtain ⟨b,hb⟩ := integral_walk w.2.1
  obtain ⟨c,hc⟩ := integral_walk w.2.2.1
  obtain ⟨d,hd⟩ := integral_walk w.2.2.2
  exact ⟨a*b*c*d, by simp [product,ha,hb,hc,hd]⟩

/-- Integral sample products give unit period. Evenness then allows folding
to the distance from the nearest integer. -/
theorem T_fold (m : ℕ) (u : ℝ) : T m u = T m |u - (round u : ℝ)| := by
  apply Finset.expect_congr rfl
  intro w _
  obtain ⟨z,hz⟩ := integral_product w
  rw [hz]
  have h : cos (2*π*u*z) = cos (2*π*(u-(round u:ℝ))*z) := by
    rw [show 2*π*(u-(round u:ℝ))*z = 2*π*u*z - ((round u*z:ℤ):ℝ)*(2*π) by
      push_cast
      ring, cos_sub_int_mul_two_pi]
  rw [h]
  rcases abs_choice (u - (round u : ℝ)) with e|e
  · rw [e]
  rw [e,mul_neg,neg_mul,cos_neg]

end FourWalk
