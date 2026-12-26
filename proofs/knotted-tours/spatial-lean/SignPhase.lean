/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import SignWalsh

/-! # Separation by the phase of the closed-interval proof

The complex phase (x - is)/(x + is) is represented by two real coordinates.
-/

namespace SignWalsh

/-- Real component of the phase. -/
noncomputable def re (s x : ℝ) := (x^2-s^2)/(x^2+s^2)

/-- Imaginary component of the phase. -/
noncomputable def im (s x : ℝ) := -2*x*s/(x^2+s^2)

theorem phase_sq {s : ℝ} (hs : 0 < s) (x : ℝ) : re s x ^ 2 + im s x ^ 2 = 1 := by
  unfold re im
  field_simp
  ring

theorem chord_sq {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (re s x - re s y)^2 + (im s x - im s y)^2 =
      4*s^2*(x-y)^2 / ((x^2+s^2)*(y^2+s^2)) := by
  unfold re im
  field_simp
  ring

/-- Separation holds also when x is on the boundary of the interval. -/
theorem phase_gap {s x y : ℝ} (hs : 0 < s) (hx : |x| ≤ s) (hy : s ≤ |x-y|) :
    2/5 ≤ (re s x - re s y)^2 + (im s x - im s y)^2 := by
  have h₁ : x^2 ≤ s^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h₂ : s^2 ≤ (x-y)^2 := sq_le_sq.mpr ((abs_of_pos hs).trans_le hy)
  have h₃ : y^2 ≤ (2*(x-y))^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh : |y| ≤ |x| + |x-y| := by
      simpa using abs_sub x (x-y)
    linarith
  rw [chord_sq hs, le_div_iff₀ (by positivity)]
  have h₄ := mul_le_mul (show x^2+s^2 ≤ 2*s^2 by linarith)
    (show y^2+s^2 ≤ 5*(x-y)^2 by linarith) (by positivity) (by positivity)
  linarith

end SignWalsh
