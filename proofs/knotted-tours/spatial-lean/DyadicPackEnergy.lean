/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TrigapProduct

/-! # A finite positive Fourier majorant for r simultaneous inequalities

Use the square of a character sum over a smaller box. The real part
of every summand is at least one half on the event being measured.
-/

namespace DyadicPack

open Trigap Finset Real
open scoped BigOperators

variable {r M : ℕ}

/-- Nonnegative frequencies for the square of the sum. -/
abbrev Window (r M : ℕ) := Fin r → Fin (M/(2*r)+1)

/-- Simultaneous near-integrality of an r-tuple. -/
def Hits (M : ℕ) (x : Fin r → ℝ) : Prop := ∀ i, torus (x i) ≤ 1/(4*(M:ℝ))

/-- Argument of a frequency in the window. -/
noncomputable def argument (x : Fin r → ℝ) (a : Window r M) :=
  2*π * ∑ i, (a i).val * x i

theorem window_mass (hr : 0 < r) :
    ((M:ℝ)/(2*r))^r ≤ Fintype.card (Window r M) := by
  have he : M ≤ 2*r*(M/(2*r)+1) :=
    (Nat.lt_mul_div_succ M (by omega : 0 < 2*r)).le
  unfold Window
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast he

private theorem small_argument {x : Fin r → ℝ}
    (hm : 0 < M) (hx : Hits M x) (a : Window r M) :
    |∑ i, (a i).val * (x i - round (x i))| ≤ 1/8 := by
  let R := ((M/(2*r) : ℕ) : ℝ)
  calc
    _ ≤ ∑ i, |(a i).val * (x i - round (x i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin r, R * (1/(4*(M:ℝ))) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_lt_succ (a i).isLt)) (hx i)
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have ht : R * (2*r) ≤ M := by unfold R; exact_mod_cast Nat.div_mul_le_self M (2*r)
      field_simp
      linarith

theorem cosine_good {x : Fin r → ℝ} (hm : 0 < M) (hx : Hits M x) (a : Window r M) :
    1/2 ≤ cos (argument x a) := by
  let d := ∑ i, (a i).val * (x i - round (x i))
  let k := ∑ i, ((a i).val:ℤ) * round (x i)
  have he : argument x a - (k:ℝ)*(2*π) = 2*π*d := by
    simp only [argument,d,k,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      mul_sub,sum_sub_distrib]
    ring
  rw [← cos_sub_int_mul_two_pi _ k,he,← cos_abs,← cos_pi_div_three]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have hs : |d| ≤ 1/8 := small_argument hm hx a
  linarith [mul_le_mul_of_nonneg_left hs pi_pos.le,pi_pos]

theorem square_identity {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i, ∑ j, cos (g i - g j)) =
      (∑ i, cos (g i))^2 + (∑ i, sin (g i))^2 := by
  simp only [cos_sub,sum_add_distrib,sq,sum_mul_sum]

open scoped Classical in
theorem majorant (hm : 0 < M) (x : Fin r → ℝ) :
    (if Hits M x then (1:ℝ) else 0) * ((Fintype.card (Window r M) : ℝ)/2)^2 ≤
      ∑ a : Window r M, ∑ b : Window r M, cos (argument x a - argument x b) := by
  rw [square_identity]
  split
  next hx =>
    rw [one_mul]
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have hs := sum_le_sum (s := univ) (fun a _ => cosine_good hm hx a)
    rw [sum_const,nsmul_eq_mul,card_univ] at hs
    simpa only [mul_one_div] using hs
  next => rw [zero_mul]; positivity

end DyadicPack
