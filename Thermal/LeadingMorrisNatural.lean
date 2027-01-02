/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisBeta
public import Thermal.LeadingMorrisRaise

@[expose] public section

/-!
# Integer moments of the squared characteristic polynomial

Raising the holomorphic exponent and then the conjugate exponent gives
two factors which combine to the quotient of consecutive gamma products.
-/

open MeasureTheory Finset MvPolynomial Real Thermal.Weighted

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable {n : ℕ} {γ : ℝ}

/-- Squared absolute value of the characteristic polynomial at one. -/
def magnitude (x : Fin n → Circle) : ℝ := ∏ i, dist (x i) 1 ^ 2

theorem magnitude_nonneg (x : Fin n → Circle) : 0 ≤ magnitude x :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem magnitude_continuous : Continuous (magnitude (n := n)) :=
  continuous_finsetProd _ fun i _ => ((continuous_apply i).dist continuous_const).pow _

/-- Unnormalised moments with respect to the circular interaction measure. -/
def power (ν : Measure Circle) (n : ℕ) (γ s : ℝ) : ℝ :=
  ∫ x, chordProduct x ^ (2 * γ) * magnitude x ^ s ∂Measure.pi (fun _ : Fin n => ν)

private theorem full_norm (a : ℕ) (x : Fin n → Circle) :
    ‖eval (fun i => (x i : ℂ)) (full n a)‖ ^ 2 = magnitude x ^ (a : ℝ) := by
  have he (i : Fin n) : ‖1 - (x i : ℂ)‖ = dist (x i) 1 := by
    rw [dist_comm]
    exact (Complex.dist_eq (↑(1 : Circle)) (x i)).symm
  simp only [full, marks, map_pow, map_prod, map_sub, map_one, eval_X, norm_pow, norm_prod,
    he, magnitude, Real.rpow_natCast, prod_pow, ← pow_mul, mul_comm a]

theorem power_nat (ν : Measure Circle) (n : ℕ) (γ : ℝ) (a : ℕ) :
    power ν n γ a = mixed ν γ n a a := by
  rw [mixed, pairing_self]
  simp_rw [full_norm]
  rfl

private theorem ratio_step (hγ : 0 < γ) (a j : ℕ) :
    ratio (1 + γ * j) ((a : ℝ) + 1) =
      ((a + 1 + γ * j + (a + 1)) / (a + 1 + γ * j)) *
      ((a + 1 + γ * j + a) / (a + 1 + γ * j)) * ratio (1 + γ * j) a := by
  let δ : ℝ := 1 + γ * j
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < δ + a := by positivity
  have hq : 0 < δ + 2 * a := by positivity
  have hr : 0 < δ + 2 * a + 1 := by positivity
  have hi := Gamma_pos_of_pos hp
  have he : (a : ℝ) + 1 + γ * j = δ + a := by unfold δ; ring
  rw [he, ratio, ratio, show 1 + γ * j = δ from rfl,
    show δ + 2 * (a + 1) = δ + 2 * a + 1 + 1 by ring, ← add_assoc δ (a : ℝ) 1,
    Gamma_add_one hr.ne', Gamma_add_one hq.ne', Gamma_add_one hp.ne']
  field_simp
  ring

/-- The integer product formula starts from the unweighted moment of order zero. -/
theorem power_nat_ratio (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (n a : ℕ) :
    power ν n γ a = power ν n γ 0 * ∏ j ∈ range n, ratio (1 + γ * j) a := by
  induction a with
  | zero =>
    have hr (j : ℕ) : ratio (1 + γ * j) 0 = 1 := by
      have hp := Gamma_pos_of_pos (show 0 < 1 + γ * j by positivity)
      simp only [ratio, mul_zero, add_zero, ← sq, div_self (pow_pos hp 2).ne']
    simp [hr]
  | succ a ih =>
    rw [power_nat] at ih
    rw [power_nat, mixed_succ ν hγ, mixed_swap ν γ n (a + 1), mixed_succ ν hγ,
      ih, Nat.cast_succ]
    simp_rw [ratio_step hγ, prod_mul_distrib]
    ring

end Thermal.Stability.Rate.Leading.Morris
