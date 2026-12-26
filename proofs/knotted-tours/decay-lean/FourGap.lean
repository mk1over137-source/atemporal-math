/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourProduct
import FourMoments
import FourWidth
import FourUnit
import FourCos

/-! # Explicit gap for one product of four difference sums -/
namespace FourWalk
open scoped BigOperators
noncomputable section

theorem T_bound (m : ℕ) (u : ℝ) :
    T m u ≤ 1 - (2*Real.pi*u*(m:ℝ)^2)^2 / 128 + (2*Real.pi*u*(m:ℝ)^2)^4 / 8 := by
  let a := 2*Real.pi*u
  have h (w : Quad m) :
      Real.cos (a*product w) ≤ 1 - (a^2/8)*product w^2 + (a^4/8)*product w^4 := by
    apply (cos_upper _).trans
    exact le_of_eq (by ring)
  have ht := Finset.expect_le_expect (s := Finset.univ) fun w _ => h w
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect,← Finset.mul_expect,
    product_moment,walk_two,product_moment] at ht
  have h0 : 0 ≤ 𝔼 w : Sample m, walk w ^ 4 :=
    Finset.expect_nonneg fun w _ => by positivity
  refine ht.trans ?_
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (walk_four m) 4)
    (by positivity : 0 ≤ a^4 / 8)
  apply (add_le_add_right he _).trans
  unfold a
  exact le_of_eq (by ring)

private theorem numeric_gap {a : ℝ} (hl : 1/1024 ≤ a) (hh : a ≤ 1/32) :
    1 - a^2/128 + a^4/8 ≤ 1 - 1/268435456 := by
  have h₀ : 0 ≤ a := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num) hl 2
  have h₂ := pow_le_pow_left₀ h₀ hh 2
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

/-- A single numerical gap works throughout the punctured half-period. -/
theorem T_gap {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/2) :
    T (width u) u ≤ 1 - 1/268435456 := by
  rcases le_total (1/256) u with h|h
  · rw [width_unit h]
    exact (T_one hu.le hh).trans (by linarith only [pow_le_pow_left₀ (by norm_num) h 2])
  obtain ⟨hl,hg⟩ := width_bounds hu h
  apply (T_bound _ _).trans
  have h₀ : 0 ≤ u * (width u:ℝ)^2 := by positivity
  apply numeric_gap
  · linarith only [hl,mul_le_mul_of_nonneg_right Real.pi_gt_three.le h₀]
  · linarith only [hg,mul_le_mul_of_nonneg_right Real.pi_lt_four.le h₀]

end
end FourWalk
