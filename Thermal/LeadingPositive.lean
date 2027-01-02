/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# Signs on the three ranges and continuity of the entropy offset
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {γ : ℝ}

/-- The weight for zero labels on the singleton side is positive. -/
theorem missing_pos (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hg : γ < 1 / 2) :
    0 < missing n γ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith
  have hm' : 0 ≤ (n : ℝ) - 1 - 1 := by linarith
  have h := Gamma_pos_of_pos (show 0 < 1 + (n : ℝ) * γ by positivity)
  have h₁ := Gamma_pos_of_pos (show 0 < 1 - 2 * γ by linarith)
  have h₂ := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 1 - γ by linarith)
  have h₄ := Gamma_pos_of_pos (show 0 < 1 + ((n : ℝ) - 1 - 1) * γ by positivity)
  unfold missing
  dsimp only
  positivity

/-- The weight for two labels on the singleton side is positive. -/
theorem extra_pos (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hg : γ < 1 / 2) :
    0 < extra n γ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith
  have h : 0 < cos (π * γ) := by
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith [pi_pos]) (mul_nonneg pi_pos.le hγ)
    · nlinarith [mul_lt_mul_of_pos_left hg pi_pos]
  exact div_pos (rpow_pos_of_pos hm _) (mul_pos two_pos h)

/-- Positivity of the integral factor inside the upper range. -/
theorem belt_pos (hn : 2 ≤ n) (hγ : 1 / 2 < γ) (hg : γ < 1) :
    0 < belt n γ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith
  have hz : 0 < 1 - 1 / (2 * γ) := by
    rw [sub_pos, div_lt_iff₀ (show 0 < 2 * γ by linarith)]
    linarith
  have h := Gamma_pos_of_pos hz
  have h₂ := Gamma_pos_of_pos (mul_pos two_pos hz)
  have h₁ : 0 < 1 - γ := sub_pos.mpr hg
  unfold belt
  dsimp only
  positivity

/-- The entropy correction extends continuously to zero half-temperature. -/
theorem offset_continuousAt (n : ℕ) (hγ : 0 ≤ γ) :
    ContinuousAt (offset n) γ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    unfold offset
    simp only [Nat.cast_zero, zero_mul, div_zero, log_zero]
    fun_prop
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have h (a : ℝ) (ha : 0 ≤ a) :
      ContinuousAt (fun u : ℝ => Gamma (1 + u * a)) γ ∧ 0 < Gamma (1 + γ * a) := by
    have h₁ : 0 < 1 + γ * a := by positivity
    refine ⟨?_, Gamma_pos_of_pos h₁⟩
    have h₂ : ContinuousAt Gamma (1 + γ * a) :=
      (differentiableAt_Gamma fun i => ne_of_gt
        (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg i)) h₁)).continuousAt
    exact h₂.comp_of_eq (show ContinuousAt (fun u : ℝ => 1 + u * a) γ by fun_prop) rfl
  obtain ⟨hc, hp⟩ := h n hn'.le
  obtain ⟨hc', hp'⟩ := h ((n : ℝ) - 1) hm
  have h₁ := h 1 zero_le_one
  simp only [mul_one] at h₁
  have hb := (continuousAt_const (y := (n : ℝ))).mul h₁.1
  have hb' := mul_pos (mul_pos hn' h₁.2) hp'
  have hh := (hc.div (hb.mul hc') hb'.ne').log (div_pos hp hb').ne'
  unfold offset
  refine hh.sub ?_
  fun_prop

/-- Positive widths give positive matched values once x itself is positive. -/
theorem profile_pos (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hg : γ < 1) {x : ℝ} (hx : 0 < x) :
    0 < profile n γ x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith
  unfold profile width
  split_ifs with hs he
  · refine mul_pos (add_pos (missing_pos hn hγ hs) (extra_pos hn hγ hs)) ?_
    rw [sub_pos, exp_lt_exp]
    nlinarith
  · positivity
  · have h := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm he)
    refine mul_pos (belt_pos hn h hg) ?_
    rw [sub_pos, exp_lt_exp]
    nlinarith

/-- All three fixed-parameter leading coefficients are positive. -/
theorem leading_pos (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hg : γ < 1) : 0 < leading n γ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith
  unfold leading
  split_ifs with hs he
  · exact mul_pos (add_pos (missing_pos hn hγ hs) (extra_pos hn hγ hs)) (exp_pos _)
  · positivity
  · exact mul_pos (belt_pos hn (lt_of_le_of_ne (not_lt.mp hs) (Ne.symm he)) hg) (exp_pos _)

end Thermal.Stability.Rate.Leading
