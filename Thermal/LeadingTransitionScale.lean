/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapZeroMass
public import Thermal.LeadingTrialScale

@[expose] public section

/-!
# The transition integral in the transported frame
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {m n : ℕ} {g x d a b : ℝ}

/-- Angular mass before multiplying by the width to the power twice the parameter. -/
def core (g d : ℝ) := ∫ s in d..1, s ^ (-2 * g)

/-- Cumulative mass after shifting the left endpoint by the width. -/
def area (g d t : ℝ) := ∫ s in d..d + t, s ^ (-2 * g)

theorem powers_cont (g : ℝ) (ha : 0 < a) : ContinuousOn (fun s => s ^ (-2 * g)) (Icc a b) :=
  continuousOn_id.rpow_const fun _ hs => Or.inl (ha.trans_le hs.1).ne'

theorem powers_int (g : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s => s ^ (-2 * g)) volume a b :=
  (show ContinuousOn (fun s => s ^ (-2 * g)) (uIcc a b) from
    powers_cont g (lt_min ha hb)).intervalIntegrable

theorem powers_pos (g : ℝ) (ha : 0 < a) (hb : a < b) :
    0 < ∫ s in a..b, s ^ (-2 * g) :=
  intervalIntegral.integral_pos hb (powers_cont g ha)
    (fun _ hs => rpow_nonneg (ha.trans hs.1).le _)
    ⟨a, left_mem_Icc.mpr hb.le, rpow_pos_of_pos ha _⟩

theorem area_pos (g : ℝ) (hd : 0 < d) : 0 < area g d π :=
  powers_pos g hd (lt_add_of_pos_right d pi_pos)

theorem width_lt (hx : 0 < x) : width x < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

theorem core_pos (g : ℝ) (hx : 0 < x) : 0 < core g (width x) :=
  powers_pos g (exp_pos _) (width_lt hx)

theorem width_power (g x : ℝ) :
    exp (-g * x) * width x ^ (-2 * g + 1) = width x := by
  rw [width, Real.rpow_def_of_pos (exp_pos _), log_exp, ← exp_add]
  congr 1
  ring

theorem core_displacement (g x : ℝ) :
    (1 - 2 * g) * (exp (-g * x) * core g (width x)) = exp (-g * x) - width x := by
  by_cases he : g = 1 / 2
  · subst g
    rw [width, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    ring
  have h₁ : 0 ∉ uIcc (width x) (1 : ℝ) := fun h =>
    (lt_min (show 0 < width x from exp_pos _) one_pos).not_ge h.1
  have hv : -2 * g + 1 ≠ 0 := by intro e; apply he; linarith
  rw [core, integral_rpow (.inr ⟨show -2 * g ≠ -1 by intro e; apply he; linarith, h₁⟩), Real.one_rpow,
    show 1 - 2 * g = -2 * g + 1 by ring, mul_left_comm, mul_div_cancel₀ _ hv,
    mul_sub, mul_one, width_power]

theorem core_at_half (x : ℝ) : core (1 / 2) (width x) = x / 2 := by
  have h₁ : 0 ∉ uIcc (width x) (1 : ℝ) := fun h =>
    (lt_min (show 0 < width x from exp_pos _) one_pos).not_ge h.1
  simp_rw [core, show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [integral_inv h₁, one_div, log_inv, width, log_exp]
  ring

theorem profile_core (n : ℕ) (g x : ℝ) :
    profile n g x = 2 * matchedSlope n g * (exp (-g * x) * core g (width x)) := by
  rw [profile, matchedSlope]
  split_ifs with h he
  · rw [← core_displacement]
    ring
  · subst g
    rw [core_at_half, width, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    ring
  rw [← neg_sub, ← core_displacement]
  ring

end Thermal.Stability.Rate.Leading.Transition
