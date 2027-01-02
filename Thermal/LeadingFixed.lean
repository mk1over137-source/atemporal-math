/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingPositive

@[expose] public section

/-!
# Fixed-parameter limit of the matched prediction
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Away from the transition, division by the slower exponential kills the faster one. -/
private theorem tendsto_shifted_exp_difference {a b : ℝ} (hab : a < b) (C k : ℝ) :
    Tendsto (fun t : ℝ => C * (exp (-a * (t - k)) - exp (-b * (t - k))) / exp (-a * t))
      atTop (𝓝 (C * exp (a * k))) := by
  have h : Tendsto (fun t : ℝ => exp ((a - b) * t + b * k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hab)))
  have h' := (h.const_sub (exp (a * k))).const_mul C
  rw [sub_zero] at h'
  refine h'.congr' (.of_forall fun t => ?_)
  dsimp only
  rw [mul_div_assoc, sub_div, ← exp_sub, ← exp_sub,
    show -a * (t - k) - -a * t = a * k by ring,
    show -b * (t - k) - -a * t = (a - b) * t + b * k by ring]

/-- At the transition the linear factors have ratio tending to one. -/
private theorem tendsto_shifted_critical (C k : ℝ) :
    Tendsto (fun t : ℝ => C * ((t - k) * width (t - k)) / ((1 + t) * width t))
      atTop (𝓝 (C * exp (k / 2))) := by
  have h : Tendsto (fun t : ℝ => (1 + k) / (1 + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h' := ((h.const_sub 1).mul_const (exp (k / 2))).const_mul C
  rw [sub_zero, one_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [mul_div_assoc, mul_div_mul_comm, width, width, ← exp_sub,
    show -(t - k) / 2 - -t / 2 = k / 2 by ring,
    show t - k = 1 + t - (1 + k) by ring, sub_div, div_self (by positivity : 1 + t ≠ 0)]

/-- For each fixed parameter, the prediction gives the coefficient of the original scale. -/
theorem tendsto_prediction_div_scale (n : ℕ) (γ : ℝ) :
    Tendsto (fun t => prediction n γ t / scale γ t) atTop (𝓝 (leading n γ)) := by
  have hw (x : ℝ) : -(1 / 2 : ℝ) * x = -x / 2 := by ring
  unfold prediction profile scale leading
  split_ifs with hs he
  · simpa only [width, hw] using
      tendsto_shifted_exp_difference hs (missing n γ + extra n γ) (offset n γ)
  · exact tendsto_shifted_critical _ _
  · have hg := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm he)
    simpa only [width, hw, one_div_mul_eq_div] using
      tendsto_shifted_exp_difference hg (belt n γ) (offset n γ)

/-- Fixed-parameter limit of the quotient by the three original orders. -/
theorem fixed_of_compact (ν : Measure Circle) (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : 0 < γ) (hg : γ < 1) (h : compactLimit ν n γ γ) :
    fixedLimit ν n γ := by
  refine ⟨leading_pos hn hγ.le hg, ?_⟩
  have hrel : Tendsto (fun t => sSup (gaps ν n γ t) / prediction n γ t) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨T, hT⟩ := h ε hε
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [Real.dist_eq]
    exact (hT n hn le_rfl γ ⟨le_rfl, le_rfl⟩ t ht).2.2.2
  have hlim := hrel.mul (tendsto_prediction_div_scale n γ)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  obtain ⟨T, hT⟩ := h 1 one_pos
  filter_upwards [eventually_ge_atTop T] with t ht
  exact div_mul_div_cancel₀ (hT n hn le_rfl γ ⟨le_rfl, le_rfl⟩ t ht).2.2.1.ne'

end Thermal.Stability.Rate.Leading
