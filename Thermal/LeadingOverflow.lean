/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingExcess

@[expose] public section

/-!
# Selecting the coordinates on which the fitted density is exceeded
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {K : ℝ}

theorem overflow (hν : ν.real univ = 2 * π) (hm : 0 < m) (hk : 1 < K) :
    ∃ A > (0 : ℝ), ∀ {γ c L : ℝ} {w : Window m}, Selected ν γ c L w →
      ∃ U : Set Circle, MeasurableSet U ∧ (∫ z in U, w.ρ z ∂ν) ≤ A * (w.H + w.p) ∧
        ∀ z ∉ U, w.ρ z ≤ K * w.σ z := by
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  have ht := tilt_gap_pos hk
  have hp := log_pos hk
  have h₀ := zero_lt_one.trans hk
  let D := K * log K - K + 1
  refine ⟨K * (1 + log K * N) / D, div_pos (by positivity) ht, ?_⟩
  intro γ c L w s
  let U := {z | K * w.σ z < w.ρ z}
  have hc : Continuous w.σ := pool_continuous m s.ha s.hb
  have hs : ∀ z, 0 < w.σ z := pool_pos m s.ha s.hb
  have hU : MeasurableSet U := measurableSet_lt (measurable_const.mul hc.measurable) s.data.hρ
  refine ⟨U, hU, ?_, fun z hz => le_of_not_gt hz⟩
  have hn := Nat.succ_pos m
  have hi : (∫ z, w.σ z ∂ν) = N := by simpa [Window.σ, N] using pool_mass hν m s.ha s.hb
  have h := mass_on_excess hk (profile_of_law hn s.law) (s.data.density_integrable hn)
    hc hs (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    s.law.mass_eq s.data.mass_eq hi s.hp s.density hU (fun _ h => le_of_lt h)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm _ D]
  refine h.trans ?_
  have he : relative ν w.u w.σ + log K * (N * w.p) ≤ (1 + log K * N) * (w.H + w.p) := by
    linarith only [s.entropy hm, s.hp, mul_nonneg (mul_pos hp hN).le s.hh]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he h₀.le

end Thermal.Stability.Rate.Leading
