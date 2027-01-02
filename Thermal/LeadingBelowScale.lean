/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrack

@[expose] public section

/-!
# Relative scale in the lower range

The ratio of the width to the budget vanishes even for sequences
approaching the critical exponent from above.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

omit [ν.IsHaarMeasure] in
theorem Track.width_negligible (a : Track ν γ w g c L C) (hg : g ≤ 1 / 2) (A : ℝ) :
    Tendsto (fun j => A * width (w j).x / budget γ w j) atTop (𝓝 0) := by
  have h := width_div_profile (Nat.succ_le_succ a.hm) a.hg.le hg a.param a.depth
    ((a.param.eventually_const_lt a.hg).mono fun _ h => h.le)
  simpa only [budget, mul_zero, ← mul_div_assoc] using h.const_mul A

theorem below_factor (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ (R * R) ^ (m + 1) < 1 + ε := by
  have h : Continuous (fun R : ℝ => (R * R) ^ (m + 1)) := by fun_prop
  have h₁ : ((1 : ℝ) * 1) ^ (m + 1) < 1 + ε := by simpa using hε
  exact (eventually_mem_nhdsWithin.and
    ((h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))).eventually
      (gt_mem_nhds h₁))).exists

theorem below_nominal (a : Track ν γ w g c L C) (hg : g ≤ 1 / 2)
    {R ε : ℝ} (hr : (R * R) ^ (m + 1) < 1 + ε) (D : ℝ) :
    ∀ᶠ j in atTop,
      (R * R) ^ (m + 1) * capMass ν m (γ j) (w j).x (w j).t (balancedPool m (w j).x) +
      D * width (w j).x ≤ (1 + ε) * budget γ w j := by
  have h := Cap.cap_limit a.mass a.hm γ _ (fun j => (w j).t) g a.hg hg a.param a.depth
    (Eventually.of_forall fun j => (a.sel j).ht)
  have hd := (h.const_mul ((R * R) ^ (m + 1))).add (a.width_negligible hg D)
  rw [mul_one, add_zero] at hd
  filter_upwards [hd.eventually_lt_const hr, a.pos] with j hj hp
  rw [← div_le_iff₀ hp, add_div, mul_div_assoc]
  exact hj.le

end Thermal.Stability.Rate.Leading
