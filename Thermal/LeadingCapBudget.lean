/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingWidth

@[expose] public section

/-!
# Nominal prices on each side of the critical parameter
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem fixed_budget (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j)) {b : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) :
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop,
      capMass ν m b (w j).x (w j).t (balancedPool m (w j).x) ≤ C * budget γ w j := by
  obtain ⟨A, ha, a⟩ := fixed_cap_price hν m hb hb'.le
  obtain ⟨D, hd, d⟩ := width_budget hm hg hl hγ hx
  refine ⟨exp (threshold (m + 1) b) * (A * D), by positivity, ?_⟩
  filter_upwards [hx.eventually a, d] with j aj dj
  unfold capMass balancedW
  rw [integral_const_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((aj _ (s j).ht).trans (mul_le_mul_of_nonneg_left dj ha.le))
    (exp_pos _).le

theorem cap_budget (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j)) :
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop,
      capMass ν m (γ j) (w j).x (w j).t (balancedPool m (w j).x) ≤ C * budget γ w j := by
  rcases le_or_gt g (1 / 2) with h | h
  · have hc := Cap.cap_limit hν hm γ _ (fun j => (w j).t) g hg h hγ hx
      (Eventually.of_forall fun j => (s j).ht)
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds one_lt_two), budget_pos hm hg hl hγ hx]
      with j hj hp
    exact (div_le_iff₀ hp).mp hj.le
  obtain ⟨b, hb, hb'⟩ := exists_between h
  obtain ⟨a, ha, ha'⟩ := exists_between hb'
  have hb0 : 0 ≤ b := by linarith only [hb]
  obtain ⟨A, hA, hp⟩ := compare_exponents m hb0 ha (ha'.trans hl) one_pos
  obtain ⟨C, hC, hu⟩ := unit_budget hν hm hg hl hγ hx s
  obtain ⟨D, hD, hd⟩ := fixed_budget hν hm hg hl hγ hx s hb (hb'.trans hl)
  refine ⟨A * C + D, by positivity, ?_⟩
  filter_upwards [hu, hd, hγ.eventually (Icc_mem_nhds ha' hl)] with j hj hj' hj''
  have d := balanced_profile ν m (s j).hx
  have he := integrated_comparison (w j).meas d (s j).hx hb0 (ha.le.trans hj''.1) hj''.2
    (hp hj''.1 hj''.2 d.nn)
  rw [one_mul] at he
  rw [add_mul, mul_assoc]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hj hA.le) hj')

end Thermal.Stability.Rate.Leading
