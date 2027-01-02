/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingWindow

@[expose] public section

/-!
# Capture of every escaping sequence at arbitrarily small error
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a b : ℝ}

/-- At fixed temperature endpoints all fitting constants are chosen before
the accuracy and the lower bound on log depth. -/
theorem capture (hν : ν.real univ = 2 * π) (hm : 0 < m) (ha : 0 < a) (hb : b < 1) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ X ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ γ ∈ Icc a b, ∀ P : (Fin (m + 1) → Circle) → ℝ, ∀ ρ : Circle → ℝ,
        deficit ν γ P ρ ≤ threshold (m + 1) γ → splitAt ν γ δ P ρ →
        ∃ w : Window m, Selected ν γ c L w ∧ X ≤ w.x ∧
          poolError ν m (width w.x) w.ρ ≤ ε ∧ returnsFits ν P w.P ∧
          deficit ν γ w.P w.ρ ≤ deficit ν γ P ρ := by
  obtain ⟨c, L, e, hc, hL, he, hq, fit⟩ := selected_fit_compact hν hm ha hb
  refine ⟨c, L, hc, hL, ?_⟩
  intro X hX ε hε
  obtain ⟨δ, hd, hk, hw, -⟩ := split_accuracy m X (lt_min he hε)
  obtain ⟨hk₁, hk₂⟩ := lt_min_iff.mp hk
  refine ⟨δ, hd, ?_⟩
  rintro γ hγ P ρ hf ⟨Q, v, d, dv, hv, ret, hp, sp⟩
  obtain ⟨x, hx, rfl⟩ := sp.depth hp hw
  have h₁ := hX.trans hx
  have h₂ : width x ≤ 1 := exp_le_one_iff.mpr (by linarith only [h₁])
  obtain ⟨hj, hp'⟩ := sp.bounds hν hp h₂ dv
  obtain ⟨t, ht, ht', test⟩ :=
    fit γ hγ _ Q v hp h₂ dv (hv.trans hf) (hj.trans_lt hk₁)
  have hs := hp' t ht ht'
  have hE := measurable_badCount (m + 1)
    (show MeasurableSet (Metric.ball (1 : Circle) t) from Metric.isOpen_ball.measurableSet)
  have hn := setIntegral_nonneg (μ := configBase ν (m + 1)) (f := Q) hE (fun y _ => dv.hp y)
  have ht₀ := hs.trans_lt hk₁
  obtain ⟨u, H, α, β, du, hH, hj', hα, hβ, ha', hb', hf', hsum, ax, pr⟩ :=
    test _ rfl hn ht₀
  exact ⟨⟨Q, v, u, x, t, _, H, α, β⟩, ⟨dv, hv.trans hf, h₁, ⟨ht, ht'⟩, rfl,
    hn, ht₀.le.trans hq, du, hH, hj', hα, hβ, ha', hb', hf', hsum, ax, pr⟩, hx,
    (le_add_of_nonneg_right (by positivity)).trans (hj.trans hk₂.le), ret, hv⟩

end Thermal.Stability.Rate.Leading
