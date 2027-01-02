/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEvent

@[expose] public section

/-!
# Passing from subsequences to uniform constants

The event, frame and parameters may vary with the index. It suffices to
recover estimates with fixed constants on arbitrarily late indices of each
sequence, even if the constants depend on that sequence.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate


/-- Local witnesses at a single centred law. -/
def eventAt {n : ℕ} (ν : Measure Circle) (γ c C : ℝ)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) : Prop :=
  ∃ (S : (Fin n → Circle) → ℝ) (w : Circle → ℝ) (E : Set (Fin n → Circle))
    (x H p : ℝ), CircleData ν S w ∧ deficit ν γ S w ≤ deficit ν γ P ρ ∧
    MeasurableSet E ∧ (∫ y in E, S y ∂Measure.pi (fun _ => ν)) = p ∧
    p ≤ 1 / 2 ∧ 1 ≤ x ∧ 0 ≤ H ∧ eventData ν γ c C x H p S w E ∧
    pairing ν ρ ρ ≤ x + C * (1 + p * x)

/-- Sequential form with a separate choice of constants for each sequence. -/
def alongEvents (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∀ (P : ℕ → (Fin n → Circle) → ℝ) (ρ : ℕ → Circle → ℝ),
    (∀ j, admissible ν (P j) (ρ j)) →
    Tendsto (fun j => joint ν γ (P j)) atTop atTop →
    (∀ j, deficit ν γ (P j) (ρ j) < threshold n γ) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ᶠ j in atTop, eventAt ν γ c C (P j) (ρ j)

variable {ν : Measure Circle} {n : ℕ} {γ c C k L x H p : ℝ}
  {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

private theorem relax_event {E : Set (Fin n → Circle)} (hk : k ≤ c) (hl : C ≤ L)
    (hx : 1 ≤ x) (hh : 0 ≤ H) (ev : eventData ν γ c C x H p P ρ E) :
    0 ≤ p ∧ eventData ν γ k L x H p P ρ E := by
  have hc := mul_le_mul_of_nonneg_right hk hh
  have hw : 0 < width x := exp_pos _
  rcases ev with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact ⟨hp.ge, Or.inl ⟨hp, by linarith only [hm, hc, mul_le_mul_of_nonneg_right hl hw.le]⟩⟩
  refine ⟨hp.le, Or.inr ⟨hp, ?_⟩⟩
  intro u hu
  obtain ⟨hmain, σ, hσ, ha, hb, hcap⟩ := hm u hu
  refine ⟨?_, σ, hσ, ha, hb.mono fun _ hz => hz.trans hl, hcap.trans ?_⟩
  · linarith only [hmain, hc, mul_le_mul_of_nonneg_right hl (add_pos hw hp).le]
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hs : 0 < scale γ x := by
    unfold scale width
    split
    · positivity
    split <;> positivity
  exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem eventAt.mono (w : eventAt ν γ c C P ρ) (hk : k ≤ c) (hl : C ≤ L) :
    eventAt ν γ k L P ρ := by
  obtain ⟨S, u, E, x, H, p, a, b, hm, he, hq, hx, h, ev, hb⟩ := w
  obtain ⟨hp, e⟩ := relax_event hk hl hx h ev
  refine ⟨S, u, E, x, H, p, a, b, hm, he, hq, hx, h, e, hb.trans ?_⟩
  have hx' : 0 ≤ x := zero_le_one.trans hx
  exact add_le_add_right (mul_le_mul_of_nonneg_right hl (by positivity)) _

/-- Making the constants uniform is a logical step. No compactness of the
witnesses or continuity in the density is required. -/
theorem eventCuts_iff_alongEvents : eventCuts ν n γ ↔ alongEvents ν n γ := by
  constructor
  · rintro ⟨c, C, T, hc, hC, events⟩ P ρ d diverges gap
    refine ⟨c, C, hc, hC, Eventually.frequently ?_⟩
    filter_upwards [diverges.eventually (eventually_ge_atTop T)] with j hj
    exact events (P j) (ρ j) (d j) hj (gap j)
  intro good
  by_contra fail
  have bad (j : ℕ) : ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ ∧ (j : ℝ) ≤ joint ν γ P ∧ deficit ν γ P ρ < threshold n γ ∧
      ¬ eventAt ν γ (1 / (j + 1 : ℝ)) (j + 1) P ρ := by
    by_contra! h
    exact fail ⟨_, _, j, by positivity, by positivity, h⟩
  choose P ρ hd ht hg no using bad
  have div := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨c, C, hc, _, freq⟩ := good P ρ hd div hg
  have small : ∀ᶠ j : ℕ in atTop, 1 / (j + 1 : ℝ) < c :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hc
  have large : ∀ᶠ j : ℕ in atTop, C ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
  obtain ⟨j, ev, a, b⟩ := (freq.and_eventually (small.and large)).exists
  exact no j (ev.mono a.le (b.trans (le_add_of_nonneg_right zero_le_one)))

theorem sharpOrder_of_alongEvents_trials [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1) (events : alongEvents ν n γ)
    (examples : trials ν n γ) : sharpOrder ν n γ :=
  sharpOrder_of_events_trials hν hn hγ hg (eventCuts_iff_alongEvents.mpr events) examples

end Thermal.Stability.Rate
