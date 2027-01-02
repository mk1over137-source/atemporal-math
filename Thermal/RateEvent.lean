/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePrice
public import Thermal.RateConclude
public import Thermal.RateEntropy

@[expose] public section

/-!
# From estimates on a measurable event to the entropy tail

The comparison law may have been symmetrized or moved. The energy bound
is for the original centred marginal. The exceptional event is for the
comparison law. The main conditional deficit may lose order d + p.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- A width and a defect in a comparison frame. When p vanishes no
conditioning or restricted logarithm is used. -/
def eventData {n : ℕ} (ν : Measure Circle) (γ c C x H p : ℝ)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) (E : Set (Fin n → Circle)) : Prop :=
  let Q y := (1 - p)⁻¹ * Eᶜ.indicator P y
  (p = 0 ∧ threshold n γ + c * H ≤ deficit ν γ P ρ + C * width x) ∨
  (0 < p ∧ ∀ u : Circle → ℝ, CircleData ν Q u →
    threshold n γ + c * H ≤ deficit ν γ Q u + C * (width x + p) ∧
    ∃ σ : Circle → ℝ, Profile ν σ ∧ (∫ z, σ z ∂ν) = n ∧
      (∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ C) ∧
      (∫ y in E, weight ν γ σ ρ y ∂Measure.pi (fun _ => ν)) ≤
        C * (scale γ x + width x ^ γ * (H + p) ^ (1 - γ)))

/-- Sufficient uniform data for the upper estimate. The final pairing is
evaluated in the original centred frame. -/
def eventCuts (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
    admissible ν P ρ → T ≤ joint ν γ P → deficit ν γ P ρ < threshold n γ →
    ∃ (S : (Fin n → Circle) → ℝ) (w : Circle → ℝ) (E : Set (Fin n → Circle))
      (x H p : ℝ), CircleData ν S w ∧ deficit ν γ S w ≤ deficit ν γ P ρ ∧
      MeasurableSet E ∧ (∫ y in E, S y ∂Measure.pi (fun _ => ν)) = p ∧
      p ≤ 1 / 2 ∧ 1 ≤ x ∧ 0 ≤ H ∧ eventData ν γ c C x H p S w E ∧
      pairing ν ρ ρ ≤ x + C * (1 + p * x)

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c C x H p R : ℝ}

/-- An explicit loss for the event estimate, independent of the frame. -/
def eventCost (n : ℕ) (γ C : ℝ) : ℝ :=
  1 + 2 * (|threshold n γ| + log 2) + 4 * γ * n * C

private theorem eventCost_pos (n : ℕ) (hγ : 0 < γ) (hC : 0 < C) :
    0 < eventCost n γ C := by
  have h := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  unfold eventCost
  positivity

private theorem cap_amount (γ : ℝ) (hx : 1 ≤ x) (h : 0 ≤ H) (hp : 0 ≤ p) :
    0 ≤ scale γ x + width x ^ γ * (H + p) ^ (1 - γ) := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hr : 0 < scale γ x := by
    unfold scale width
    split
    · positivity
    split <;> positivity
  exact add_nonneg hr.le (mul_nonneg (rpow_nonneg (exp_pos _).le _)
    (rpow_nonneg (add_nonneg h hp) _))

/-- Pass from an event and its two estimated integrals to the original
scalar charge, allowing a decrease of the deficit in the comparison frame. -/
theorem event_charge (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (hC : 0 < C) (hR : C + eventCost n γ C ≤ R)
    {S : (Fin n → Circle) → ℝ} {w : Circle → ℝ} (d : CircleData ν S w)
    {F : ℝ} (hd : deficit ν γ S w ≤ F) (hf : F ≤ threshold n γ)
    {E : Set (Fin n → Circle)} (hm : MeasurableSet E)
    (he : (∫ y in E, S y ∂Measure.pi (fun _ => ν)) = p) (hq : p ≤ 1 / 2)
    (hx : 1 ≤ x) (h : 0 ≤ H) (ev : eventData ν γ c C x H p S w E) :
    ∃ Z : ℝ, charge γ c R x (threshold n γ - F) H p Z := by
  have hk := eventCost_pos n hγ hC
  have hcr : C ≤ R := (le_add_of_nonneg_right hk.le).trans hR
  have hw : 0 ≤ width x := (exp_pos _).le
  rcases ev with ⟨hp, hb⟩ | ⟨hp, hb⟩
  · rw [hp]
    refine ⟨0, h, le_rfl, le_rfl, fun h0 => h0, ?_,
      mul_nonneg (hC.le.trans hcr) (cap_amount γ hx h le_rfl)⟩
    rw [zero_mul, add_zero, add_zero]
    linarith only [hb, hd, mul_le_mul_of_nonneg_right hcr hw]
  have ha := hd.trans (hf.trans (le_abs_self _))
  obtain ⟨u, v, hu, -, -, hprice⟩ := event_price hν hn hγ hg d ha hm he hp hq
  obtain ⟨hmain, σ, a, hs, hb', hcap⟩ := hb u hu
  obtain ⟨hz, hpen⟩ := hprice σ C a hs hb'
  refine ⟨_, h, hp.le, hz.le, fun _ => hz, ?_,
    hcap.trans (mul_le_mul_of_nonneg_right hcr (cap_amount γ hx h hp.le))⟩
  unfold eventCost at hR
  linarith only [hmain, hpen, hd, mul_le_mul_of_nonneg_right hR hp.le,
    mul_le_mul_of_nonneg_right hcr hw]

/-- This implication does not require the sharp comparison of the joint
and marginal entropies. The proved additive bound is sufficient. -/
theorem cuts_of_events (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (events : eventCuts ν n γ) : cuts ν n γ := by
  obtain ⟨c, C, T, hc, hC, h⟩ := events
  obtain ⟨B, hB, budget⟩ := law_budget ν hn hγ hg.le (threshold n γ)
  let R := C + eventCost n γ C + B
  have hk := eventCost_pos n hγ hC
  have hr : C + eventCost n γ C ≤ R := le_add_of_nonneg_right hB.le
  refine ⟨c, R, T, hc, (add_pos hC hk).trans_le hr, ?_⟩
  intro P ρ d hT hF
  obtain ⟨S, w, E, x, H, p, a, ha, hm, he, hq, hx, hH, ev, hb⟩ := h P ρ d hT hF
  obtain ⟨Z, hz⟩ := event_charge hν hn hγ hg hC hr a ha hF.le hm he hq hx hH ev
  refine ⟨x, H, p, Z, hx, hz, ?_⟩
  have high : joint ν γ P ≤ pairing ν ρ ρ + B := (budget P ρ d.1).2 hF.le
  have hp := hz.2.1
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hcr : C ≤ R := (le_add_of_nonneg_right hk.le).trans hr
  have hj := mul_le_mul_of_nonneg_right hcr (mul_nonneg hp hx')
  unfold R at hj ⊢
  linarith only [high, hb, hj, hk]

theorem sharpOrder_of_events_trials (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (events : eventCuts ν n γ) (examples : trials ν n γ) :
    sharpOrder ν n γ :=
  sharpOrder_of_cuts_trials hγ hg (cuts_of_events hν hn hγ hg events) examples

end Thermal.Stability.Rate
