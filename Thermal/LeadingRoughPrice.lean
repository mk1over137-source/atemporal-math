/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRoughPotential
public import Thermal.LeadingTiltEstimate

@[expose] public section

/-!
# Paying for the exceptional mass and the fit together
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {c γ L : ℝ} {w : Window m}

theorem entropy_charge (a : ℝ) {p Z : ℝ} (h : 0 < p) (hZ : 0 < Z) :
    (a + 1) * p ≤ p * log (p / Z) + exp a * Z := by
  have hr := div_pos h hZ
  have ht := log_le_sub_one_of_pos (div_pos (exp_pos a) hr)
  rw [log_div (exp_pos a).ne' hr.ne', log_exp, div_div_eq_mul_div] at ht
  have hm := mul_le_mul_of_nonneg_right ht h.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ h.ne', one_mul] at hm
  linarith only [hm]

/-- Price after incorporating the threshold normalization in the weight. -/
def roughFactor (ν : Measure Circle) (m : ℕ) (c L γ : ℝ) :=
  exp (c + L + threshold (m + 1) γ + 2 * log 2 + 4 * γ * (m + 1 : ℕ) *
    (fitCost ν m + 4 * ((m : ℝ) + 1) * log 4))

theorem Selected.rough_price (s : Selected ν γ c L w)
    (hν : ν.real univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    c * (w.H + w.p) ≤ L * width w.x +
      roughFactor ν m c L γ * capMass ν m γ w.x w.t w.ρ := by
  have hw := s.price
  rcases s.hp.eq_or_lt with hp | hp
  · have d := s.law
    rw [Window.Q, retained, ite_eq_left hp.symm] at d hw
    rw [deficit_intensity γ w.P (same_intensity d s.data)] at hw
    have hz : 0 ≤ capMass ν m γ w.x w.t w.ρ :=
      integral_nonneg (balancedW_nn ν m γ w.x s.data.h0)
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le hz)
    linarith only [hw, s.sub, congrArg (c * ·) hp, congrArg (L * ·) hp]
  obtain ⟨u, v, du, -, -, h⟩ :=
    event_price hν (Nat.succ_pos m) hγ hg s.data s.sub w.meas s.mass hp s.hq
  have d := s.law
  rw [Window.Q, retained, ite_eq_right hp.ne'] at d hw
  have he := same_intensity d du
  have hpot := s.potential hν hm
  have hcongr : circlePotential ν w.u = circlePotential ν u := by
    funext z
    exact integral_congr_ae (he.mono fun t hz => congrArg (· * -log (dist z t)) hz)
  rw [deficit_intensity γ _ he] at hw
  obtain ⟨hz, hi⟩ := h (balancedPool m w.x)
    (fitCost ν m + 4 * ((m : ℝ) + 1) * log 4)
    (balanced_profile ν m s.hx) (balancedPool_mass hν m s.hx) (by
      simpa only [hcongr] using hpot)
  let a := c + L + threshold (m + 1) γ + 2 * log 2 + 4 * γ * (m + 1 : ℕ) *
    (fitCost ν m + 4 * ((m : ℝ) + 1) * log 4)
  have ht := entropy_charge (a + threshold (m + 1) γ) hp hz
  rw [exp_add, mul_assoc] at ht
  unfold capMass balancedW
  rw [integral_const_mul]
  change _ ≤ L * width w.x + exp a * (exp (threshold (m + 1) γ) *
    ∫ y in w.E, weight ν γ (balancedPool m w.x) w.ρ y ∂Measure.pi (fun _ => ν))
  dsimp only [a] at ht ⊢
  linarith only [hw, hi, ht, s.sub]

end Thermal.Stability.Rate.Leading
