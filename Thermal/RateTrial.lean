/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateComponent
public import Thermal.RateUpper

@[expose] public section

/-!
# Centring two cores without assuming any entropy in the new frame

Only the gain and two retained pieces are required of the raw law.
They need to be constructed separately for the different regimes.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Topology

/-- An uncentred sample with two narrow cores. The second alternative
uses their squared hyperbolic secant and does not require opposite poles. -/
def rawTrial (ν : Measure Circle) (n : ℕ) (γ c C x : ℝ) : Prop :=
  ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) (a b : ℂ) (m : ℝ),
    CircleData ν P ρ ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
    ((b = -a ∧ 1 - ‖a‖ ≤ width x) ∨ separation a b ≤ exp (-x)) ∧
    0 ≤ m ∧ m ≤ 1 ∧ 1 - m ≤ C * scale γ x ∧ retains ν ρ a b m C ∧
    1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ - deficit ν γ P ρ)

/-- Lower input without an entropy estimate or a moment constraint. -/
def rawTrials (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, T ≤ x → rawTrial ν n γ c C x

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c C x B : ℝ}

/-- The amount of logarithmic depth lost by an exceptional mass on the
scale of the tail goes to zero. -/
theorem scale_decay (hγ : 0 < γ) :
    Tendsto (fun x => scale γ x * x) atTop (𝓝 0) := by
  have he (b : ℝ) (hb : 0 < b) :
      Tendsto (fun x : ℝ => exp (-b * x) * x) atTop (𝓝 0) := by
    simpa only [rpow_one, mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
  by_cases hg : γ < 1 / 2
  · simpa only [scale, ite_eq_left hg] using he γ hγ
  have hh := he (1 / 2) (by norm_num)
  by_cases eq : γ = 1 / 2
  · have hk := hh.add (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 2) (by norm_num))
    rw [add_zero] at hk
    refine hk.congr' (.of_forall fun y => ?_)
    dsimp only
    rw [rpow_two, scale, ite_eq_right hg, ite_eq_left eq, width,
      show -(1 / 2 : ℝ) * y = -y / 2 by ring]
    ring
  refine hh.congr' (.of_forall fun y => ?_)
  dsimp only
  rw [scale, ite_eq_right hg, ite_eq_right eq, width, show -(1 / 2 : ℝ) * y = -y / 2 by ring]

/-- The pointwise Gibbs subdensity test supplies the gain in a raw trial. -/
theorem rawTrial_of_weight (hn : 0 < n) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {P : (Fin n → Circle) → ℝ} {ρ σ : Circle → ℝ} {a : ℂ} {m Z : ℝ}
    (d : CircleData ν P ρ) (ha : ‖a‖ < 1) (hw : 1 - ‖a‖ ≤ width x)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 1 - m ≤ C * scale γ x)
    (h : retains ν ρ a (-a) m C) (s : Profile ν σ) (r : LogReference ν ρ σ)
    (hs : (∫ z, ρ z ∂ν) = ∫ z, σ z ∂ν) (hZ : 0 < Z)
    (hu : ∀ᵐ y ∂Measure.pi (fun _ => ν), Z * P y ≤ weight ν γ σ σ y)
    (hz : 1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ) * Z) :
    rawTrial ν n γ c C x := by
  refine ⟨P, ρ, a, -a, m, d, ha, by rwa [norm_neg], Or.inl ⟨rfl, hw⟩, hm, hm', ht,
    h, hz.trans ?_⟩
  rw [← exp_log hZ, ← exp_add, exp_le_exp]
  linarith only [subdensity_test hn hγ hg d s r s.mass hs hZ hu]

/-- Account for the normalizations of the marginal entropy and the
retained cores, and the supplied bound on the marginal versus joint gap. -/
def trialCost (ν : Measure Circle) (n : ℕ) (C B : ℝ) : ℝ :=
  C + |B + n * log ((n : ℝ) / (2 * π)) +
    (3 + (C + C) * log 4) * ν.real Set.univ + log 4|

/-- The same gain at a centred law, with a uniform additive entropy cost. -/
theorem rawTrial.center (t : rawTrial ν n γ c C x) (hn : 0 < n)
    (hC : 0 < C) (hx : 0 ≤ x) (hs : scale γ x * x ≤ 1)
    (budget : ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → marginal ν n ρ ≤ joint ν γ P + B) :
    ∃ (Q : (Fin n → Circle) → ℝ) (w : Circle → ℝ), admissible ν Q w ∧
      x - trialCost ν n C B ≤ joint ν γ Q ∧
      1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ - deficit ν γ Q w) := by
  obtain ⟨P, ρ, a, b, m, d, ha, hb, hw, hm, hm', ht, h, gain⟩ := t
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨u, hu, hu'⟩ := exists_density_center (d.density_integrable hn) d.h0
  obtain ⟨e, hd⟩ := d.move hn γ hu
  refine ⟨_, _, ⟨e, (moved_moment hu ρ ν).trans hu'⟩, ?_, by rwa [hd]⟩
  have h₁ := h.moved_entropy hu ha hb hw hm hm' (profile_of_law hn e)
  have h₂ := budget _ _ e
  unfold marginal at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht hx
  have h₄ := mul_le_mul_of_nonneg_left hs hC.le
  have he := le_abs_self (B + n * log ((n : ℝ) / (2 * π)) +
    (3 + (C + C) * log 4) * ν.real Set.univ + log 4)
  unfold trialCost
  linarith only [h₁, h₂, h₃, h₄, he]

theorem trials_of_rawTrials (hn : 0 < n) (hγ : 0 < γ) (t : rawTrials ν n γ) :
    trials ν n γ := by
  obtain ⟨c, C, T, hc, hC, sample⟩ := t
  obtain ⟨B, _, budget⟩ := marginal_budget ν hn hγ.le
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((scale_decay hγ).eventually_lt_const zero_lt_one)
  have hle : C ≤ trialCost ν n C B := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨c, _, max T (max U 0), hc, hC.trans_le hle, ?_⟩
  intro x hx
  obtain ⟨ht, hu, hx'⟩ := (max_le_iff.mp hx).imp_right max_le_iff.mp
  obtain ⟨Q, w, h, hK, hg⟩ := (sample x ht).center hn hC hx' (hU x hu).le budget
  have hl : 0 ≤ loss γ x := by
    unfold loss width
    split <;> positivity
  exact ⟨Q, w, h, hK, (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hl) _).trans hg⟩

theorem sharpOrder_of_alongEvents_rawTrials (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (events : alongEvents ν n γ) (examples : rawTrials ν n γ) :
    sharpOrder ν n γ :=
  sharpOrder_of_alongEvents_trials hν hn hγ hg events (trials_of_rawTrials hn hγ examples)

end Thermal.Stability.Rate
