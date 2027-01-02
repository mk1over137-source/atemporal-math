/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRemainderNominal

@[expose] public section

/-!
# Moving-temperature upper bound outside the narrow cores
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ}

/-- A uniform envelope supplied by the two fitted pole displacements. -/
theorem Selected.pool_le_four {w : Window m} {γ c L : ℝ} (s : Selected ν γ c L w)
    (z : Circle) : w.σ z ≤ 4 * balancedPool m w.x z := by
  have ha := poleAt_internal s.hx
  have hb : ‖-poleAt w.x‖ < 1 := by rwa [norm_neg]
  have hl := s.left
  rw [nominal_left] at hl
  have hu := poisson_near_le ha s.ha hl z
  have hv := poisson_near_le hb s.hb s.right z
  rw [Window.σ, balancedPool, pool_eq, pool_eq, mul_add, mul_left_comm 4 (m : ℝ)]
  exact add_le_add hu (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

variable [ν.IsHaarMeasure] {γ : ℕ → ℝ} {w : ℕ → Window m} {C c L g : ℝ}

private theorem residual_selected (hν : ν.real univ = 2 * π) (hm : 0 < m) (hC : 0 < C)
    (hg : 1 / 2 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * width (w j).x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop,
      (∫ y in capResidual m δ, balancedW ν m (γ j) (w j).x (w j).ρ y
        ∂configBase ν (m + 1)) ≤ ε * width (w j).x := by
  obtain ⟨a, ha, hag⟩ := exists_between hg
  have ht : 0 < ε / 3 := by positivity
  have he := div_pos ht hC
  obtain ⟨A, hA, bound⟩ := selected_tilt hν hm (one_half_pos.trans ha)
    (by norm_num : (1 : ℝ) < 2) he
  have hB : 0 < ((2 : ℝ) * 4) ^ (m + 1) := by positivity
  filter_upwards [residual_matched hν hm ha (hag.trans hg') (div_pos ht hB),
    residual_unit hν hm (div_pos ht hA)] with δ h hu
  filter_upwards [hx.eventually h, hx.eventually hu, small,
    hγ.eventually_const_lt hag, hγ.eventually_lt_const hg'] with j h' hu' hs hl hh
  have hp := bound (s j) hl.le hh.le (by norm_num : (1 : ℝ) ≤ 4) (s j).pool_le_four
    _ (capResidual_meas m δ)
  refine hp.trans ((add_le_add (mul_le_mul_of_nonneg_left (h' _ ⟨hl.le, hh.le⟩) hB.le)
    (add_le_add (mul_le_mul_of_nonneg_left hu' hA.le)
      (mul_le_mul_of_nonneg_left hs he.le))).trans_eq ?_)
  rw [← mul_assoc, mul_div_cancel₀ _ hB.ne', ← mul_assoc A,
    mul_div_cancel₀ _ hA.ne', ← mul_assoc _ C, div_mul_cancel₀ _ hC.ne']
  ring

/-- For exponents converging above the transition only the single belt event
can contribute at order width outside all narrow assigned cores. -/
theorem remainder_upper (hν : ν.real univ = 2 * π) (hm : 0 < m) (hC : 0 < C)
    (hg : 1 / 2 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * width (w j).x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop,
      (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ,
        balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) ≤
      (∫ y in beltE m δ, balancedW ν m (γ j) (w j).x (w j).ρ y
        ∂configBase ν (m + 1)) + ε * width (w j).x := by
  intro ε hε
  filter_upwards [residual_selected hν hm hC hg hg' hγ hx s small hε] with δ h
  filter_upwards [h, hγ.eventually_const_lt (one_half_pos.trans hg),
    hγ.eventually_lt_const hg'] with j hj hl hh
  have d := profile_of_law (Nat.succ_pos m) (s j).data
  have hi := balancedW_int m (s j).hx hl.le hh.le d.meas d.nn d.mass
  exact (remainder_split _ (trialBelt_meas m δ) hi (balancedW_nn ν m _ _ d.nn)).trans
    (add_le_add le_rfl hj)

end Thermal.Stability.Rate.Leading
