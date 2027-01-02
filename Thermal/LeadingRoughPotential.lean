/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRebase

@[expose] public section

/-!
# Uniform comparison with the nominal potential before improving the fit
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {u : Circle → ℝ} {a b : ℂ} {H c γ L : ℝ}

theorem pair_potential_cost (h : pairFit ν m u a b H) (hν : ν.real Set.univ = 2 * π)
    (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hH : H ≤ 1 + ((m : ℝ) + 1) * log 4) :
    ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (pool m a b) z| ≤
      fitCost ν m + 4 * ((m : ℝ) + 1) * log 4 := by
  obtain ⟨f, g, df, dg, hf, hg, he, hh⟩ := h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr := profile_continuous ν (poissonP_continuous ha) (fun z => (poissonP_pos ha z).le)
  have hs : Profile ν (fun z => m * poissonP b z) :=
    profile_continuous ν (continuous_const.mul (poissonP_continuous hb))
      (fun z => (mul_pos hm' (poissonP_pos hb z)).le)
  have h₁ := signed_potential hν ha df one_pos hf
  simp only [one_mul] at h₁
  have h₂ := signed_potential hν hb dg hm' hg
  filter_upwards [potential_join df dg hr hs he (ae_of_all _ (pool_eq m a b)) h₁ h₂] with z hz
  unfold fitCost
  refine hz.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [hh, hH]

theorem Selected.potential {w : Window m} (d : Selected ν γ c L w)
    (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    ∀ᵐ z ∂ν, |circlePotential ν w.u z - circlePotential ν (balancedPool m w.x) z| ≤
      fitCost ν m + 4 * ((m : ℝ) + 1) * log 4 := by
  have h := nominal_fit hm d d.four (by norm_num) d.fit
  have hl := poleAt_internal d.hx
  have hr : ‖-poleAt w.x‖ < 1 := by rwa [norm_neg]
  exact pair_potential_cost h hν hm hl hr (add_le_add_left (by linarith only [d.small]) _)

end Thermal.Stability.Rate.Leading
