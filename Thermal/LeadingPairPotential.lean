/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSinglePotential

@[expose] public section

/-!
# Uniform vanishing of the potential error for two fitted groups
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}

theorem rel_group_nonneg (hν : ν.real univ = 2 * π) {n : ℕ} (hn : 0 < n)
    {f : Circle → ℝ} {a : ℂ} (ha : ‖a‖ < 1) (d : Profile ν f) (hm : (∫ z, f z ∂ν) = n) :
    0 ≤ relative ν f (fun z => n * poissonP a z) :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (fit_pinsker hν hn ha d hm)) (by positivity)

theorem small_pair_potential (hν : ν.real univ = 2 * π) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {u : Circle → ℝ} {a b : ℂ} {H : ℝ},
      ‖a‖ < 1 → ‖b‖ < 1 → pairFit ν m u a b H → H ≤ δ →
      ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (pool m a b) z| ≤ ε := by
  obtain ⟨α, hα, s⟩ := small_potential hν (show 0 < (1 : ℕ) by decide) (half_pos hε)
  obtain ⟨β, hβ, t⟩ := small_potential hν hm (half_pos hε)
  refine ⟨min α β, lt_min hα hβ, ?_⟩
  rintro u a b H ha hb ⟨f, g, df, dg, hf, hg, he, hh⟩ h
  have hh₁ := rel_group_nonneg hν (by decide : 0 < (1 : ℕ)) ha df (by simpa using hf)
  have hh₂ := rel_group_nonneg hν hm hb dg hg
  specialize s ha df (by simpa using hf)
  simp only [Nat.cast_one, one_mul] at hh₁ s
  have hs := s (((le_add_of_nonneg_right hh₂).trans hh).trans (le_min_iff.mp h).1)
  have ht := t hb dg hg (((le_add_of_nonneg_left hh₁).trans hh).trans (le_min_iff.mp h).2)
  have hr := profile_continuous ν (poissonP_continuous ha) (fun z => (poissonP_pos ha z).le)
  have hu : Profile ν (fun z => m * poissonP b z) :=
    profile_continuous ν (continuous_const.mul (poissonP_continuous hb))
      (fun z => (mul_pos (Nat.cast_pos.mpr hm) (poissonP_pos hb z)).le)
  simpa only [add_halves] using potential_join df dg hr hu he (ae_of_all _ (pool_eq m a b)) hs ht

end Thermal.Stability.Rate.Leading
