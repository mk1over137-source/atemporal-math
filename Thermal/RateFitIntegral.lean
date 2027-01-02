/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitShift

@[expose] public section

/-!
# Unbounded marginal entropy in the lower family

A fixed upper bound on marginal entropy controls the potential,
hence also the full joint entropy below the threshold.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

/-- This estimate is only used as a boundedness test. -/
theorem energy_of_marginal (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    {u : Circle → ℝ} (d : Profile ν u) (hm : (∫ z, u z ∂ν) = n) {M : ℝ}
    (hM : marginal ν n u ≤ M) :
    pairing ν u u ≤ (n : ℝ) * (2 * M + 2 * ((n : ℝ) / (2 * π)) * (2 * π) +
      2 * ((n : ℝ) / (2 * π)) * chordMass ν) := by
  let c := (n : ℝ) / (2 * π)
  let B := 2 * M + 2 * c * (2 * π) + 2 * c * chordMass ν
  have h (z : Circle) : u z * circlePotential ν u z ≤ u z * B := by
    apply mul_le_mul_of_nonneg_left _ (d.nn z)
    have ht := (abs_le.mp (uniform_potential hν d (show 0 < c by unfold c; positivity) z)).2
    unfold c at ht
    rw [relative_uniform hn d hm] at ht
    unfold B c
    linarith only [ht, hM]
  refine (integral_mono (d.pair_integrable d) (d.mass.mul_const B) h).trans_eq ?_
  rw [integral_mul_const, hm]

theorem marginal_unbounded (hν : ν.real Set.univ = 2 * π)
    (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) (M : ℝ) :
    ∃ (P : (Fin n → Circle) → ℝ) (u : Circle → ℝ),
      admissible ν P u ∧ deficit ν γ P u < threshold n γ ∧ M < marginal ν n u := by
  have hn' : 0 < n := by omega
  obtain ⟨C, -, B⟩ := law_budget ν hn' hγ hg.le (threshold n γ)
  obtain ⟨L, T, -, h⟩ := lower_all hν hn hγ hg
  let c := (n : ℝ) / (2 * π)
  let A := (n : ℝ) * (2 * M + 2 * c * (2 * π) + 2 * c * chordMass ν)
  obtain ⟨g, P, u, d, hj, hp, he⟩ := (h (max T (A + C + 1)) (le_max_left _ _)).1
  have hf : deficit ν γ P u < threshold n γ := by linarith only [hp, he]
  refine ⟨P, u, d, hf, ?_⟩
  by_contra! hm
  have he' : pairing ν u u ≤ A := energy_of_marginal hν hn' (profile_of_law hn' d.1)
    d.1.mass_eq hm
  have hb : Stability.joint ν γ P ≤ pairing ν u u + C := (B P u d.1).2 hf.le
  linarith only [he', hb, (le_max_right _ _).trans hj]

end Thermal.Stability.Rate
