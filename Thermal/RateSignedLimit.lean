/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedMoment

@[expose] public section

/-!
# One tolerance for finitely many odd powers
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff Set Topology

theorem odd_mass_uniform (N : ℝ) (s : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ν : Measure Circle} {v : Circle → ℝ},
      Integrable v ν → (∀ z, 0 ≤ v z) → (∫ z, v z ∂ν) = N → axisMoment ν v < η →
      ∀ k ∈ s, Odd (k + 1) → ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
        |((k : ℝ) + 1) * (circleModes ν v k).re - (2 * localMass ν v t 1 - N)| < ε := by
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have ht : Tendsto (fun a : ℝ => a * N) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a * N) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨τ, hτ, h⟩ := (hi.and (ht.eventually (gt_mem_nhds he))).exists
  let C (k : ℕ) := 8 * ((k : ℝ) + 1) ^ 2 / τ
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ k ∈ s, τ * N + C k * a < ε := by
    rw [eventually_all_finset]
    intro k _
    have hc : Continuous (fun a : ℝ => τ * N + C k * a) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually
      (gt_mem_nhds (by simpa using h))
  obtain ⟨η, hη, hy⟩ := (hi.and hu).exists
  refine ⟨η, hη, ?_⟩
  intro ν v hv h₀ hm ha k hs hk t hl hh
  have hy' := odd_mass_error hv h₀ hk hl hh hτ
  rw [hm] at hy'
  have hp : 0 ≤ C k := by unfold C; positivity
  exact hy'.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.le hp)).trans_lt
    (hy k hs))
end Thermal.Stability.Rate
