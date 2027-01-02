/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactMain

@[expose] public section

/-!
# Mass and the trimming radius
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff Set Topology

theorem spread_scale (c M : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ 32 * c * √r * M ≤ 1 / 4 := by
  have ht : Tendsto (fun r : ℝ => 32 * c * √r * M) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => 32 * c * √r * M) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)
  obtain ⟨r, hr, hr', h⟩ := (hi.and (hb.and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  exact ⟨r, hr, hr'.le, h.le⟩

theorem small_local_mass {ν : Measure Circle} {ρ : Circle → ℝ} {r R : ℝ}
    (hi : Integrable ρ ν) (h₀ : ∀ z, 0 ≤ ρ z) (hr : r ≤ R) (x : Circle) :
    localMass ν ρ r x ≤ localMass ν ρ R x := by
  apply integral_mono (local_integrable hi r x) (local_integrable hi R x)
  intro y
  by_cases h : dist x y < r
  · simp only [ite_eq_left h, ite_eq_left (h.trans_le hr), le_refl]
  · simp only [ite_eq_right h]
    split
    · exact h₀ y
    · exact le_rfl
end Thermal.Stability.Rate
