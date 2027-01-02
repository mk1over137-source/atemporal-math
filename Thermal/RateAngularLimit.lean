/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularControl

@[expose] public section

/-!
# Uniformly positive expected counts near the axis
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Filter Set Topology

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ A : ℝ}

theorem cap_parameters (N : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 8 ∧ 16 * α ^ 2 * N + 4 * (η / 8) < η := by
  have ht : Tendsto (fun a : ℝ => 16 * a ^ 2 * N + 4 * (η / 8)) (𝓝[>] 0) (𝓝 (η / 2)) := by
    have h : Continuous (fun a : ℝ => 16 * a ^ 2 * N + 4 * (η / 8)) := by fun_prop
    convert h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto using 2
    ring
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨a, h₁, h₂, ha⟩ := (hi.and (hu.and (ht.eventually
    (gt_mem_nhds (by linarith : η / 2 < η))))).exists
  exact ⟨a, h₁, h₂.le, ha⟩

theorem axis_mass_eventually (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ ≤ 1)
    {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, admissible ν (P j) (ρ j)) (hf : ∀ j, deficit ν γ (P j) (ρ j) ≤ A)
    (hj : Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∃ Q v, CircleData ν Q v ∧ deficit ν γ Q v = deficit ν γ (P j) (ρ j) ∧
      returnsFits ν (P j) Q ∧ axisMoment ν v < η ∧ axisMassGap ν (m + 1) v := by
  obtain ⟨α, ha, hb, he⟩ := cap_parameters ((m + 1 : ℕ) : ℝ) hη
  filter_upwards [annulus_eventually hν (Nat.succ_pos m) hγ hg d hf hj ha
    (by linarith) (show 0 < η / 8 by positivity)] with j h
  obtain ⟨x, R, hr, hs, hi, ho, hl⟩ := h
  obtain ⟨Q, v, dv, hv, ht, hm, hx⟩ := axis_of_annulus (d j).1 γ x ha hb hr hs hi ho hl
  exact ⟨Q, v, dv, hv, ht, hm.trans he, hx⟩
end Thermal.Stability.Rate
