/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSlack

@[expose] public section

/-!
# Escape at a varying parameter
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {g : ℝ} {γ : ℕ → ℝ}
    {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}

private theorem bounded_at_limit (hν : ν.real univ = 2 * π)
    (hg : 0 < g) (hg' : g < 1) (hl : Tendsto γ atTop (𝓝 g))
    (d : ∀ j, admissible ν (P j) (ρ j))
    (hf : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j)) :
    ∃ A : ℝ, ∀ j, deficit ν g (P j) (ρ j) ≤ A := by
  have he := hl.eventually (deficit_at_limit hν (Nat.succ_pos m) hg hg' one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨B, hB⟩ := ((finite_Iio N).image (fun j => deficit ν g (P j) (ρ j))).bddAbove
  refine ⟨max B (threshold (m + 1) g + 1), fun j => ?_⟩
  rcases lt_or_ge j N with h | h
  · exact le_max_of_le_left (hB (mem_image_of_mem _ h))
  exact le_max_of_le_right (hN j h _ _ (d j).1 (hf j)).le

/-- The centred escape yields a qualitative split. Only the pre-cut
concentration estimates use the fixed limiting parameter. -/
theorem split_moving (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hg' : g < 1) (hl : Tendsto γ atTop (𝓝 g))
    (d : ∀ j, admissible ν (P j) (ρ j))
    (hf : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j))
    (hj : Tendsto (fun j => Stability.joint ν (γ j) (P j)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, splitAt ν (γ j) ε (P j) (ρ j) := by
  have hn := Nat.succ_pos m
  have hK := joint_at_limit hν hn hg hg' hl (fun j => (d j).1) hf hj
  obtain ⟨A, hA⟩ := bounded_at_limit hν hg hg' hl d hf
  obtain ⟨e, δ, he, hδ, hs⟩ := split_with_slack hν hm hg hg' hε
  obtain ⟨η, hη, hu⟩ := likely_of_small_moment hν hn hg hg' (threshold (m + 1) g + e) hδ
  have ht := lt_min hδ hη
  obtain ⟨α, ha, hb, hα⟩ := cap_parameters ((m + 1 : ℕ) : ℝ) ht
  filter_upwards [annulus_eventually hν hn hg hg'.le d hA hK ha (by linarith)
    (show 0 < min δ η / 8 by positivity), hl.eventually (deficit_at_limit hν hn hg hg' he)]
    with j h hj'
  obtain ⟨x, R, hr, hr', hi, ho, hl'⟩ := h
  obtain ⟨Q, v, dv, hv, hf', hp, hx⟩ := axis_of_annulus (d j).1 (γ j) x ha hb hr hr' hi ho hl'
  have hz := (hj' Q v dv (hv.trans_le (hf j))).le
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hp.trans hα)
  exact (hs Q v dv hz ⟨h₁, hu dv hz h₂ hx⟩ (γ j)).pull hv.le hf'

end Thermal.Stability.Rate.Leading
