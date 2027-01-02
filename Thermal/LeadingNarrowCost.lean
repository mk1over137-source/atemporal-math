/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingNarrowBound
public import Thermal.LeadingWidth

@[expose] public section

/-!
# Negligible cross cost on a narrow conditional law
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {w : ℕ → Window m}
    {γ : ℕ → ℝ} {c L C g : ℝ}

theorem narrow_cost (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hu : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (hw : ∀ j, Selected ν (γ j) c L (w j)) (_hC : 0 < C)
    (hb : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      ∀ (q : ℝ) (u : Circle → ℝ),
        let E := (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ
        (∫ y in E, (w j).P y ∂configBase ν (m + 1)) = q → 0 ≤ q → q ≤ 1 / 2 →
        CircleData ν (retained q E (w j).P) u →
        2 * γ j * restrictedCost (law ν u) (Metric.ball (1 : Circle) δ) ≤
          ε * profile (m + 1) (γ j) (w j).x := by
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨A, hA, hbound⟩ := narrow_bound hν hm
  obtain ⟨B, _, hB⟩ := width_budget hm hg hu hγ hx
  have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun δ => 32 * ((m + 1 : ℕ) : ℝ) *
      (16 * capRemainder ν m δ * B + 2 * δ ^ 2 * (A * C))) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ((capRemainder_zero ν m).const_mul 16).mul_const B
    have h₂ := ((hd.pow 2).const_mul 2).mul_const (A * C)
    simpa using (h₁.add h₂).const_mul (32 * ((m + 1 : ℕ) : ℝ))
  intro ε hε
  filter_upwards [he.eventually_lt_const hε, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds one_half_pos)] with δ hδ hδ'
  filter_upwards [hb, hB, (width_zero.comp hx).eventually_lt_const one_half_pos,
    hγ.eventually_const_lt hg, hγ.eventually_lt_const hu, budget_pos hm hg hu hγ hx]
    with j hj hW hx' hg' hu' hp
  intro q u E hq hq₀ hq₁ du
  refine (hbound (hw j) hx'.le hδ'.le hg' hu' hq hq₀ hq₁ du).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hδ.le hp.le)
  have hr : 0 ≤ capRemainder ν m δ := by unfold capRemainder; positivity
  unfold budget at hW
  rw [mul_assoc (32 * _), add_mul, mul_assoc (16 * _), mul_assoc (2 * _), mul_assoc A]
  gcongr

end Thermal.Stability.Rate.Leading
