/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDiscardCover
public import Thermal.LeadingFactors
public import Thermal.LeadingWidth

@[expose] public section

/-!
# Belt visits and discarded mass under the original law
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}

theorem discard_belt_bound (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    ∃ A > (0 : ℝ), ∀ {γ c L δ : ℝ} {w : Window m}, Selected ν γ c L w →
      width w.x ≤ 1 / 2 → 0 < δ →
      (∫ z in beltG δ, w.ρ z ∂ν) ≤
        8 * (beltBound ν m δ * width w.x) + A * (w.H + w.p) := by
  obtain ⟨A, hA, ho⟩ := overflow hν hm (by norm_num : (1 : ℝ) < 2)
  refine ⟨A, hA, ?_⟩
  intro γ c L δ w s hw hδ
  obtain ⟨U, hU, hb, hu⟩ := ho s
  have hi := s.data.density_integrable (Nat.succ_pos m)
  have hr := balanced_profile ν m s.hx
  have ht := (hr.mass.indicator (measurable_beltG δ)).const_mul 8
  have hj := hi.indicator hU
  have h (z : Circle) : (beltG δ).indicator w.ρ z ≤
      8 * (beltG δ).indicator (balancedPool m w.x) z + U.indicator w.ρ z := by
    by_cases hz : z ∈ beltG δ
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      by_cases h : z ∈ U
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (hr.nn z))
      rw [indicator_of_notMem h, add_zero]
      linarith only [hu z h, s.four.bound z]
    rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_add]
    exact indicator_nonneg (fun _ _ => s.data.h0 _) z
  rw [← integral_indicator (measurable_beltG δ)]
  refine (integral_mono (hi.indicator (measurable_beltG δ)) (ht.add hj) h).trans ?_
  rw [integral_add' ht hj, integral_const_mul, integral_indicator (measurable_beltG δ),
    integral_indicator hU]
  exact add_le_add (mul_le_mul_of_nonneg_left (beltPool_bound m s.hx hw hδ) (by norm_num)) hb

variable {w : ℕ → Window m}
    {γ : ℕ → ℝ} {c L C g δ : ℝ}

theorem discard_budget (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hu : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (hw : ∀ j, Selected ν (γ j) c L (w j)) (hC : 0 < C)
    (hb : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop,
      (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * profile (m + 1) (γ j) (w j).x ∧
      (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ, (w j).P y ∂configBase ν (m + 1)) ≤
        D * profile (m + 1) (γ j) (w j).x := by
  obtain ⟨A, hA, hbound⟩ := discard_belt_bound hν hm
  obtain ⟨B, hB, hW⟩ := width_budget hm hg hu hγ hx
  have hr : 0 ≤ beltBound ν m δ := by unfold beltBound; positivity
  refine ⟨C + (8 * (beltBound ν m δ * B) + A * C), by positivity, ?_⟩
  filter_upwards [hb, hW, (width_zero.comp hx).eventually_lt_const one_half_pos]
    with j hj hW' hx'
  unfold budget at hW'
  have hp := (le_add_of_nonneg_left (hw j).hh).trans hj
  have ht := hbound (hw j) hx'.le hδ
  have h : (w j).p + (∫ z in beltG δ, (w j).ρ z ∂ν) ≤
      (C + (8 * (beltBound ν m δ * B) + A * C)) * profile (m + 1) (γ j) (w j).x := by
    rw [add_mul, add_mul, mul_assoc 8, mul_assoc (beltBound ν m δ), mul_assoc A]
    refine add_le_add hp (ht.trans ?_)
    gcongr
  exact ⟨(le_add_of_nonneg_left (hw j).hp).trans h,
    (discard_mass (hw j) hδ'.le).trans h⟩

end Thermal.Stability.Rate.Leading
