/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBelowCap
public import Thermal.LeadingBelowBelt

@[expose] public section

/-!
# Sharp upper bound for the competing tilt at or below the transition
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

private theorem covered_price {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {E B S : Set X} (hi : Integrable f μ) (hf : ∀ x, 0 ≤ f x)
    (hE : MeasurableSet E) (hs : S ⊆ E ∪ B) :
    (∫ x in S, f x ∂μ) ≤ (∫ x in E, f x ∂μ) + ∫ x in B, f x ∂μ := by
  refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ hf)
    (ae_of_all _ fun _ h => hs h)).trans ?_
  rw [add_comm, ← sub_le_iff_le_add, ← setIntegral_sdiff hE hi.integrableOn subset_union_left]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ hf)
    (ae_of_all _ fun _ h => h.1.resolve_left h.2)

theorem below_price
    (a : Track ν γ w g c L C) (hg : g ≤ 1 / 2) {δ : ℝ}
    (hb : ∃ D > (0 : ℝ), ∀ᶠ j in atTop, (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j)
    (hu : ∃ D > (0 : ℝ), ∀ᶠ x in atTop,
      unitMass ν m x {y | ∃ i, y i ∈ beltG δ} ≤ D * width x)
    (he : ∀ j, (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ ⊆ (w j).E ∪ {y | ∃ i, y i ∈ beltG δ})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ,
        balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) ≤
        (1 + ε) * budget γ w j := by
  filter_upwards [below_cap a hg (half_pos hε), below_belt a hg hb hu (half_pos hε),
    a.param.eventually (Icc_mem_nhds a.hg a.hl)] with j h₁ h₂ hj
  have d := profile_of_law (Nat.succ_pos m) (a.sel j).data
  have hi := balancedW_int m (a.sel j).hx hj.1 hj.2 d.meas d.nn d.mass
  refine (covered_price hi (balancedW_nn _ _ _ _ d.nn) (w j).meas (he j)).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_mul, add_assoc, add_halves])

end Thermal.Stability.Rate.Leading
