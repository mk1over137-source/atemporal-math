/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSharpBalance
public import Thermal.LeadingRetainLimit

@[expose] public section

/-!
# The cost of a zero intensity on the omitted belt
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {u ρ : Circle → ℝ} {G : Set Circle}

theorem omitted_mass (r : LogReference ν u ρ) (a : Profile ν u)
    (hs : Integrable ρ ν) (hm : (∫ z, u z ∂ν) = ∫ z, ρ z ∂ν)
    (hG : MeasurableSet G) (h : ∀ᵐ z ∂ν, z ∈ G → u z = 0) :
    (∫ z in G, ρ z ∂ν) ≤ relative ν u ρ := by
  have hi := (relative_eq a.nn (ae_of_all _ r.support) a.ent r.cross).1
  have he : ∀ᵐ z ∂ν, u z - ρ z + G.indicator ρ z ≤ u z * log (u z / ρ z) := by
    filter_upwards [h] with z hz
    by_cases ho : z ∈ G
    · simp [ho, hz ho]
    rw [indicator_of_notMem ho, add_zero]
    rcases (a.nn z).eq_or_lt with hb | hb
    · simpa only [← hb, zero_mul, zero_sub, neg_nonpos] using r.nn z
    linarith only [sqrt_gap_le (a.nn z) (r.support z hb), sq_nonneg (√(u z) - √(ρ z))]
  have ho := integral_mono_ae ((a.mass.sub' hs).add (hs.indicator hG)) hi he
  rw [integral_add' (a.mass.sub' hs) (hs.indicator hG), integral_sub a.mass hs, hm,
    sub_self, zero_add, integral_indicator hG] at ho
  exact ho

theorem potential_same (he : u =ᵐ[ν] ρ) : circlePotential ν u = circlePotential ν ρ := by
  funext z
  exact integral_congr_ae (he.mono fun t ht => congrArg (· * -log (dist z t)) ht)

theorem omitted_null (he : u =ᵐ[ν] ρ) (hG : MeasurableSet G)
    (h : ∀ᵐ z ∂ν, z ∈ G → u z = 0) : (∫ z in G, ρ z ∂ν) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae h, ae_restrict_mem hG]
    with z hz he' hg
  exact hz.symm.trans (he' hg)

end Thermal.Stability.Rate.Leading
