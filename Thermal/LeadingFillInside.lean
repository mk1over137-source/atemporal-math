/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillGlobal

@[expose] public section

/-!
# The integral over configurations supported on the allowed set
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} {n : ℕ} {I : Set Circle} {γ : ℝ}
  {u R : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- Every coordinate is in the allowed set. -/
def inside (n : ℕ) (I : Set Circle) : Set (Fin n → Circle) := {z | ∀ i, z i ∈ I}

theorem inside_measurable (n : ℕ) (hI : MeasurableSet I) :
    MeasurableSet (inside n I) := by
  rw [inside, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i hI

theorem inside_support [SigmaFinite ν] (hI : MeasurableSet I)
    (d : CircleData ν P u) (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0) :
    ∀ᵐ y ∂configBase ν n, 0 < P y → y ∈ inside n I := by
  have hz : ∀ᵐ y ∂configBase ν n, ∀ i, y i ∈ Iᶜ → u (y i) = 0 :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae
      ((ae_restrict_iff' hI.compl).mp hs)
  filter_upwards [hz, d.hm.positive d.hP d.hp d.hρ d.h0] with y hy hu h i
  by_contra hi
  exact (hu h i).ne' (hy i hi)

/-- Add the missing reference intensity outside the set. -/
def extend (I : Set Circle) (u R : Circle → ℝ) (z : Circle) : ℝ :=
  u z + Iᶜ.indicator R z

theorem extend_measurable (hI : MeasurableSet I) (a : Profile ν u) (b : Profile ν R) :
    Measurable (extend I u R) := a.meas.add (b.meas.indicator hI.compl)

theorem extend_nonneg (I : Set Circle) (a : Profile ν u) (b : Profile ν R) (z : Circle) :
    0 ≤ extend I u R z :=
  add_nonneg (a.nn _) (Set.indicator_nonneg (fun z _ => b.nn z) z)

theorem extend_integrable (hI : MeasurableSet I) (a : Profile ν u) (b : Profile ν R) :
    Integrable (extend I u R) ν := a.mass.add (b.mass.indicator hI.compl)

theorem extend_mass (hI : MeasurableSet I) (a : Profile ν u) (b : Profile ν R) :
    (∫ z, extend I u R z ∂ν) = (∫ z, u z ∂ν) + ∫ z in Iᶜ, R z ∂ν := by
  unfold extend
  rw [integral_add a.mass (b.mass.indicator hI.compl), integral_indicator hI.compl]

theorem extend_relative (hI : MeasurableSet I) (a : Profile ν u) (b : Profile ν R)
    (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0) :
    LogReference ν u (extend I u R) ∧ relative ν u (extend I u R) = 0 := by
  have hp (z) (hz : 0 < u z) : 0 < extend I u R z :=
    add_pos_of_pos_of_nonneg hz (Set.indicator_nonneg (fun z _ => b.nn z) z)
  have he : (fun z => u z * log (extend I u R z)) =ᵐ[ν] fun z => u z * log (u z) := by
    filter_upwards [(ae_restrict_iff' hI.compl).mp hs] with z hz
    by_cases h : z ∈ Iᶜ
    · rw [hz h, zero_mul, zero_mul]
    rw [extend, Set.indicator_of_notMem h, add_zero]
  have hi := a.ent.congr he.symm
  refine ⟨⟨extend_measurable hI a b, extend_nonneg I a b, hp, hi⟩, ?_⟩
  rw [(relative_eq a.nn (ae_of_all _ hp) a.ent hi).2, integral_congr_ae he, sub_self]

/-- Restricted Gibbs, in the linear form used in the final comparison. -/
theorem inside_lower [ν.IsHaarMeasure] (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1)
    (hI : MeasurableSet I) (d : CircleData ν P u) (b : Profile ν R)
    (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0) :
    1 - deficit ν γ P u ≤
      ∫ z in inside n I, weight ν γ u (extend I u R) z ∂configBase ν n := by
  have a := profile_of_law hn d
  obtain ⟨hr, he⟩ := extend_relative hI a b hs
  obtain ⟨hp, hu⟩ := gibbs_restricted hn hγ.le hg.le d a hr (extend_integrable hI a b)
    (inside_measurable _ hI) (inside_support hI d hs)
  have hz : differenceEnergy ν u u = 0 := by unfold differenceEnergy; ring
  rw [hz, he, mul_zero, mul_zero, add_zero, add_zero] at hu
  linarith only [hu, log_le_sub_one_of_pos hp]

end Thermal.Stability.Rate.Leading.Fill
