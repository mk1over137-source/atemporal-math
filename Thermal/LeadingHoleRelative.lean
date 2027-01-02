/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleScalar

@[expose] public section

/-!
# Entropy cost of retaining a fixed assignment
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [IsFiniteMeasure ν] {I : Set Circle} {A B u : Circle → ℝ}
  {F K d : ℝ}

omit [IsFiniteMeasure ν] in
private theorem relative_int (v : Profile ν u) (hc : Continuous A) (ha : ∀ z, 0 < A z) :
    Integrable (fun z => u z * log (u z / A z)) ν := by
  have h := reference_continuous hc ha v.mass
  exact (relative_eq v.nn (ae_of_all _ h.support) v.ent h.cross).1

private theorem relative_comparison (hI : MeasurableSet I) (v : Profile ν u)
    (hc : Continuous A) (ha : ∀ z, 0 < A z) (he : Continuous B) (hb : ∀ z, 0 < B z)
    (hd : 0 < d) (hf : 0 < F)
    (hin : ∀ z ∈ I, F * d ≤ A z ∧ B z ≤ K * d)
    (hout : ∀ z ∈ Iᶜ, F * d ≤ B z ∧ A z ≤ K * d) :
    relative ν (I.indicator u) A + relative ν (Iᶜ.indicator u) B ≤
      2 * relative ν u (A + B) + ((∫ z, (A + B) z ∂ν) - ∫ z, u z ∂ν) +
        ν.real univ * (charge F K * d) := by
  have hp (z) : 0 < (A + B) z := add_pos (ha z) (hb z)
  have hs := profile_continuous ν (hc.add he) fun z => (hp z).le
  have h₁ := relative_int (v.indicator hI) hc ha
  have h₂ := relative_int (v.indicator hI.compl) he hb
  have h₃ := (relative_int v (hc.add he) hp).const_mul 2
  have h₄ := hs.mass.sub' v.mass
  have h₅ := integrable_const (μ := ν) (charge F K * d)
  unfold relative
  rw [← integral_add h₁ h₂, ← integral_const_mul, ← integral_sub hs.mass v.mass,
    ← integral_add h₃ h₄, ← smul_eq_mul, ← integral_const, ← integral_add _ h₅]
  swap
  · exact h₃.add h₄
  apply integral_mono (h₁.add h₂) ((h₃.add h₄).add h₅)
  intro z
  by_cases hz : z ∈ I
  · obtain ⟨h₁', h₂'⟩ := hin z hz
    simp only [Set.indicator_of_mem hz, Set.indicator_of_notMem (notMem_compl_iff.mpr hz),
      zero_mul, add_zero, Pi.add_apply]
    exact assigned_point (v.nn z) hd hf h₁' (hb z).le h₂'
  obtain ⟨h₁', h₂'⟩ := hout z hz
  simp only [Set.indicator_of_notMem hz, Set.indicator_of_mem (mem_compl hz), zero_mul, zero_add,
    Pi.add_apply, add_comm (A z) (B z)]
  exact assigned_point (v.nn z) hd hf h₁' (ha z).le h₂'

theorem relative_split (hI : MeasurableSet I) (v : Profile ν u)
    (hc : Continuous A) (ha : ∀ z, 0 < A z) (he : Continuous B) (hb : ∀ z, 0 < B z)
    (hd : 0 < d) (hf : 0 < F)
    (hin : ∀ z ∈ I, F * d ≤ A z ∧ B z ≤ K * d)
    (hout : ∀ z ∈ Iᶜ, F * d ≤ B z ∧ A z ≤ K * d)
    (hm : (∫ z, u z ∂ν) = ∫ z, (A + B) z ∂ν) :
    relative ν (I.indicator u) A + relative ν (Iᶜ.indicator u) B ≤
      2 * relative ν u (A + B) + ν.real univ * (charge F K * d) := by
  have h := relative_comparison hI v hc ha he hb hd hf hin hout
  rwa [hm, sub_self, add_zero] at h

end Thermal.Stability.Rate.Leading.Hole
