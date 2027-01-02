/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRetainLog

@[expose] public section

/-!
# Conditional relative entropy under a rare exclusion
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {p M : ℝ} {u ρ s : Circle → ℝ}

private theorem retain_average (hp : 0 < p) (hq : p < 1)
    (a : Profile ν u) (b : Profile ν ρ) (c : Profile ν s)
    (h : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) (cs : Continuous s) (hs : ∀ z, 0 < s z)
    (hu : (∫ z, u z ∂ν) = M) (hr : (∫ z, ρ z ∂ν) = M) (he : (∫ z, s z ∂ν) = M) :
    (1 - p) * relative ν u s ≤ relative ν ρ s + M * binEntropy p := by
  have d := reference_continuous cs hs a.mass
  have e := reference_continuous cs hs b.mass
  have i := (relative_eq a.nn (ae_of_all _ d.support) a.ent d.cross).1
  have j := (relative_eq b.nn (ae_of_all _ e.support) b.ent e.cross).1
  have k := i.const_mul (1 - p)
  have l := a.mass.const_mul ((1 - p) * log (1 - p))
  have o := b.mass.sub' (a.mass.const_mul (1 - p))
  have hb := o.const_mul (log p + 1)
  have ha := integral_mono_ae ((k.add l).add hb) (j.add (c.mass.const_mul p))
    (h.mono fun z hz => retain_log hp hq (a.nn z) (hs z) hz)
  rw [integral_add' (k.add l) hb, integral_add' k l, integral_add' j (c.mass.const_mul p),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub b.mass (a.mass.const_mul _), integral_const_mul, hu, hr, he] at ha
  unfold relative
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  linarith only [ha]

theorem retained_entropy [ν.IsHaarMeasure] {n : ℕ} {P : (Fin n → Circle) → ℝ}
    {E : Set (Fin n → Circle)} (hn : 0 < n) (d : CircleData ν P ρ)
    (hE : MeasurableSet E) (he : (∫ y in E, P y ∂configBase ν n) = p)
    (hp : 0 ≤ p) (hq : p < 1) (du : CircleData ν (retained p E P) u)
    (c : Profile ν s) (cs : Continuous s) (hs : ∀ z, 0 < s z)
    (hm : (∫ z, s z ∂ν) = n) :
    (1 - p) * relative ν u s ≤ relative ν ρ s + n * binEntropy p := by
  rcases hp.eq_or_lt with a | a
  · rw [retained, ite_eq_left a.symm] at du
    rw [← a]
    simp only [binEntropy_zero, mul_zero, add_zero, sub_zero, one_mul]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [same_intensity du d] with z hz
    rw [hz]
  exact retain_average a hq (profile_of_law hn du) (profile_of_law hn d) c
    (retained_le hn d hE he a.le hq du) cs hs du.mass_eq d.mass_eq hm

end Thermal.Stability.Rate.Leading
