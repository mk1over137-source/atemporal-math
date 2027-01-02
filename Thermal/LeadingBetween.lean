/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTiltedEvent

@[expose] public section

/-!
# Comparing a moving exponent to a smaller fixed exponent and to one
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {β a ε : ℝ}

theorem compare_exponents (m : ℕ) (hb : 0 ≤ β) (ha : β < a) (ha' : a < 1) (he : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ {ν : Measure Circle} {s : Circle → ℝ} {γ x : ℝ}, a ≤ γ → γ ≤ 1 →
      (∀ z, 0 ≤ s z) → ∀ y, balancedW ν m γ x s y ≤
        A * unitW ν m x y + ε * balancedW ν m β x s y := by
  have hp := div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans ha'))
  obtain ⟨D, hD, cost⟩ := tiltFactor_bound (m + 1)
  obtain ⟨A, hA, h⟩ := varying_young hp hD (mul_pos he (tiltFactor_pos (m + 1) β))
  refine ⟨A, hA, ?_⟩
  intro ν s γ x hγ hg hs y
  have ht := ha.le.trans hγ
  have hj := unitW_nonneg ν m x y
  have hk := Finset.prod_nonneg (s := Finset.univ) fun i _ => hs (y i)
  have hlo := div_le_div_of_nonneg_right (show a - β ≤ γ - β by linarith only [hγ])
    (sub_nonneg.mpr (ha.trans ha').le)
  have hup : (γ - β) / (1 - β) ≤ 1 := (div_le_one
    (sub_pos.mpr (ha.trans ha'))).mpr (by linarith only [hg])
  rw [balancedW_power ν m γ x hs, balancedW_power ν m β x hs, ← mul_assoc ε]
  refine (mul_le_mul_of_nonneg_right (cost γ ⟨hb.trans ht, hg⟩) (by positivity)).trans ?_
  rw [between_powers hb ht hg (ha.trans ha') hj hk]
  exact h hlo hup hj (by positivity)

theorem integrated_comparison {ν : Measure Circle} [ν.IsHaarMeasure] {s : Circle → ℝ} {γ x A : ℝ}
    {E : Set (Fin (m + 1) → Circle)} (hE : MeasurableSet E) (d : Profile ν s)
    (hx : 0 ≤ x) (hb : 0 ≤ β) (ht : β ≤ γ) (hg : γ ≤ 1)
    (h : ∀ y, balancedW ν m γ x s y ≤ A * unitW ν m x y + ε * balancedW ν m β x s y) :
    (∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1)) ≤ A * unitMass ν m x E +
      ε * ∫ y in E, balancedW ν m β x s y ∂configBase ν (m + 1) := by
  have hi := balancedW_int m hx (hb.trans ht) hg d.meas d.nn d.mass
  have hu := (unitW_int ν m hx).const_mul A
  have hj := (balancedW_int m hx hb (ht.trans hg) d.meas d.nn d.mass).const_mul ε
  refine (setIntegral_mono_on hi.integrableOn (hu.add hj).integrableOn hE
    (fun y _ => h y)).trans_eq ?_
  rw [integral_add' hu.integrableOn hj.integrableOn, integral_const_mul, integral_const_mul]
  rfl

end Thermal.Stability.Rate.Leading
