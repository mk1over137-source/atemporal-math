/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnScalar

@[expose] public section

/-!
# Conditional decomposition in the original frame
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem original_mixture {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ p T : ℝ}
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} {E : Set (Fin n → Circle)}
    (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1)
    (d : CircleData ν P ρ) (hf : deficit ν γ P ρ ≤ T) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 ≤ p) (hq : p ≤ 1 / 2) :
    ∃ u v : Circle → ℝ, CircleData ν (retained p E P) u ∧ Profile ν v ∧
      (∫ z, v z ∂ν) = n ∧ ρ = mix p u v ∧
      p ^ 2 * differenceEnergy ν v u ≤ p * quadraticCost T γ := by
  rcases hp.eq_or_lt with hz | hz
  · rw [← hz]
    refine ⟨ρ, ρ, by simpa [retained] using d, profile_of_law hn d, d.mass_eq, ?_, by simp⟩
    funext z
    simp [mix]
  have hlt : p < 1 := by linarith only [hq]
  obtain ⟨u, v, du, dv, eq, ru, rv, hi⟩ := conditional_deficit γ hn d hm he hz hlt
  have a := profile_of_law hn du
  have b := profile_of_law hn dv
  rw [retained, ite_eq_right hz.ne']
  refine ⟨u, v, du, b, dv.mass_eq, eq, quadratic_price hγ hp hq (differenceEnergy_nonneg b a) ?_⟩
  have hj := d.density_integrable hn
  have hu := ru.nonneg a hj (du.mass_eq.trans d.mass_eq.symm)
  have hv := rv.nonneg b hj (dv.mass_eq.trans d.mass_eq.symm)
  have hc : 0 ≤ 1 - p := sub_nonneg.mpr hlt.le
  have hr := mul_nonneg (sub_nonneg.mpr hg.le)
    (add_nonneg (mul_nonneg hc hu) (mul_nonneg hp hv))
  rw [hi] at hf
  linarith only [hf, hr, mul_nonneg hc (du.nonneg hν hγ hg hn),
    mul_nonneg hp (dv.nonneg hν hγ hg hn)]
end Thermal.Stability.Rate
