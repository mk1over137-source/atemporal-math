/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceMass

@[expose] public section

/-!
# Paying for conditioning by the binary entropy
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {γ p : ℝ} {P : (Fin n → Circle) → ℝ}
    {u v ρ : Circle → ℝ} {E : Set (Fin n → Circle)}

variable [ν.IsHaarMeasure]

theorem retained_deficit (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 < p) (hq : p < 1)
    (du : CircleData ν (fun x => (1 - p)⁻¹ * Eᶜ.indicator P x) u) :
    (1 - p) * deficit ν γ (fun x => (1 - p)⁻¹ * Eᶜ.indicator P x) u ≤
      deficit ν γ P ρ + binEntropy p := by
  obtain ⟨w, v, dw, dv, -, rw', rv, eq⟩ := conditional_deficit γ hn d hm he hp hq
  have b := profile_of_law hn dw
  have c := profile_of_law hn dv
  have i := d.density_integrable hn
  have hw := rw'.nonneg b i (dw.mass_eq.trans d.mass_eq.symm)
  have hv := rv.nonneg c i (dv.mass_eq.trans d.mass_eq.symm)
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hγ.le hp.le) (sub_nonneg.mpr hq.le))
    (differenceEnergy_nonneg c b)
  have hr := mul_nonneg (sub_nonneg.mpr hg.le)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) hw) (mul_nonneg hp.le hv))
  rw [deficit_intensity γ _ (same_intensity du dw), eq]
  linarith only [hr, hd, mul_nonneg hp.le (dv.nonneg hν hγ hg hn)]

end Thermal.Stability.Rate
