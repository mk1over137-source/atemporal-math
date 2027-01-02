/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMixture

@[expose] public section

/-!
# Common intensities survive averaging

Adapt the finite average argument of Thermal.PacketMixture to circle
laws. Neither disjointness nor identical labelled marginals is assumed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ENNReal

variable {n r : ℕ} {ν : Measure Circle} {ρ : Circle → ℝ}
  {Q : Fin r → (Fin n → Circle) → ℝ}

theorem mixture_intensity (hr : 0 < r) (hm : ∀ i, Measurable (Q i))
    (hp : ∀ i x, 0 ≤ Q i x) (hs : ∀ i, intensity ν (Q i) = law ν ρ) :
    intensity ν (mixture Q) = law ν ρ := by
  have he : mixture Q = fun x => (r : ℝ)⁻¹ * ∑ i, Q i x := by
    ext x
    rw [mixture, div_eq_inv_mul]
  rw [he, scaled_intensity ν (Finset.measurable_fun_sum _ (fun i _ => hm i))
    (by positivity), intensity_sum ν hm hp]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul]

theorem mixture_linear {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Fin r → X → ℝ} {g : X → ℝ} (hi : ∀ i, Integrable (fun x => P i x * g x) μ) :
    Integrable (fun x => mixture P x * g x) μ ∧
      (∫ x, mixture P x * g x ∂μ) = (∑ i, ∫ x, P i x * g x ∂μ) / (r : ℝ) := by
  have he (x) : mixture P x * g x = mixture (fun i y => P i y * g y) x := by
    rw [mixture, mixture, div_mul_eq_mul_div, Finset.sum_mul]
  simp_rw [he]
  exact ⟨mixture_integrable hi, integral_mixture hi⟩

theorem mixture_data [IsFiniteMeasure ν] (hr : 0 < r) (hc : ∀ i, Continuous (Q i))
    (d : ∀ i, CircleData ν (Q i) ρ) : CircleData ν (mixture Q) ρ := by
  have h := d ⟨0, hr⟩
  have hp (i) := (d i).hp
  have hm := mixture_continuous hc
  exact ⟨h.hρ, h.h0, hm.measurable, mixture_nonneg hp,
    mixture_intensity hr (fun i => (d i).hP) hp (fun i => (d i).hm),
    mixture_mass hr (fun i => (d i).h1), ent_integrable hm,
    (mixture_linear (fun i => (d i).hH)).1, h.hS⟩

end Thermal.Stability.Rate
