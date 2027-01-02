/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitIdentity

@[expose] public section

/-!
# Fitting the intensity of a small-deficit group

Use the marginal term in the centred estimate directly. This supplies
the entropy used in the exceptional cap without comparing to a joint ratio.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {n : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ} {a : ℂ} {u : Circle → ℝ}

theorem fit_pinsker (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (ha : ‖a‖ < 1) (d : Profile ν u) (hm : (∫ z, u z ∂ν) = n) :
    (∫ z, |u z - n * poissonP a z| ∂ν) ^ 2 ≤
      4 * n * relative ν u (fun z => n * poissonP a z) := by
  have hv : Continuous (fun z => n * poissonP a z) :=
    continuous_const.mul (poissonP_continuous ha)
  rw [← moved_distance ν ha d.meas hv.measurable, reference_move, relative_fit hn ha d hm]
  exact marginal_pinsker ν hν hn (d.moved ha).nn ((piece_shift ha d.meas d.mass).2.trans hm)
    (d.moved ha).ent

theorem group_fit (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ)
    (hg : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ < c →
      ∃ b : ℂ, ‖b‖ < 1 ∧
        0 ≤ relative ν ρ (fun z => n * poissonP b z) ∧
        c * relative ν ρ (fun z => n * poissonP b z) ≤ deficit ν γ P ρ ∧
        (∫ z, |ρ z - n * poissonP b z| ∂ν) ^ 2 ≤
          4 * n * relative ν ρ (fun z => n * poissonP b z) := by
  obtain ⟨c, hc, h⟩ := centred hν hγ hg hn
  refine ⟨c, hc, ?_⟩
  intro P ρ d hd
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨b, hb, he⟩ := exists_density_center (d.density_integrable hn) d.h0
  obtain ⟨d', heq⟩ := d.move hn γ hb
  have h₁ := (h _ _ d' ((moved_moment hb ρ ν).trans he) (heq.trans_lt hd)).1
  have hj := (d'.nonneg hν hγ hg hn).trans (d'.upper hν hγ hg hn)
  refine ⟨b, hb, ?_, ?_, fit_pinsker hν hn hb (profile_of_law hn d) d.mass_eq⟩
  · rw [relative_fit hn hb (profile_of_law hn d) d.mass_eq]
    exact d'.marginal_nonneg hν hn
  rw [relative_fit hn hb (profile_of_law hn d) d.mass_eq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hj) hc.le).trans (h₁.trans_eq heq)

end Thermal.Stability.Rate
