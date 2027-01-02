/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCharge

@[expose] public section

/-!
# An integrable error for the whole intensity

The conditional may be represented by any version. Clip on the
exceptional null set to obtain a pointwise nonnegative remainder.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {ρ u σ : Circle → ℝ} {p N : ℝ}

theorem profile_excess (a : Profile ν u) (hi : Integrable ρ ν)
    (hc : Continuous σ) (hs : ∀ z, 0 < σ z) (hj : Integrable σ ν)
    (hu : (∫ z, u z ∂ν) = N) (hr : (∫ z, ρ z ∂ν) = N) (hσ : (∫ z, σ z ∂ν) = N)
    (hp : 0 ≤ p) (h : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z) :
    ∃ e : Circle → ℝ, (∀ z, 0 ≤ e z) ∧ Integrable e ν ∧
      (∫ z, e z ∂ν) = relative ν u σ + N * p ∧
      ∀ᵐ z ∂ν, ρ z ≤ exp 2 * σ z + e z := by
  let f z := u z * log (u z / σ z)
  let g z := ρ z - (1 - p) * u z + (f z - u z + σ z)
  let e z := max (g z) 0
  have h₁ := reference_continuous hc hs a.mass
  have hf : Integrable f ν :=
    (relative_eq a.nn (ae_of_all _ h₁.support) a.ent h₁.cross).1
  have ht := hi.sub' (a.mass.const_mul (1 - p))
  have hg : Integrable (fun z => f z - u z + σ z) ν := (hf.sub' a.mass).add hj
  have h₂ := excess_ae a hs hp h
  have he : g =ᵐ[ν] e := h₂.mono fun _ hz => (max_eq_left hz.1).symm
  refine ⟨e, fun z => le_max_right _ _, (ht.add hg).congr he, ?_, ?_⟩
  · rw [← integral_congr_ae he]
    unfold g
    rw [integral_add ht hg, integral_sub hi (a.mass.const_mul _), integral_const_mul,
      integral_add (hf.sub' a.mass) hj, integral_sub hf a.mass, hu, hr, hσ]
    change N - (1 - p) * N + (relative ν u σ - N + N) = _
    ring
  filter_upwards [h₂, he] with z hz hze
  rw [← hze]
  exact hz.2

end Thermal.Stability.Rate
