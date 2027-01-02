/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateTrial

@[expose] public section

/-!
# Retaining pieces described by measures

The two core measures can be specified before choosing any density versions.
Their sum has to fit under the intensity as a measure.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- On a σ-finite base, the order of two densities can be checked directly
on their measures. Only the upper density must be nonnegative. -/
theorem law_le_iff [SigmaFinite μ] (hf : Measurable f) (hg : ∀ x, 0 ≤ g x) :
    law μ f ≤ law μ g ↔ f ≤ᵐ[μ] g := by
  constructor
  · intro h
    have he : (fun x => ENNReal.ofReal (f x)) ≤ᵐ[μ] fun x => ENNReal.ofReal (g x) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.ennreal_ofReal
      intro s hs _
      rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
      exact h s
    exact he.mono fun x hx => (ENNReal.ofReal_le_ofReal_iff (hg x)).mp hx
  intro h
  exact withDensity_mono (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem law_mass (hn : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    (law μ f).real Set.univ = ∫ x, f x ∂μ := by
  rw [Measure.real, law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

variable {ν : Measure Circle} {ρ : Circle → ℝ} {α β : Measure Circle}

theorem submeasure_profile [IsFiniteMeasure ν] (d : Profile ν ρ) (h : α ≤ law ν ρ) :
    ∃ u : Circle → ℝ, Profile ν u ∧ law ν u = α ∧ ∀ z, u z ≤ ρ z := by
  let _ : IsFiniteMeasure (law ν ρ) :=
    isFiniteMeasure_withDensity_ofReal d.mass.hasFiniteIntegral
  let _ := isFiniteMeasure_of_le _ h
  obtain ⟨v, u, a, b, _, hu, he⟩ := split_density d (Measure.sub_add_cancel_of_le h)
  refine ⟨u, b, hu, fun z => ?_⟩
  rw [he z]
  exact le_add_of_nonneg_left (a.nn z)

/-- A measure-level certificate for the retention condition. -/
theorem retains_of_measures [IsFiniteMeasure ν] (d : Profile ν ρ)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {C m : ℝ} (hC : 0 ≤ C)
    (h : α + β ≤ law ν ρ) (h₁ : α ≤ law ν (fun z => C * K a z))
    (h₂ : β ≤ law ν (fun z => C * K b z))
    (h₃ : m ≤ α.real Set.univ) (h₄ : m ≤ β.real Set.univ) : retains ν ρ a b m C := by
  obtain ⟨w, hw, he, hl⟩ := submeasure_profile d h
  obtain ⟨f, g, hf, hg, ef, eg, ew⟩ := split_density hw he.symm
  rw [← ef] at h₁ h₃
  rw [← eg] at h₂ h₄
  rw [law_mass hf.nn hf.mass] at h₃
  rw [law_mass hg.nn hg.mass] at h₄
  refine ⟨f, g, hf.meas, hg.meas, hf.mass, hg.mass, ae_of_all _ (fun z => ?_), ?_, ?_, h₃, h₄⟩
  · exact ⟨hf.nn z, hg.nn z, (ew z).symm.trans_le (hl z)⟩
  · exact (law_le_iff hf.meas (fun z => mul_nonneg hC (K_pos ha z).le)).mp h₁
  · exact (law_le_iff hg.meas (fun z => mul_nonneg hC (K_pos hb z).le)).mp h₂

/-- Equivalent form used for constructions by selecting a distinguished
coordinate and the rest. No joint symmetry is assumed. -/
theorem retains_iff_measures [IsFiniteMeasure ν] (d : Profile ν ρ)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {C m : ℝ} (hC : 0 ≤ C) :
    retains ν ρ a b m C ↔
      ∃ α β : Measure Circle, α + β ≤ law ν ρ ∧
        α ≤ law ν (fun z => C * K a z) ∧ β ≤ law ν (fun z => C * K b z) ∧
        m ≤ α.real Set.univ ∧ m ≤ β.real Set.univ := by
  constructor
  · rintro ⟨f, g, mf, mg, hf, hg, hs, hu, hv, hm, hn⟩
    let F z := max (f z) 0
    let G z := max (g z) 0
    have he : F =ᵐ[ν] f := hs.mono fun _ hz => max_eq_left hz.1
    have hk : G =ᵐ[ν] g := hs.mono fun _ hz => max_eq_left hz.2.1
    have hF (z) : 0 ≤ F z := le_max_right _ _
    have hG (z) : 0 ≤ G z := le_max_right _ _
    have mF : Measurable F := mf.max measurable_const
    have mG : Measurable G := mg.max measurable_const
    refine ⟨law ν F, law ν G, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← law_add ν mF hF hG]
      apply (law_le_iff (mF.add mG) d.nn).mpr
      filter_upwards [he, hk, hs] with z hz hy hx
      exact (congrArg₂ (· + ·) hz hy).trans_le hx.2.2
    · exact (law_le_iff mF (fun z => mul_nonneg hC (K_pos ha z).le)).mpr (he.trans_le hu)
    · exact (law_le_iff mG (fun z => mul_nonneg hC (K_pos hb z).le)).mpr (hk.trans_le hv)
    · rwa [law_mass hF (hf.congr he.symm), integral_congr_ae he]
    · rwa [law_mass hG (hg.congr hk.symm), integral_congr_ae hk]
  rintro ⟨α, β, h, h₁, h₂, h₃, h₄⟩
  exact retains_of_measures d ha hb hC h h₁ h₂ h₃ h₄

end Thermal.Stability.Rate
