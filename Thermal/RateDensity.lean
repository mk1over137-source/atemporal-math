/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePartition

@[expose] public section

/-!
# Splitting finite entropy densities without exceptional representatives

Take one derivative against the total law. Clipping it gives pointwise
bounds even on the null set where the derivative is unconstrained.
Take the other density by subtraction.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

private theorem entropy_abs {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    |x * log x| ≤ 1 + |y * log y| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [self_sub_one_le_mul_log hx, hx, abs_nonneg (y * log y)]
  rcases le_total x 1 with hx1 | hx1
  · exact (mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx hx1)).trans (by positivity)
  have hu := mul_le_mul h (log_le_log (zero_lt_one.trans_le hx1) h)
    (log_nonneg hx1) (hx.trans h)
  exact hu.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

/-- Every subdensity inherits finite entropy on a finite measure space. -/
theorem subdensity_entropy [IsFiniteMeasure μ] (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ g x) (he : Integrable (fun x => g x * log (g x)) μ) :
    Integrable (fun x => f x * log (f x)) μ := by
  refine ((integrable_const (1 : ℝ)).add he.abs).mono'
    (hf.mul hf.log).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact (norm_eq_abs _).trans_le (entropy_abs (hn x) (hle x))

theorem scaled_entropy (hn : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (he : Integrable (fun x => f x * log (f x)) μ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => c * f x * log (c * f x)) μ := by
  refine ((hi.const_mul (c * log c)).add (he.const_mul c)).congr
    (ae_of_all _ fun x => ?_)
  change c * log c * f x + c * (f x * log (f x)) = c * f x * log (c * f x)
  rcases (hn x).eq_or_lt with h | h
  · simp [← h]
  rw [log_mul hc.ne' h.ne']
  ring

/-- The measure of a nonnegative real density, using the same convention as
the summed marginal. -/
def law (μ : Measure X) (f : X → ℝ) := μ.withDensity fun x => ENNReal.ofReal (f x)

theorem law_add (μ : Measure X) (hf : Measurable f)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) :
    law μ (fun x => f x + g x) = law μ f + law μ g := by
  unfold law
  rw [← withDensity_add_left hf.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun x => ENNReal.ofReal_add (hp x) (hq x))

theorem law_scale (μ : Measure X) (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    law μ (fun x => c * f x) = ENNReal.ofReal c • law μ f := by
  unfold law
  rw [← withDensity_smul _ hf.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun _ => ENNReal.ofReal_mul hc)

private theorem clipped_derivative {ξ α : Measure X} [IsFiniteMeasure ξ] (h : α ≤ ξ) :
    ∃ t : X → ℝ, Measurable t ∧ (∀ x, 0 ≤ t x) ∧ (∀ x, t x ≤ 1) ∧ law ξ t = α := by
  let := isFiniteMeasure_of_le ξ h
  let t x := min (α.rnDeriv ξ x).toReal 1
  refine ⟨t, (α.measurable_rnDeriv ξ).ennreal_toReal.min measurable_const,
    fun x => le_min ENNReal.toReal_nonneg zero_le_one, fun _ => min_le_right _ _, ?_⟩
  refine Eq.trans (withDensity_congr_ae ?_)
    (α.withDensity_rnDeriv_eq ξ (Measure.absolutelyContinuous_of_le h))
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  change α.rnDeriv ξ x ≤ 1 at hx
  have ht := ENNReal.toReal_mono ENNReal.one_ne_top hx
  rw [ENNReal.toReal_one] at ht
  exact (congrArg ENNReal.ofReal (min_eq_left ht)).trans
    (ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne)

private theorem complementary_measure {α β : Measure X} [IsFiniteMeasure α]
    (h : α + β = law μ g)
    (hf : Measurable f) (hp : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ g z)
    (he : law μ f = α) : law μ (fun z => g z - f z) = β := by
  have hs : α + law μ (fun z => g z - f z) = α + β := by
    rw [h, ← he, ← law_add μ hf hp (fun z => sub_nonneg.mpr (hle z))]
    simp only [add_sub_cancel]
  ext E _
  exact (ENNReal.add_right_inj (measure_ne_top α E)).mp (congrArg (fun m : Measure X => m E) hs)

variable {ν : Measure Circle} {ρ : Circle → ℝ}

theorem Profile.subprofile [IsFiniteMeasure ν] (d : Profile ν ρ) {u : Circle → ℝ}
    (hm : Measurable u) (h0 : ∀ z, 0 ≤ u z) (h : ∀ z, u z ≤ ρ z) : Profile ν u :=
  ⟨hm, h0, d.mass.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [norm_eq_abs, abs_of_nonneg (h0 z)]; exact h z),
    subdensity_entropy hm h0 h d.ent⟩

/-- Split the density of α + β exactly everywhere, including on its zero set. -/
theorem split_density [IsFiniteMeasure ν] (d : Profile ν ρ) {α β : Measure Circle}
    (h : α + β = law ν ρ) :
    ∃ u v : Circle → ℝ, Profile ν u ∧ Profile ν v ∧ law ν u = α ∧ law ν v = β ∧
      ∀ z, ρ z = u z + v z := by
  have ha : α ≤ law ν ρ := h ▸ le_add_of_nonneg_right (show 0 ≤ β from bot_le)
  let _ : IsFiniteMeasure (law ν ρ) :=
    isFiniteMeasure_withDensity_ofReal d.mass.hasFiniteIntegral
  let := isFiniteMeasure_of_le _ ha
  obtain ⟨t, ht, h0, h1, he⟩ := clipped_derivative ha
  let u z := ρ z * t z
  have hu (z) : 0 ≤ u z := mul_nonneg (d.nn z) (h0 z)
  have hl (z) : u z ≤ ρ z := mul_le_of_le_one_right (d.nn z) (h1 z)
  have hm : Measurable u := d.meas.mul ht
  have heq : law ν u = α := by
    refine Eq.trans (withDensity_congr_ae ?_)
      ((withDensity_mul ν d.meas.ennreal_ofReal ht.ennreal_ofReal).trans he)
    exact ae_of_all _ fun z => ENNReal.ofReal_mul (d.nn z)
  refine ⟨u, fun z => ρ z - u z, d.subprofile hm hu hl,
    d.subprofile (d.meas.sub hm) (fun z => sub_nonneg.mpr (hl z))
      (fun z => sub_le_self _ (hu z)), heq, complementary_measure h hm hu hl heq, ?_⟩
  intro z
  ring

end Thermal.Stability.Rate
