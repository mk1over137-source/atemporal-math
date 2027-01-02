/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDensity

@[expose] public section

/-!
# Conditional finite laws for a measurable event

Split the summed marginal before normalizing. The same representative of the
original intensity then works in all the pointwise domination inequalities.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

/-- The sum of coordinate pushforwards before normalization. -/
def intensity (ν : Measure Circle) (P : (Fin n → Circle) → ℝ) : Measure Circle :=
  ∑ i : Fin n, (law (Measure.pi (fun _ => ν)) P).map fun x => x i

private theorem intensity_scale (ν : Measure Circle) (hm : Measurable P)
    {c : ℝ} (hc : 0 ≤ c) :
    intensity ν (fun x => c * P x) = ENNReal.ofReal c • intensity ν P := by
  unfold intensity
  rw [law_scale _ hm hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Measure.map_smul _ (measurable_pi_apply i).aemeasurable

private theorem intensity_split (d : CircleData ν P ρ) {E : Set (Fin n → Circle)}
    (hm : MeasurableSet E) :
    intensity ν (Eᶜ.indicator P) + intensity ν (E.indicator P) = law ν ρ := by
  have h (s : Set (Fin n → Circle)) (x) : 0 ≤ s.indicator P x :=
    Set.indicator_nonneg (fun _ _ => d.hp _) x
  have he : (fun x => Eᶜ.indicator P x + E.indicator P x) = P := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  have hi : intensity ν P = law ν ρ := d.hm
  rw [← hi]
  unfold intensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Measure.map_add _ _ (measurable_pi_apply i),
    ← law_add _ (d.hP.indicator hm.compl) (h Eᶜ) (h E), he]

private theorem partLaw (d : CircleData ν P ρ) {E : Set (Fin n → Circle)}
    (hm : MeasurableSet E) {p : ℝ} (hp : 0 < p)
    (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p)
    {u : Circle → ℝ} (a : Profile ν u) (hu : law ν u = intensity ν (E.indicator P)) :
    CircleData ν (fun x => p⁻¹ * E.indicator P x) (fun z => p⁻¹ * u z) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  have hs : ∀ x, 0 ≤ E.indicator P x := fun x => Set.indicator_nonneg (fun _ _ => d.hp _) x
  have hc := inv_pos.mpr hp
  have hi := Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  refine ⟨measurable_const.mul a.meas, fun z => mul_nonneg hc.le (a.nn z),
    measurable_const.mul (d.hP.indicator hm), fun x => mul_nonneg hc.le (hs x), ?_, ?_, ?_,
    ?_, scaled_entropy a.nn a.mass a.ent hc⟩
  · change intensity ν (fun x => p⁻¹ * E.indicator P x) = law ν (fun z => p⁻¹ * u z)
    rw [intensity_scale ν (d.hP.indicator hm) hc.le, law_scale ν a.meas hc.le, hu]
  · rw [integral_const_mul, integral_indicator hm, he, inv_mul_cancel₀ hp.ne']
  · apply scaled_entropy hs (hi.indicator hm) _ hc
    refine (d.hE.indicator hm).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ E <;> simp [hx]
  · refine ((d.hH.indicator hm).const_mul p⁻¹).congr (ae_of_all μ fun x => ?_)
    by_cases hx : x ∈ E <;> simp [hx, mul_assoc]

/-- Two conditional laws. These are pointwise choices of representatives.
The normalized formulas fix the joint laws on the event and its complement. -/
theorem conditional_laws [IsFiniteMeasure ν] (hn : 0 < n) (d : CircleData ν P ρ)
    {E : Set (Fin n → Circle)} (hm : MeasurableSet E) {p : ℝ}
    (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p) (hp : 0 < p) (hq : p < 1) :
    let Q x := (1 - p)⁻¹ * Eᶜ.indicator P x
    let T x := p⁻¹ * E.indicator P x
    ∃ u v : Circle → ℝ, CircleData ν Q u ∧ CircleData ν T v ∧
      P = mix p Q T ∧ ρ = mix p u v ∧ (∀ z, p * v z ≤ ρ z) ∧
      (∀ x, Q x = 0 ∨ T x = 0) ∧ (∀ x, 0 < T x → x ∈ E) := by
  have hc := sub_pos.mpr hq
  have hi := Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  have hf : (∫ x in Eᶜ, P x ∂Measure.pi (fun _ => ν)) = 1 - p := by
    have h := integral_add_compl hm hi
    rw [d.h1, he] at h
    linarith only [h]
  obtain ⟨a, b, ha, hb, ea, eb, eq⟩ :=
    split_density (profile_of_law hn d) (intensity_split d hm)
  refine ⟨_, _, partLaw d hm.compl hc hf ha ea, partLaw d hm hp he hb eb, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ E <;> simp [mix, hx, hp.ne', hc.ne']
  · funext z
    simp only [mix, mul_inv_cancel_left₀ hp.ne', mul_inv_cancel_left₀ hc.ne', eq z]
  · intro z
    rw [mul_inv_cancel_left₀ hp.ne', eq z]
    exact le_add_of_nonneg_left (ha.nn z)
  · intro x
    by_cases hx : x ∈ E <;> simp [hx]
  · intro x hx
    by_contra h
    simp [h] at hx

/-- The identity now starts with a single law and an event, including pointwise
support and the domination needed for the exceptional reference. -/
theorem conditional_deficit [ν.IsHaarMeasure] (γ : ℝ) (hn : 0 < n)
    (d : CircleData ν P ρ) {E : Set (Fin n → Circle)} (hm : MeasurableSet E)
    {p : ℝ} (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p) (hp : 0 < p) (hq : p < 1) :
    let Q x := (1 - p)⁻¹ * Eᶜ.indicator P x
    let T x := p⁻¹ * E.indicator P x
    ∃ u v : Circle → ℝ, CircleData ν Q u ∧ CircleData ν T v ∧ ρ = mix p u v ∧
      LogReference ν u ρ ∧ LogReference ν v ρ ∧
      deficit ν γ P ρ =
        (1 - p) * deficit ν γ Q u + p * deficit ν γ T v - binEntropy p +
          γ * p * (1 - p) * differenceEnergy ν v u +
          (1 - γ) * ((1 - p) * relative ν u ρ + p * relative ν v ρ) := by
  obtain ⟨u, v, hu, hv, hP, hρ, -, hd, -⟩ := conditional_laws hn d hm he hp hq
  have c : Profile ν (mix p u v) := hρ ▸ profile_of_law hn d
  obtain ⟨r, s⟩ := mix_references hp hq (profile_of_law hn hu) (profile_of_law hn hv) c
  refine ⟨u, v, hu, hv, hρ, hρ.symm ▸ r, hρ.symm ▸ s, ?_⟩
  exact (congrArg₂ (deficit ν γ) hP hρ).trans
    (by rw [hρ]; exact mix_deficit γ hn hp hq hu hv c (ae_of_all _ hd))

end Thermal.Stability.Rate
