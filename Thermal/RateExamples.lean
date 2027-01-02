/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrame

@[expose] public section

/-!
# Finite laws by domination

An almost everywhere bound on a candidate joint law suffices. It gives
one compatible version of the total density without choosing a density
for each coordinate projection.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : X → ℝ}

private theorem dominated_entropy [IsFiniteMeasure μ] (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, 0 ≤ g x) (h : f ≤ᵐ[μ] g)
    (he : Integrable (fun x => g x * log (g x)) μ) :
    Integrable (fun x => f x * log (f x)) μ := by
  have hh := subdensity_entropy (hf.min hg) (fun x => le_min (h₀ x) (h₁ x))
    (fun x => min_le_right _ _) he
  refine hh.congr ?_
  filter_upwards [h] with x hx
  simp only [min_eq_left hx]

private theorem dominated_pair {k : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (hk : Measurable k) (h : f ≤ᵐ[μ] g) (he : Integrable (fun x => g x * k x) μ) :
    Integrable (fun x => f x * k x) μ := by
  apply he.mono (hf.mul hk).aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [Pi.mul_apply, norm_mul, norm_mul, Real.norm_of_nonneg (h₀ x), Real.norm_of_nonneg ((h₀ x).trans hx)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

variable {n : ℕ} {ν : Measure Circle} {P Q : (Fin n → Circle) → ℝ}
  {ρ : Circle → ℝ} {B : ℝ}

theorem intensity_mono (h : P ≤ᵐ[Measure.pi (fun _ => ν)] Q) :
    intensity ν P ≤ intensity ν Q := by
  have hh : law (Measure.pi fun _ => ν) P ≤ law (Measure.pi fun _ => ν) Q :=
    withDensity_mono (h.mono fun _ h' => ENNReal.ofReal_le_ofReal h')
  exact Finset.sum_le_sum fun i _ => Measure.map_mono hh (measurable_pi_apply i)

/-- Multiplying the unnormalized joint density multiplies its intensity. -/
theorem scaled_intensity (ν : Measure Circle) (hP : Measurable P) (hB : 0 ≤ B) :
    intensity ν (fun y => B * P y) = ENNReal.ofReal B • intensity ν P := by
  unfold intensity
  rw [law_scale _ hP hB, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Measure.map_smul _ (measurable_pi_apply i).aemeasurable

theorem sum_intensity (ν : Measure Circle) (hP : Measurable P)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) :
    intensity ν (fun y => P y + Q y) = intensity ν P + intensity ν Q := by
  unfold intensity
  rw [law_add _ hP hp hq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Measure.map_add _ _ (measurable_pi_apply i)

theorem dominated_marginal [IsFiniteMeasure ν] (d : Profile ν ρ)
    (hm : HasSummedMarginal (Measure.pi fun _ => ν) ν Q ρ)
    (hq : Measurable Q) (hB : 0 < B)
    (h : P ≤ᵐ[Measure.pi (fun _ => ν)] fun x => B * Q x) :
    ∃ w : Circle → ℝ, Profile ν w ∧ intensity ν P = law ν w ∧ ∀ z, w z ≤ B * ρ z := by
  have hw : Profile ν (fun z => B * ρ z) :=
    ⟨measurable_const.mul d.meas, fun z => mul_nonneg hB.le (d.nn z),
     d.mass.const_mul B, scaled_entropy d.nn d.mass d.ent hB⟩
  have hi := intensity_mono h
  have he : intensity ν Q = law ν ρ := hm
  rw [scaled_intensity ν hq hB.le, he, ← law_scale ν d.meas hB.le] at hi
  obtain ⟨w, a, hw', hl⟩ := submeasure_profile hw hi
  exact ⟨w, a, hw'.symm, hl⟩

/-- Every probability density below a constant multiple of an existing
finite law is itself a finite law. -/
theorem dominated_data [IsFiniteMeasure ν] (hn : 0 < n) (a : CircleData ν Q ρ) (hB : 0 < B)
    (hm : Measurable P) (hp : ∀ y, 0 ≤ P y) (h₁ : (∫ y, P y ∂Measure.pi (fun _ => ν)) = 1)
    (h : P ≤ᵐ[Measure.pi (fun _ => ν)] fun y => B * Q y) :
    ∃ w : Circle → ℝ, CircleData ν P w ∧ ∀ z, w z ≤ B * ρ z := by
  have d : Profile ν ρ := ⟨a.hρ, a.h0, a.density_integrable hn, a.hS⟩
  have hq := Integrable.of_integral_ne_zero (a.h1.trans_ne one_ne_zero)
  obtain ⟨w, e, he, hw⟩ := dominated_marginal d a.hm a.hP hB h
  refine ⟨w, ⟨e.meas, e.nn, hm, hp, he, h₁, ?_, ?_, e.ent⟩, hw⟩
  · exact dominated_entropy hm (measurable_const.mul a.hP) hp
      (fun y => mul_nonneg hB.le (a.hp y)) h (scaled_entropy a.hp hq a.hE hB)
  · apply dominated_pair hm hp (by unfold pairSum; fun_prop) h
    simpa only [mul_assoc] using a.hH.const_mul B

theorem reference_data [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π) (n : ℕ)
    {γ : ℝ} (hγ : 0 < γ) : CircleData ν (Sharp.P n γ) (Sharp.ρ n) := by
  let _ := Weighted.haar_nullSingleton ν
  refine ⟨measurable_const, fun _ => div_nonneg (Nat.cast_nonneg _) two_pi_pos.le,
    (Sharp.P_continuous n hγ.le).measurable, Sharp.P_nonneg n γ, Sharp.marginal ν hν n hγ.le,
    Sharp.P_mass ν hν n hγ.le, Sharp.P_entropy ν n hγ.le, Sharp.P_interaction ν n hγ, ?_⟩
  unfold Sharp.ρ
  exact integrable_const _

/-- The domination constant is finite for each sample. It need not be
bounded as the two cores separate. -/
theorem trial_data [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    {γ : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hm : Measurable P) (hp : ∀ y, 0 ≤ P y)
    (h₁ : (∫ y, P y ∂Measure.pi (fun _ => ν)) = 1)
    (h : P ≤ᵐ[Measure.pi (fun _ => ν)] fun y => B * Sharp.P n γ y) :
    ∃ w : Circle → ℝ, CircleData ν P w ∧ ∀ z, w z ≤ B * (n / (2 * π)) :=
  dominated_data hn (reference_data hν n hγ) hB hm hp h₁ h

end Thermal.Stability.Rate
