/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EmpiricalFourier

/-! # Uniform error controls the value at zero and the peak height -/

open MeasureTheory Set
namespace DensityEstimate
noncomputable section

variable {N : ℕ}

/-- Peak height of the real part over the whole spatial line. -/
def samplePeak (B : ℝ) (w : Fin N → ℝ) : ℝ := ⨆ x, (estimate B w x).re

private theorem estimate_bdd (B : ℝ) (w : Fin N → ℝ) :
    BddAbove (range fun x => (estimate B w x).re) := by
  refine ⟨1 * volume.real (Icc (-B) B), forall_mem_range.mpr fun x => ?_⟩
  refine (Complex.re_le_norm _).trans ?_
  rw [estimate_eq]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro s _
  rw [norm_mul, wave_norm, mul_one]
  exact emp_le w s

/-- The arbitrary supremum is measurable because the functions are
continuous in the sample and the range at each sample is bounded above. -/
theorem measurable_samplePeak (B : ℝ) : Measurable (samplePeak (N := N) B) := by
  have h : LowerSemicontinuous (samplePeak (N := N) B) :=
    lowerSemicontinuous_ciSup (estimate_bdd B)
      (fun x => (Complex.continuous_re.comp (continuous_estimate B x)).lowerSemicontinuous)
  exact h.measurable

/-- A uniform deterministic error controls the difference of peak heights,
including when one or both suprema are not attained. -/
theorem samplePeak_error {B R : ℝ} {w : Fin N → ℝ} {f : ℝ → ℝ}
    (h : ∀ x, |(estimate B w x).re - f x| ≤ R) :
    |samplePeak B w - ⨆ x, f x| ≤ R := by
  have hm (x : ℝ) : (estimate B w x).re ≤ samplePeak B w := le_ciSup (estimate_bdd B w) x
  have hu (x : ℝ) : f x ≤ R + samplePeak B w :=
    (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h x)).2).trans (add_le_add le_rfl (hm x))
  have hf : BddAbove (range f) := ⟨_, forall_mem_range.mpr hu⟩
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (ciSup_le fun x => ?_),
    sub_le_iff_le_add.mpr (ciSup_le hu)⟩
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h x)).1).trans
    (add_le_add le_rfl (le_ciSup hf x))

/-- The same expected uniform bound holds for the error at zero and the
error of the peak height of the real estimator. -/
theorem expected_zero_peak {μ : Measure ℝ} {B R : ℝ} {f : ℝ → ℝ}
    (hi : Integrable (supError B (fun x => (f x : ℂ))) (Measure.pi (fun _ : Fin N => μ)))
    (hc : ∀ (w : Fin N → ℝ) x, ‖estimate B w x - (f x : ℂ)‖ ≤
      supError B (fun y => (f y : ℂ)) w)
    (he : (∫ w : Fin N → ℝ, supError B (fun x => (f x : ℂ)) w
      ∂Measure.pi (fun _ => μ)) ≤ R) :
    (∫ w : Fin N → ℝ, |(estimate B w 0).re - f 0| ∂Measure.pi (fun _ => μ)) ≤ R ∧
    (∫ w : Fin N → ℝ, |samplePeak B w - ⨆ x, f x| ∂Measure.pi (fun _ => μ)) ≤ R := by
  have hr (w : Fin N → ℝ) (x : ℝ) :
      |(estimate B w x).re - f x| ≤ supError B (fun y => (f y : ℂ)) w := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans (hc w x)
  have hb (g : (Fin N → ℝ) → ℝ) (hg : Measurable g)
      (hd : ∀ w, |g w| ≤ supError B (fun y => (f y : ℂ)) w) :
      (∫ w, |g w| ∂Measure.pi (fun _ => μ)) ≤ R := by
    have hint : Integrable g (Measure.pi (fun _ => μ)) :=
      hi.mono' hg.aestronglyMeasurable (.of_forall fun w => by simpa using hd w)
    exact (integral_mono hint.abs hi hd).trans he
  exact ⟨hb _ ((Complex.continuous_re.comp (continuous_estimate B 0)).measurable.sub_const _)
    (fun w => hr w 0), hb _ ((measurable_samplePeak B).sub_const _)
    (fun w => samplePeak_error (hr w))⟩

end

end DensityEstimate
