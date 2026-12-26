/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMix

/-! # Fourier decay and high moments under mixing -/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

variable {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
  {μ : ProbabilityMeasure X} {D : X → Ω → ℤ}

/-- The exponential used with a scaled integer and an ordinary angular frequency. -/
def integerWave (T t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((t : ℂ) * (((k : ℝ) / T : ℝ) : ℂ) * Complex.I)

theorem charFun_integral (ν : ProbabilityMeasure ℤ) (T t : ℝ) :
    charFun (scaled ν T) t = ∫ k, integerWave T t k ∂(ν : Measure ℤ) := by
  rw [scaled,charFun_apply_real,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  rfl

theorem finiteLaw.charFun (v : Ω → ℤ) (T t : ℝ) :
    MeasureTheory.charFun (scaled (finiteLaw v) T) t = 𝔼 i, integerWave T t (v i) := by
  rw [charFun_integral,finiteLaw.integral,Fintype.expect_eq_sum_div_card,
    Complex.real_smul,div_eq_inv_mul]
  push_cast
  rfl

theorem mixed.charFun (hD : ∀ i, Measurable fun x => D x i) (T t : ℝ) :
    MeasureTheory.charFun (scaled (mixed μ D) T) t =
      ∫ x, MeasureTheory.charFun (scaled (finiteLaw (D x)) T) t ∂(μ : Measure X) := by
  have h : Integrable (integerWave T t) (mixed μ D : Measure ℤ) := by
    refine (integrable_const (1 : ℝ)).mono'
      (continuous_of_discreteTopology.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [integerWave,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  simp only [charFun_integral]
  exact (mixed.integral hD h).2

variable {T a c C K : ℝ}

/-- A single envelope on the conditional characteristic functions
holds without any change of constants after mixing. -/
theorem mixed.decay (hD : ∀ i, Measurable fun x => D x i)
    (hd : ∀ᵐ x ∂(μ : Measure X), Decay (finiteLaw (D x)) T a c C) :
    Decay (mixed μ D) T a c C := by
  intro s hs
  rw [mixed.charFun hD]
  simpa using norm_integral_le_of_norm_le_const (hd.mono (fun _ h => h s hs))

/-- The conditional even moment bound gives joint integrability as
well as the numerical moment bound. -/
theorem mixed.high (hD : ∀ i, Measurable fun x => D x i)
    (hh : ∀ᵐ x ∂(μ : Measure X), High (finiteLaw (D x)) T K) :
    High (mixed μ D) T K := by
  intro j
  let g (k : ℤ) := |(k:ℝ)/T|^(2*j)
  let B := (K * (j:ℝ)^2)^(2*j)
  have hb : ∀ᵐ x ∂(μ : Measure X), (∫ k, g k ∂(finiteLaw (D x) : Measure ℤ)) ≤ B :=
    hh.mono fun _ h => (h j).2
  have hi : Integrable g (mixed μ D : Measure ℤ) := by
    have hnorm (k) : ‖g k‖ = g k := Real.norm_of_nonneg (by unfold g; positivity)
    apply mixed.integrable hD (B := B)
    simpa only [hnorm] using hb
  obtain ⟨hf,he⟩ := mixed.integral hD hi
  refine ⟨hi,?_⟩
  change (∫ k, g k ∂(mixed μ D : Measure ℤ)) ≤ B
  rw [he]
  simpa using integral_mono_ae hf (integrable_const B) hb

end
end LatticeLimit
