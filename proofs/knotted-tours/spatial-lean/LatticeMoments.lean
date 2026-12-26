/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeWave

/-! # Failure of uniqueness in the moment problem -/

namespace LatticeLimit

open MeasureTheory Filter
noncomputable section

private def law (f : ℝ → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f x))

private theorem law_prob {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1) : IsProbabilityMeasure (law f) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ENNReal.toReal_eq_one_iff]
  rwa [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
    hc.aestronglyMeasurable] at hm

private theorem law_moment {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (k : ℕ) :
    (∫ x, x^k ∂law f) = ∫ x, x^k * f x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hn _),mul_comm]

private theorem law_finite {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (k : ℕ) :
    Integrable (fun x => x^k) (law f) ↔ Integrable (fun x => x^k * f x) := by
  rw [law,integrable_withDensity_iff hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hn _)]

/-- Nonuniqueness among Borel probability laws with finite moments of every order. -/
def Indeterminate (ν : ProbabilityMeasure ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, μ ≠ ν ∧ ∀ k : ℕ,
    Integrable (fun x => x^k) (μ : Measure ℝ) ∧ Integrable (fun x => x^k) (ν : Measure ℝ) ∧
    (∫ x, x^k ∂(μ : Measure ℝ)) = ∫ x, x^k ∂(ν : Measure ℝ)

/-- A positive lower envelope is sufficient. No identification of the
density by its moments is used in proving the local limit. -/
theorem indeterminate_of_lower {ν : ProbabilityMeasure ℝ} (hi : Integrable (cyclicChar ν))
    (hf : ∀ k : ℕ, Integrable (fun x => x^k) (ν : Measure ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ x, b * Real.exp (-a * Real.sqrt |x|) ≤ density ν x) : Indeterminate ν := by
  let f := density ν
  let g (x : ℝ) := f x + b * wave a x
  have hc : Continuous f := Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_fst.inner continuous_snd) hi)
  have hn : ∀ x, 0 ≤ f x := density_nonneg ν
  have hgc : Continuous g := by unfold g wave; fun_prop
  have hgn (x : ℝ) : 0 ≤ g x := by
    have e := mul_le_mul_of_nonneg_left
      ((neg_le_abs (wave a x)).trans (wave_bound a x)) hb.le
    dsimp only [g,f]
    linarith [hl x]
  have hh : (ν : Measure ℝ) = law f := eq_withDensity hi
  have hfi (k : ℕ) : Integrable (fun x => x^k * f x) := (law_finite hc hn k).mp (hh ▸ hf k)
  have equal (k : ℕ) : (∫ x, x^k * g x) = ∫ x, x^k * f x := by
    simp only [g, mul_add, mul_left_comm _ b]
    rw [integral_add (hfi k) ((wave_integrable ha k).const_mul b),
      integral_const_mul, wave_zero ha, mul_zero, add_zero]
  have hg : (∫ x, g x) = 1 := by simpa [f,integral_density hi] using equal 0
  refine ⟨⟨law g,law_prob hgc hgn hg⟩,?_,fun k => ⟨?_,hf k,?_⟩⟩
  · intro he
    have e : law g = law f := (congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) he).trans hh
    have heq := (withDensity_eq_iff_of_sigmaFinite
      hgc.measurable.ennreal_ofReal.aemeasurable hc.measurable.ennreal_ofReal.aemeasurable).mp e
    have hgf : g = f := (Continuous.ae_eq_iff_eq volume hgc hc).mp
      (heq.mono fun x he => (ENNReal.ofReal_eq_ofReal_iff (hgn x) (hn x)).mp he)
    have z := congrFun hgf 0
    simp [g,wave,hb.ne'] at z
  · apply (law_finite hgc hgn k).mpr
    simp only [g,mul_add,mul_left_comm _ b]
    exact (hfi k).add ((wave_integrable ha k).const_mul b)
  · change (∫ x, x^k ∂law g) = _
    rw [hh,law_moment hgc hgn,law_moment hc hn,equal]

end
end LatticeLimit
