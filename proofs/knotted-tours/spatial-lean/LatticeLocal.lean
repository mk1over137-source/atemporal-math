/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeConvergence

/-! # Analytic local limit conclusions with explicit probabilistic inputs -/

open MeasureTheory Filter Topology
open scoped Real ContDiff
namespace LatticeLimit

noncomputable section

private theorem finite_moments {ν : ProbabilityMeasure ℝ} (hi : Integrable (cyclicChar ν))
    (hf : Continuous (density ν)) {c C : ℝ} (hc : 0 < c)
    (hu : ∀ x, density ν x ≤ C * Real.exp (-c * Real.sqrt |x|)) (k : ℕ) :
    Integrable (fun x => x^k) (ν : Measure ℝ) := by
  rw [eq_withDensity hi,integrable_withDensity_iff hf.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg ν _)]
  have he := integrable_envelope (by norm_num : (0:ℝ) < 1/2) hc C k
  refine he.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [norm_mul,norm_pow, Real.norm_of_nonneg (density_nonneg ν _),Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (hu x) (by positivity)

/-- Smoothness and identification as a probability density, convergence
of every finite difference, the tails, peak, moving atoms, convergence
of moments and failure of moment determinacy. The inputs are weak
convergence, decay on one period, bounds on a growing central window
and control of higher moments. -/
theorem local_law {T R : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℤ} {ν : ProbabilityMeasure ℝ}
    (hT : Tendsto T atTop atTop) (hR : Tendsto R atTop atTop)
    (hw : Tendsto (fun n => scaled (μ n) (T n)) atTop (𝓝 ν))
    {a b B c C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ n in atTop, Decay (μ n) (T n) a b B) (hh : Window T R μ c C)
    (hm : Controlled (fun n => scaled (μ n) (T n))) :
    ContDiff ℝ ∞ (density ν) ∧ (∀ x, 0 < density ν x) ∧
    (∫ x, density ν x) = 1 ∧
    (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (density ν x)) ∧
    (∀ x, c * Real.exp (-C * Real.sqrt |x|) ≤ density ν x ∧
      density ν x ≤ C * Real.exp (-c * Real.sqrt |x|)) ∧
    (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      ‖(T n : ℂ) ^ (j + 1) * difference^[j] (mass (μ n)) k -
        iteratedDeriv j (fun x => (density ν x : ℂ)) (k / T n)‖ < ε) ∧
    (∃ x, (∀ y, density ν y ≤ density ν x) ∧
      Tendsto (fun n => T n * largest (μ n)) atTop (𝓝 (density ν x))) ∧
    (∀ (k : ℕ → ℤ) (x : ℝ), Tendsto (fun n => (k n:ℝ) / T n) atTop (𝓝 x) →
      Tendsto (fun n => T n * atom (μ n) (k n)) atTop (𝓝 (density ν x))) ∧
    (∀ k : ℕ, Tendsto (fun n => ∫ x, x^k ∂(scaled (μ n) (T n) : Measure ℝ))
      atTop (𝓝 (∫ x, x^k ∂(ν : Measure ℝ)))) ∧ Indeterminate ν := by
  have hi := integrable_cyclicChar_of_weak hT μ ν hw ha hb hd
  obtain ⟨hs,_,_,_,hone,heq,_,hj⟩ := weak_lattice_density hT μ ν hw ha hb hd
  have hl := local_approx hT hw ha hb hd
  have he := hl.envelope hs.continuous hT hR hh
  have hpos (x : ℝ) : 0 < density ν x := lt_of_lt_of_le (by positivity) (he x).1
  obtain ⟨y,hy⟩ := maximum_of_upper hs.continuous (hpos 0) hc (fun x => (he x).2)
  have hf := finite_moments hi hs.continuous hc (fun x => (he x).2)
  exact ⟨hs,hpos,hone,heq,he,hj,⟨y,hy,hl.peak hs.continuous hT hy⟩,
    fun k _ h => hl.along k h hs.continuous.continuousAt,hm.moments hw hf,
    indeterminate_of_lower hi hf hC hc (fun x => (he x).1)⟩

end
end LatticeLimit
