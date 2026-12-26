/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMixFourier
import LatticeWindow

/-! # Averaging point and interval inequalities without a change of constants -/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

variable {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
  {μ : ProbabilityMeasure X} {D : X → Ω → ℤ}

theorem finiteLaw.atom_count (v : Ω → ℤ) (k : ℤ) :
    atom (finiteLaw v) k =
      ((Finset.univ.filter (fun i => v i = k)).card : ℝ) / Fintype.card Ω := by
  rw [atom,← integral_indicator_one (measurableSet_singleton k),finiteLaw.integral,smul_eq_mul]
  simp [Set.indicator_apply,Finset.sum_boole,div_eq_inv_mul]

/-- Every event probability is the average of the corresponding
conditional finite probabilities. -/
theorem mixed.event (hD : ∀ i, Measurable fun x => D x i) (s : Set ℤ) :
    Integrable (fun x => (finiteLaw (D x) : Measure ℤ).real s) (μ : Measure X) ∧
    (mixed μ D : Measure ℤ).real s =
      ∫ x, (finiteLaw (D x) : Measure ℤ).real s ∂(μ : Measure X) := by
  have hs := s.to_countable.measurableSet
  simpa only [integral_indicator_one hs] using mixed.integral (μ := μ) hD
    (g := s.indicator (1 : ℤ → ℝ)) ((integrable_const (1 : ℝ)).indicator hs)

variable {L U T n c C : ℝ} {k : ℤ}

theorem mixed.atom_le (hD : ∀ i, Measurable fun x => D x i)
    (h : ∀ᵐ x ∂(μ : Measure X), T * atom (finiteLaw (D x)) k ≤ U) :
    T * atom (mixed μ D) k ≤ U := by
  obtain ⟨hi,he⟩ := mixed.event (μ := μ) hD {k}
  have ht := integral_mono_ae (hi.const_mul T) (integrable_const U) h
  rw [atom,he,← integral_const_mul]
  simpa using ht

theorem mixed.le_atom (hD : ∀ i, Measurable fun x => D x i)
    (h : ∀ᵐ x ∂(μ : Measure X), L ≤ T * atom (finiteLaw (D x)) k) :
    L ≤ T * atom (mixed μ D) k := by
  obtain ⟨hi,he⟩ := mixed.event (μ := μ) hD {k}
  have ht := integral_mono_ae (integrable_const L) (hi.const_mul T) h
  rw [atom,he,← integral_const_mul]
  simpa using ht

theorem mixed.smoothed (hD : ∀ i, Measurable fun x => D x i)
    (h : ∀ᵐ x ∂(μ : Measure X), Smoothed (finiteLaw (D x)) n c C) :
    Smoothed (mixed μ D) n c C := by
  intro l
  obtain ⟨hi,he⟩ := mixed.event (μ := μ) hD
    {i : ℤ | |(i:ℝ)/n^2 - l/n^2| ≤ 2 * width n}
  rw [he]
  simpa using integral_mono_ae (integrable_const _) hi (h.mono (fun _ hs => hs l))

end
end LatticeLimit
