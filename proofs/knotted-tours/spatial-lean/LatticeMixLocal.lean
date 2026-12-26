/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMixVertex
import LatticeScale

/-! # From deterministic tour estimates to a local limit for random vertices -/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

open Filter Topology PlaneNull
open scoped ContDiff

/-- Product laws at each sample size, followed by a specified observable.
The law at each size can be chosen separately. -/
def vertexSequence (P : ℕ → ProbabilityMeasure Point)
    (A : ∀ n, (Fin n → Point) → ℤ) (n : ℕ) : ProbabilityMeasure ℤ :=
  (vertexLaw (Fin n) (P n)).map (A n)

/-- The weak limit is an input. All remaining probabilistic hypotheses
are estimates for deterministic vertex lists in general position under
the finite uniform permutation law. -/
theorem vertexLaw.local_law {P : ℕ → ProbabilityMeasure Point}
    {A : ∀ n, (Fin n → Point) → ℤ} {T R : ℕ → ℝ} {ν : ProbabilityMeasure ℝ}
    {a b B c C K : ℝ}
    (hp : ∀ n, PlanesNull (P n : Measure Point)) (hA : ∀ n, Measurable (A n))
    (hT : Tendsto T atTop atTop) (hR : Tendsto R atTop atTop)
    (hw : Tendsto (fun n => scaled (vertexSequence P A n) (T n)) atTop (𝓝 ν))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ n in atTop, ∀ x, GeneralPosition x → Decay (tourLaw (A n) x) (T n) a b B)
    (hh : ∀ n x, GeneralPosition x → High (tourLaw (A n) x) (T n) K)
    (hwin : ∀ᶠ n in atTop, ∀ x, GeneralPosition x → ∀ k : ℤ, |(k:ℝ)/T n| ≤ R n →
      c * Real.exp (-C * Real.sqrt |(k:ℝ)/T n|) ≤ T n * atom (tourLaw (A n) x) k ∧
      T n * atom (tourLaw (A n) x) k ≤ C * Real.exp (-c * Real.sqrt |(k:ℝ)/T n|)) :
    let μ := vertexSequence P A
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
  have hd' : ∀ᶠ n in atTop, Decay (vertexSequence P A n) (T n) a b B :=
    hd.mono fun n hn => vertexLaw.decay (hp n) (hA n) hn
  have hh' : ∀ n, High (vertexSequence P A n) (T n) K :=
    fun n => vertexLaw.high (hp n) (hA n) (hh n)
  have hi : Window T R (vertexSequence P A) c C := by
    filter_upwards [hwin] with n hn k hk
    have he := vertexLaw.exchangeable (ι := Fin n) (P n)
    have hg := (hp n).ae_generalPosition (Fin n)
    exact ⟨he.le_atom (hA n) (hg.mono (fun x hx => (hn x hx k hk).1)),
      he.atom_le (hA n) (hg.mono (fun x hx => (hn x hx k hk).2))⟩
  exact LatticeLimit.local_law hT hR hw ha hb hc hC hd' hi (high_control hh')

end
end LatticeLimit
