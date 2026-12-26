/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMixExchange

/-! # Plane-null independent vertices in three-space

The estimates assumed below refer only to deterministic lists in general
position. Their constants survive averaging over the vertex law.
-/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

open PlaneNull

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ν : ProbabilityMeasure Point} {A : (ι → Point) → ℤ} {T a c C K n : ℝ}

/-- Unconditional decay on the whole closed frequency period. -/
theorem vertexLaw.decay (hp : PlanesNull (ν : Measure Point)) (hA : Measurable A)
    (hd : ∀ x, GeneralPosition x → Decay (tourLaw A x) T a c C) :
    Decay ((vertexLaw ι ν).map A) T a c C :=
  (vertexLaw.exchangeable ν).decay hA ((hp.ae_generalPosition ι).mono hd)

/-- Unconditional moment estimates, with integrability. -/
theorem vertexLaw.high (hp : PlanesNull (ν : Measure Point)) (hA : Measurable A)
    (hh : ∀ x, GeneralPosition x → High (tourLaw A x) T K) :
    High ((vertexLaw ι ν).map A) T K :=
  (vertexLaw.exchangeable ν).high hA ((hp.ae_generalPosition ι).mono hh)

/-- Transfer the lower bound on the smoothing intervals. -/
theorem vertexLaw.smoothed (hp : PlanesNull (ν : Measure Point)) (hA : Measurable A)
    (hh : ∀ x, GeneralPosition x → Smoothed (tourLaw A x) n c C) :
    Smoothed ((vertexLaw ι ν).map A) n c C :=
  (vertexLaw.exchangeable ν).smoothed hA ((hp.ae_generalPosition ι).mono hh)

/-- The upper bound holds on all integers and the lower bound on the
prescribed central window. All constants are unchanged. -/
theorem vertexLaw.points (hp : PlanesNull (ν : Measure Point)) (hA : Measurable A)
    {R : ℝ}
    (hu : ∀ x, GeneralPosition x → ∀ k : ℤ,
      T * atom (tourLaw A x) k ≤ C * Real.exp (-c * Real.sqrt |(k:ℝ)/T|))
    (hl : ∀ x, GeneralPosition x → ∀ k : ℤ, |(k:ℝ)/T| ≤ R →
      c * Real.exp (-C * Real.sqrt |(k:ℝ)/T|) ≤ T * atom (tourLaw A x) k) :
    (∀ k : ℤ, T * atom ((vertexLaw ι ν).map A) k ≤ C * Real.exp (-c * Real.sqrt |(k:ℝ)/T|)) ∧
    (∀ k : ℤ, |(k:ℝ)/T| ≤ R →
      c * Real.exp (-C * Real.sqrt |(k:ℝ)/T|) ≤ T * atom ((vertexLaw ι ν).map A) k) := by
  have he := vertexLaw.exchangeable (ι := ι) ν
  have hg := hp.ae_generalPosition ι
  exact ⟨fun k => he.atom_le hA (hg.mono (fun x hx => hu x hx k)),
    fun k hk => he.le_atom hA (hg.mono (fun x hx => hl x hx k hk))⟩

end
end LatticeLimit
