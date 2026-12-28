/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.EqualIntensity
import Thermal.EqualTransfer
import Thermal.EqualCommonMarginal

/-!
# Constructive attainment from every admissible parameter list
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal

variable {n : ℕ}

open Mobius Cayley Real Set

/-- Every permitted list yields a probability law with that summed marginal
and equality on both spaces, including the singleton above the transition. -/
theorem realize_profiles {γ : ℝ} (hγ : 0 < γ) (hb : γ ≤ 1 ∨ n = 1) (hn : 0 < n)
    {a : Fin n → ℂ} (ha : ∀ i, ‖a i‖ < 1) (he : γ < 1 → ∀ i j, a i = a j) :
    let μ := Measure.pi fun _ : Fin n => angle
    let ρ := Rational.profile a
    let W := gibbsWeight (min γ 1) (chordProduct (n := n)) ρ (circlePotential angle ρ)
    let P := fun x => W x / ∫ y, W y ∂μ
    HasSummedMarginal μ angle P ρ ∧ (∫ x, P x ∂μ) = 1 ∧ AttainsBoth γ ρ P := by
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  have hr : Profiles angle n (min γ 1) (Rational.profile a) :=
    ⟨a, ha, fun h => he ((min_lt_iff.mp h).resolve_right (lt_irrefl _)), EventuallyEq.rfl⟩
  have ht := profile_attains hγ hb hn (Rational.profile_continuous ha).measurable
    (Rational.profile_nonneg ha) hr
  dsimp only at ht ⊢
  rcases lt_or_ge γ 1 with hlt | hge
  · let i : Fin n := ⟨0, hn⟩
    have hp : Rational.profile a =ᵐ[angle] fun z => (n : ℝ) * K (a i) z / (2 * π) := by
      filter_upwards with z
      simp [Rational.profile, fun j => he hlt j i]
    have hq := (lt_min hγ one_pos).le
    have hm := one_marginal hν hn (ha i) hp hq
    have h1 := one_mass hν hn (ha i) hp hq
    exact ⟨hm, h1, ht hm h1⟩
  rw [min_eq_right hge] at ht ⊢
  obtain ⟨hm, h1⟩ := Rational.gibbs_marginal angle hν ha
  exact ⟨hm, h1, ht hm h1⟩

end Thermal
