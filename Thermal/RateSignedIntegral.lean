/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedData

@[expose] public section

/-!
# Linearity of circle modes in a mixture
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

variable {ν : Measure Circle} {u v : Circle → ℝ}

theorem power_integrable (hi : Integrable u ν) (j : ℕ) :
    Integrable (fun z => (u z : ℂ) * (z : ℂ) ^ j) ν := by
  exact hi.ofReal.mul_bdd (Circle.measurable_coe.pow_const j).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => by simp [norm_pow, Circle.norm_coe])

theorem mix_modes (hu : Integrable u ν) (hv : Integrable v ν) (p : ℝ) (k : ℕ) :
    circleModes ν (mix p u v) k =
      (1 - (p : ℂ)) * circleModes ν u k + (p : ℂ) * circleModes ν v k := by
  have h (z : Circle) : (mix p u v z : ℂ) * (z : ℂ) ^ (k + 1) =
      (1 - (p : ℂ)) * ((u z : ℂ) * (z : ℂ) ^ (k + 1)) +
      (p : ℂ) * ((v z : ℂ) * (z : ℂ) ^ (k + 1)) := by
    unfold mix
    push_cast
    ring
  unfold circleModes
  simp_rw [h]
  rw [integral_add ((power_integrable hu _).const_mul _) ((power_integrable hv _).const_mul _),
    integral_const_mul, integral_const_mul, map_add, map_mul, map_mul, map_sub, map_one,
    Complex.conj_ofReal]
  ring
end Thermal.Stability.Rate
