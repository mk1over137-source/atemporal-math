/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePotentialTransfer

@[expose] public section

/-!
# Relative entropy bounds the signed potential in every frame

Move the pole to zero, retaining the exact relative entropy. The
bound is uniform in its original location.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u : Circle → ℝ} {a : ℂ} {N : ℝ}

theorem uniform_zero (ν : Measure Circle) [ν.IsHaarMeasure] (c : ℝ) (x : Circle) :
    circlePotential ν (fun _ => c) x = 0 := by
  have h := Sharp.potential ν 1 x
  rw [circlePotential] at h
  simp only [Sharp.ρ, Nat.cast_one, integral_const_mul] at h
  rw [circlePotential, integral_const_mul, (mul_eq_zero.mp h).resolve_left (by positivity),
    mul_zero]

theorem signed_potential (hν : ν.real Set.univ = 2 * π) (ha : ‖a‖ < 1)
    (d : Profile ν u) (hN : 0 < N) (hm : (∫ z, u z ∂ν) = N) :
    ∀ᵐ x ∂ν, |circlePotential ν u x - circlePotential ν (fun z => N * poissonP a z) x| ≤
      4 * relative ν u (fun z => N * poissonP a z) + 4 * N + 4 * (N / (2 * π)) * chordMass ν := by
  let v z := N * poissonP a z
  have hv : Continuous v := continuous_const.mul (poissonP_continuous ha)
  have e : Profile ν v := profile_continuous ν hv (fun z => (mul_pos hN (poissonP_pos ha z)).le)
  have he : (∫ z, u z ∂ν) = ∫ z, v z ∂ν := by
    unfold v
    rw [hm, integral_const_mul, poissonP_mass ν hν ha, mul_one]
  have ht : 0 < ν.real Set.univ := hν.symm ▸ two_pi_pos
  have hr := relative_moved (ν := ν) ha d.meas e.meas
  have hs : movedDensity ha v = fun _ => N / (2 * π) := reference_move ha N
  rw [hs] at hr
  have hb (z : Circle) := uniform_potential hν (d.moved ha) (div_pos hN two_pi_pos) z
  let B := 2 * relative ν u v + 2 * N + 2 * (N / (2 * π)) * chordMass ν
  have h : ∀ᵐ z ∂ν, |circlePotential ν (movedDensity ha u) z -
      circlePotential ν (movedDensity ha v) z| ≤ B := by
    rw [hs]
    refine ae_of_all _ fun z => ?_
    rw [uniform_zero, sub_zero]
    have h₁ := hb z
    rw [hr, mul_assoc (2 : ℝ) (N / (2 * π)), div_mul_cancel₀ _ two_pi_pos.ne'] at h₁
    exact h₁
  filter_upwards [signed_transfer ht ha d e he h] with x hx
  refine hx.trans ?_
  unfold B v
  exact le_of_eq (by ring)

end Thermal.Stability.Rate
