/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.InverseTransfer
import Thermal.CayleyModel
import Thermal.Sharp

/-!
# An explicit line extremizer throughout the Dyson range
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Sharp

open Cayley

/-- The inverse image of the Dyson law realizes the line constant
for every exponent from zero (excluded) through one. -/
theorem line_attains {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    let q := lineJoint (P n γ)
    let r := lineDensity (ρ n)
    LineData q r ∧
      γ * (∫ x, ∫ y, r x * r y * -log |x - y|) + (1 - γ) * (∫ x, r x * log (r x)) -
        cost n γ = 2 * γ * (∫ x, q x * pairSum x ∂μ) + ∫ x, q x * log (q x) ∂μ := by
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  obtain ⟨hρ, h0, hP, hp, hm, h1, hE, hH, hS, he⟩ := attains angle hν hn hγ
  have h := inverse_data hn hρ h0 hP hp hm h1 hE hH hS
  refine ⟨h, ?_⟩
  have heq := inverse_transfer hP hρ h γ
  dsimp only at heq he ⊢
  rw [cost, ite_eq_left hγ']
  linarith only [heq, he]

theorem lineDensity_eq (n : ℕ) (x : ℝ) : lineDensity (ρ n) x = n / (π * (1 + x ^ 2)) := by
  rw [lineDensity, ρ, jac]
  have hx := LogGas.one_add_sq_pos x
  field_simp

end Thermal.Sharp
