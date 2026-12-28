/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.FullLine
import Thermal.FullCircle
import Thermal.PacketOptimal

/-!
# Sharp constants at all positive inverse temperatures
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal

open Cayley

/-- Constants admissible for every joint density at the given inverse temperature. -/
def LineConstants (n : ℕ) (β : ℝ) : Set ℝ :=
  {c | ∀ (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ),
    Measurable P → (∀ x, 0 ≤ P x) → (∫ x, P x ∂Measure.pi (fun _ => volume)) = 1 →
    Measurable ρ → (∀ x, 0 ≤ ρ x) →
    HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ →
    Integrable (fun x => ρ x * log (1 + |x|)) → Integrable (fun x => ρ x * log⁺ (ρ x)) →
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    (((β / 2) * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
      (1 - β / 2) * (∫ x, ρ x * log (ρ x)) - c : ℝ) : EReal) ≤
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x))}

/-- The temperature-dependent expression is the smallest possible uniform cost. -/
theorem line_optimal {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n) :
    IsLeast (LineConstants n β) (cost n (β / 2)) := by
  refine ⟨fun _ _ => line_free_energy hβ hn, ?_⟩
  intro c hc
  by_contra! hlt
  obtain ⟨P, ρ, h, hb⟩ := Packet.counterexample (half_pos hβ) hn hlt
  have hu := hc P ρ h.law h.nonneg h.mass h.measurable h.positive h.marginal h.moment h.entropy
  dsimp only at hu hb
  rw [Extended.integral_eq h.finiteJ, Extended.integral_eq h.finiteH,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
  rw [show 2 * (β / 2) = β by ring] at hb
  exact hb.not_ge hu

/-- The corresponding uniform problem for ordinary arc length. -/
def CircleConstants (n : ℕ) (β : ℝ) : Set ℝ :=
  {c | ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
    Measurable ρ → (∀ x, 0 ≤ ρ x) → Measurable P → (∀ x, 0 ≤ P x) →
    HasSummedMarginal (Measure.pi fun _ : Fin n => angle) angle P ρ →
    (∫ x, P x ∂Measure.pi (fun _ => angle)) = 1 →
    Integrable (fun x => ρ x * log⁺ (ρ x)) angle →
    let μ := Measure.pi (fun _ : Fin n => angle)
    (((β / 2) * (∫ y, ρ y * circlePotential angle ρ y ∂angle) +
      (1 - β / 2) * (∫ y, ρ y * log (ρ y) ∂angle) - c : ℝ) : EReal) ≤
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x))}

/-- Sharpness transfers from the finite line competitors. -/
theorem circle_optimal {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n) :
    IsLeast (CircleConstants n β) (cost n (β / 2)) := by
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  refine ⟨fun _ _ => circle_free_energy angle hν hβ hn, ?_⟩
  intro c hc
  by_contra! hlt
  obtain ⟨P, ρ, h, hb⟩ := Packet.counterexample (half_pos hβ) hn hlt
  obtain ⟨hJ, hH, hS, -⟩ := h.transfer (β / 2)
  have h0 := density_nonneg h.positive
  have hi : Integrable (fun x => density ρ x * log⁺ (density ρ x)) angle := by
    refine hS.pos_part.congr (ae_of_all _ fun x => ?_)
    change max (density ρ x * log (density ρ x)) 0 = density ρ x * max 0 (log (density ρ x))
    rw [mul_max_of_nonneg _ _ (h0 x), mul_zero, max_comm]
  have hu := hc (joint P) (density ρ) (measurable_density h.measurable) h0
    (measurable_joint h.law) (joint_nonneg h.nonneg) (marginal h.law h.measurable h.marginal)
    h.joint_mass hi
  dsimp only at hu
  rw [Extended.integral_eq hJ, Extended.integral_eq hH,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
  refine hb.not_ge (h.line_of_circle ?_)
  simpa only [show 2 * (β / 2) = β by ring] using hu

end Thermal
