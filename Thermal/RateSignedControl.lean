/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedShift

@[expose] public section

/-!
# Uniform control of the central cut masses
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {ρ v : Circle → ℝ} {γ c A p : ℝ}

/-- A sufficiently large finite odd weight tests all central cuts at once. -/
theorem close_cuts (N A : ℝ) (hγ : 0 < γ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ν : Measure Circle} {ρ v : Circle → ℝ} {p : ℝ},
      Integrable ρ ν → (∀ z, 0 ≤ ρ z) → (∫ z, ρ z ∂ν) = N →
      Integrable v ν → (∀ z, 0 ≤ v z) → (∫ z, v z ∂ν) = N →
      axisMoment ν ρ < η → axisMoment ν v < η → c ≤ p →
      (∀ s : Finset ℕ, γ * p * ∑ k ∈ s, modeGap ν v ρ k ≤ A) →
      ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 → |localMass ν v t 1 - localMass ν ρ t 1| < 1 / 32 := by
  obtain ⟨s, hs, hw⟩ := odd_weight (1024 * A / (γ * c))
  obtain ⟨η, hη, h⟩ := odd_mass_uniform N s (by norm_num : (0 : ℝ) < 1 / 64)
  refine ⟨η, hη, ?_⟩
  intro ν ρ v p hi hn hm hv hv₀ hv' hρ hμ hp he t hl hu
  by_contra! hd
  have hb : (∑ k ∈ s, 1 / ((k : ℝ) + 1)) ≤ 1024 * ∑ k ∈ s, modeGap ν v ρ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => single_mode_cost
      (h hv hv₀ hv' hμ k hk (hs k hk) t hl hu)
      (h hi hn hm hρ k hk (hs k hk) t hl hu) hd)
  have h₀ := Finset.sum_nonneg (s := s) (fun k _ => modeGap_nonneg ν v ρ k)
  have ha := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hγ.le) h₀).trans
    (he s)
  have ht := (div_lt_iff₀ (mul_pos hγ hc)).mp (hw.trans_le hb)
  linarith only [ha, ht]
end Thermal.Stability.Rate
