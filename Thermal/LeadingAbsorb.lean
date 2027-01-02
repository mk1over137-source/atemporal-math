/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRoughPrice
public import Thermal.LeadingCapBudget

@[expose] public section

/-!
# Absorbing a small multiple of the two errors
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem rough_bounded (ν : Measure Circle) (m : ℕ) (c L : ℝ)
    (hg : 0 < g) (hγ : Tendsto γ atTop (𝓝 g)) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop, roughFactor ν m c L (γ j) ≤ D := by
  have h : ContinuousAt (roughFactor ν m c L) g := by
    have hi := threshold_continuousAt (m + 1) hg.le
    unfold roughFactor
    fun_prop
  exact ⟨_, add_pos (show 0 < roughFactor ν m c L g from exp_pos _) one_pos,
    (h.tendsto.comp hγ).eventually (ge_mem_nhds (lt_add_one _))⟩

theorem absorb {D X Y B Z A R V F T : ℝ} (hc : 0 < c) (hd : 0 < D)
    (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hv : V ≤ T * B) (hf : F ≤ X * B)
    (hz : Z ≤ R * F + (A * V + (c / (2 * D)) * Y)) (hi : c * Y ≤ L * B + D * Z) :
    Y ≤ (2 * (L + D * (R * X + A * T)) / c) * B := by
  have ht := mul_le_mul_of_nonneg_left (hz.trans
    (add_le_add (mul_le_mul_of_nonneg_left hf hr)
    (add_le_add_left (mul_le_mul_of_nonneg_left hv ha) _))) hd.le
  have he : D * (c / (2 * D)) = c / 2 := by field_simp
  rw [mul_add D, mul_add D (A * _), ← mul_assoc D (c / _), he] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hi, ht]

end Thermal.Stability.Rate.Leading
