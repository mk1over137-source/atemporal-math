/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingUnitPrice
public import Thermal.LeadingCentreLimit

@[expose] public section

/-!
# Controlling both fitted densities by the nominal pair
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {m : ℕ} {ν : Measure Circle} {γ c L : ℝ} {w : Window m}

/-- A simultaneous comparison for both components before summing. -/
def dominatedPair (w : Window m) (R : ℝ) : Prop :=
  (∀ z, poissonP w.a z ≤ R * poissonP (poleAt w.x) z) ∧
  (∀ z, poissonP w.b z ≤ R * poissonP (-poleAt w.x) z)

theorem dominatedPair.bound {R : ℝ} (h : dominatedPair w R) (z : Circle) :
    w.σ z ≤ R * balancedPool m w.x z := by
  rw [Window.σ, balancedPool, pool_eq, pool_eq, mul_add, mul_left_comm R (m : ℝ)]
  exact add_le_add (h.1 z) (mul_le_mul_of_nonneg_left (h.2 z) (Nat.cast_nonneg _))

theorem Selected.four (s : Selected ν γ c L w) : dominatedPair w 4 := by
  have ha := poleAt_internal s.hx
  have hb : ‖-poleAt w.x‖ < 1 := by rwa [norm_neg]
  exact ⟨poisson_near_le ha s.ha (by rw [← nominal_left]; exact s.left), poisson_near_le hb s.hb s.right⟩

private theorem kernel_upper {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    K a z ≤ 1 / (1 - ‖a‖) ^ 2 := by
  have h := norm_sub_norm_le (1 : ℂ) (a * (z : ℂ))
  rw [norm_one, norm_mul, Circle.norm_coe, mul_one] at h
  exact div_le_div₀ zero_le_one (sub_le_self _ (sq_nonneg _))
    (sq_pos_of_pos (sub_pos.mpr ha)) (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) h 2)

theorem poisson_factor {a u : ℕ → ℂ} {R : ℝ} (hu : ∀ j, ‖u j‖ < 1)
    (ha : ∀ j, ‖a j‖ < 1) (h : Tendsto (fun j => ‖pole (u j) (a j)‖) atTop (𝓝 0))
    (hR : 1 < R) :
    ∀ᶠ j in atTop, ∀ z, poissonP (a j) z ≤ R * poissonP (u j) z := by
  have ht := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))
  have hl := ht.div ((ht.sub h).pow 2) (by norm_num)
  rw [sub_zero, one_pow, div_one] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hR), h.eventually (gt_mem_nhds zero_lt_one)]
    with j hj hv z
  have hs := (kernel_upper hv (shift (hu j) z)).trans hj.le
  have hb := mul_le_mul_of_nonneg_left hs (K_pos (hu j) z).le
  rw [kernel_shift (hu j) (ha j), mul_comm] at hb
  rw [poissonP, poissonP, mul_left_comm R]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem pair_factor {r : ℕ → ℝ} {v : ℕ → Window m} {R : ℝ}
    (s : ∀ j, Selected ν (r j) c L (v j))
    (ha : Tendsto (fun j => ‖pole (-south (width (v j).x)) (v j).a‖) atTop (𝓝 0))
    (hb : Tendsto (fun j => ‖pole (south (width (v j).x)) (v j).b‖) atTop (𝓝 0))
    (hR : 1 < R) :
    ∀ᶠ j in atTop, dominatedPair (v j) R := by
  simp only [nominal_left] at ha
  have hu := fun j => poleAt_internal (s j).hx
  have hv : ∀ j, ‖-poleAt (v j).x‖ < 1 := by intro j; rw [norm_neg]; exact hu j
  exact (poisson_factor hu (fun j => (s j).ha) ha hR).and
    (poisson_factor hv (fun j => (s j).hb) hb hR)

end Thermal.Stability.Rate.Leading
