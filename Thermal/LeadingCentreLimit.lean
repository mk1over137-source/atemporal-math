/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCentreError

@[expose] public section

/-!
# Convergence of the two fitted displacements
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {c L g C : ℝ}
  {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem centres_converge (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hg' : g < 1) (hl : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (hJ : Tendsto (fun j => poolError ν m (width (w j).x) (w j).ρ) atTop (𝓝 0))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x) :
    Tendsto (fun j => ‖pole (-south (width (w j).x)) (w j).a‖) atTop (𝓝 0) ∧
    Tendsto (fun j => ‖pole (south (width (w j).x)) (w j).b‖) atTop (𝓝 0) := by
  have h₁ := (profile_decay (show 2 ≤ m + 1 by omega) hg hg' hl hx).const_mul C
  rw [mul_zero] at h₁
  have he : Tendsto (fun j => (w j).H + (w j).p) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j => add_nonneg (s j).hh (s j).hp) small h₁
  have hp := squeeze_zero (fun j => (s j).hp) (fun j => le_add_of_nonneg_left (s j).hh) he
  have hH := squeeze_zero (fun j => (s j).hh) (fun j => le_add_of_nonneg_right (s j).hp) he
  have ht := ((hp.const_mul (2 * (m + 1 : ℝ))).add hJ).add
    ((width_zero.comp hx).const_mul (4 * (m + 1 : ℝ)))
  constructor
  · apply squeeze_zero (fun _ => norm_nonneg _) (fun j => ((s j).centre_error hν hm).1)
    simpa only [Function.comp_apply, mul_zero, add_zero, sqrt_zero] using
      ht.add (hH.const_mul 4).sqrt
  apply squeeze_zero (fun _ => norm_nonneg _) (fun j => ((s j).centre_error hν hm).2)
  simpa only [Function.comp_apply, mul_zero, add_zero, sqrt_zero] using
    ht.add (hH.const_mul (4 * m : ℝ)).sqrt

end Thermal.Stability.Rate.Leading
