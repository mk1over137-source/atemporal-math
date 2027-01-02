/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorIntegral

@[expose] public section

/-!
# The density sum before the second cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem combine_error {ν : Measure Circle} {f g ρ u : Circle → ℝ} {S : Set Circle}
    (hS : MeasurableSet S) (hu : Integrable u ν) (hr : Integrable ρ ν)
    (df : Integrable f ν) (dg : Integrable g ν) :
    (∫ z, |ρ z - (f z + g z)| ∂ν) ≤
      (∫ z, |u z - ρ z| ∂ν) +
        ((∫ z, |S.indicator u z - f z| ∂ν) + ∫ z, |Sᶜ.indicator u z - g z| ∂ν) := by
  have hi := (hu.sub hr).abs
  have hl := ((hu.indicator hS).sub df).abs
  have hs := ((hu.indicator hS.compl).sub dg).abs
  have he := integral_mono (hr.sub (df.add dg)).abs (hi.add (hl.add hs))
  have hw := integral_add' hi (hl.add hs)
  rw [integral_add' hl hs] at hw
  refine le_trans (he ?_) hw.le
  intro z
  change |ρ z - (f z + g z)| ≤ |u z - ρ z| +
    (|S.indicator u z - f z| + |Sᶜ.indicator u z - g z|)
  rw [abs_sub_comm (u z) (ρ z)]
  refine (abs_sub_le _ (u z) _).trans (add_le_add le_rfl ?_)
  have hd : u z - (f z + g z) = S.indicator u z - f z + (Sᶜ.indicator u z - g z) := by
    by_cases h : z ∈ S <;> simp [h] <;> ring
  rw [hd]
  exact abs_add_le _ _
end Thermal.Stability.Rate
