/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationEstimate
public import Thermal.RateOccupationScalar
public import Thermal.RateOccupationShift

@[expose] public section

/-!
# Cross interaction of two independent admissible blocks
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {k l : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {f : (Fin k → Circle) → ℝ} {g : (Fin l → Circle) → ℝ} {v w : Circle → ℝ}

/-- The product of the two probability measures, without assumptions inside the blocks. -/
def independentLaw (ν : Measure Circle) (f : (Fin k → Circle) → ℝ)
    (g : (Fin l → Circle) → ℝ) :=
  (law (configBase ν k) f).prod (law (configBase ν l) g)

theorem independent_mean (hk : 0 < k) (hl : 0 < l)
    (df : CircleData ν f v) (dg : CircleData ν g w) :
    Integrable rawCross (independentLaw ν f g) ∧
      (∫ z, rawCross z ∂independentLaw ν f g) = pairing ν v w := by
  let _ := (block_of_circle dg).prob
  obtain ⟨hi, he⟩ := unshifted_mean (profile_of_law hk df) (profile_of_law hl dg)
  have hf : totalCoords (law (configBase ν k) f) = law ν v := df.hm
  have hg : totalCoords (law (configBase ν l) g) = law ν w := dg.hm
  rw [← hf, ← hg] at hi he
  obtain ⟨hj, hj'⟩ := independent_cross hi
  exact ⟨hj, hj'.trans he⟩
end Thermal.Stability.Rate
