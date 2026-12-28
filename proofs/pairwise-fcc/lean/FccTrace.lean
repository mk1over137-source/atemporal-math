module

public import FccTraceEdge
import FccWord
import FccGrid
import FccLifts

/-! P28. Disjoint test balls, then Cauchy–Schwarz on a short lattice path. -/

public section

open Finset MeasureTheory Metric
open scoped Classical

namespace Fcc

/-- Control the energy on any finite collection of unit bonds by the volume energy. -/
theorem traceShort :
    ∃ K : ℝ, 0 < K ∧ ∀ {α T C r : ℝ} {X : Finset Point} {u : Point → Point},
      1 < r → 40 * r ≤ T → construction α T C X u →
      ∀ R : OrthogonalMap, IntegrableOn (gradCost R u) (ball 0 (4 * r)) →
      ∀ E : Finset Edge, (∀ e ∈ E, unitBond e ∧ ∀ w ∈ e, ‖w‖ ≤ 5 / 2 * r) →
        ∑ e ∈ E, edgeLength (residual R u) e ^ 2 ≤
          K * ∫ q in ball 0 (4 * r), gradCost R u q := by
  obtain ⟨t, ht, hball⟩ := traceBalls
  have hp : 0 < volume.real (ball (0 : Point) t) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ ht).ne' measure_ball_lt_top.ne
  refine ⟨_, inv_pos.mpr hp, ?_⟩
  intro α T C r X u hr hT hu R hi E he
  obtain ⟨z, hs, hd, h⟩ := hball hr hT hu R E he
  have hm : (⋃ e ∈ E, ball (z e) t) ⊆ ball (0 : Point) (4 * r) :=
    Set.iUnion₂_subset hs
  have hh := setIntegral_mono_set hi (Filter.Eventually.of_forall fun q => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hy => hm hy)
  rw [integral_biUnion_finset E (fun _ _ => measurableSet_ball) hd
    (fun e he => hi.mono_set (hs e he))] at hh
  rw [le_inv_mul_iff₀ hp, Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) hh
  intro e he
  have hc := setIntegral_mono_on
    (integrableOn_const (C := edgeLength (residual R u) e ^ 2) measure_ball_lt_top.ne)
    (hi.mono_set (hs e he)) measurableSet_ball (h e he)
  rwa [setIntegral_const, Measure.addHaar_real_ball_center volume (z e), smul_eq_mul] at hc

end Fcc
