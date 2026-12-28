module

public import FccTrace
public import FccTracePath
public import FccMultiplicity

/-! P27–P29. The sole estimate on the deformed lattice needed here is
an integral bound for the gradient relative to one rotation. -/

public section

open MeasureTheory Metric

namespace Fcc

private theorem traceRadius {v : Point} (hr : 1 < ‖v‖) {e : Edge} (h : nearSegment v e)
    (x : Point) (hx : x ∈ e) : ‖x‖ ≤ 5 / 2 * ‖v‖ := by
  obtain ⟨t, ht, he⟩ := h x hx
  have hm : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hn := dist_triangle x (t • v) 0
  rw [dist_zero_right, dist_zero_right] at hn
  linarith [(Real.sqrt_le_iff).mpr (by norm_num : 0 ≤ (3 : ℝ) / 2 ∧ 2 ≤ (3 / 2 : ℝ) ^ 2)]

/-- A single rotation controlling the volume integral suffices for every support,
including supports containing edges with zero coefficient. -/
theorem bondStrainOfGradient
    (hg : ∀ B : ℝ, 0 < B → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (α T : ℝ), 0 < α → α < a → ∀ (X : Finset Point) (x : Point) (u : Point → Point),
      separated α X → chart α T B X x u → ∀ r : ℝ, 1 < r → 40 * r ≤ T →
      ∃ R : OrthogonalMap, isRotation R ∧ IntegrableOn (gradCost R u) (ball 0 (4 * r)) ∧
        (∫ z in ball 0 (4 * r), gradCost R u z) ≤ C * localStrain α r X x) :
    bondStrainClaim := by
  obtain ⟨K, hK, ht⟩ := traceShort
  apply bondStrainOfAlignment
  intro B hB
  obtain ⟨a, C, ha, hC, hs⟩ := hg B hB
  refine ⟨a, C + 5 / 2 * K * C, ha, by positivity, ?_⟩
  intro α T hα hsmall X x u hx hc v hv hr hT E c _ he
  obtain ⟨R, hR, hi, hm⟩ := hs α T hα hsmall X x u hx hc ‖v‖ hr hT
  let Q := localStrain α ‖v‖ X x
  have hq : 0 ≤ Q := strain_nonneg _ _
  have hb (S : Finset Edge) (h : ∀ e ∈ S, unitBond e ∧ ∀ y ∈ e, ‖y‖ ≤ 5 / 2 * ‖v‖) :=
    (ht hr hT hc.2.1 R hi S h).trans (mul_le_mul_of_nonneg_left hm hK.le)
  refine ⟨R, hR, hi, hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by positivity)) hq), ?_, ?_⟩
  · refine (traceWord hv _ hb).trans ?_
    change 5 / 2 * ‖v‖ * (K * (C * Q)) ≤ (C + 5 / 2 * K * C) * ‖v‖ * Q
    linarith only [show 0 ≤ C * ‖v‖ * Q by positivity]
  refine (hb E (fun e h => ⟨(he e h).1, traceRadius hr (he e h).2.1⟩)).trans ?_
  change K * (C * Q) ≤ (C + 5 / 2 * K * C) * Q
  linarith only [show 0 ≤ C * Q by positivity, show 0 ≤ K * C * Q by positivity]

end Fcc
