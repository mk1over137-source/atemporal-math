module

public import FccRows
public import FccExhaust

/-! P36–P37. Cancel the signed contact term by a limit through whole shells. -/

public section

open Filter
open scoped Classical Topology

namespace Fcc

/-- The absolute remainder is paid before collecting terms in shell order. -/
private theorem reconstructed_lower (α L : ℝ) (X : Finset Point) (S : Finset Point)
    (E : Point → Finset Edge) (c : Point → Edge → ℝ) (u : Point → Point → Point)
    (V : ℝ → ℝ) :
    (∑ v ∈ S, slopeLoss V α L X E c u v) +
      (∑ v ∈ S, ‖v‖ * deriv V ‖v‖ / 6) * (∑ e ∈ actualEdges α X, contactChange e) -
      (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then |bondError V E c (u x) x v| else 0) ≤
      (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then
        V (dist (u x v) x) - V ‖v‖ else 0) := by
  simp only [slopeLoss]
  rw [Finset.sum_sub_distrib, Finset.sum_mul, sub_add_cancel]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h : retained α L X x v
  · simp only [h, linearTerm, ite_true]
    have ht := neg_le_abs (bondError V E c (u x) x v)
    unfold bondError at ht ⊢
    linarith only [ht]
  simp [linearTerm, h]

/-- An energy comparison containing a finite pressure sum holds eventually.
In the limit its coefficient vanishes identically by P01. -/
private theorem remove_pressure {V : ℝ → ℝ} {m e A : ℝ}
    (h : HasSum (fun v : Vec => if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      (-2 * deriv V 1))
    (ht : ∀ᶠ T in atTop, m + (2 * deriv V 1 +
      ∑ v ∈ shellsTo T, ‖v‖ * deriv V ‖v‖ / 6) * e ≤ A) : m ≤ A := by
  have hl := (((slope_limit h).const_add (2 * deriv V 1)).mul_const e).const_add m
  have he := le_of_tendsto hl ht
  simpa only [neg_mul, add_neg_cancel, zero_mul, add_zero] using he

/-- P37 before the collar gain. This step uses no unproved limits. -/
theorem energyOfStress (hd : degreeClaim) {B a L : ℝ} (hL : 16 < L) (hB : 0 < B)
    (ha : 0 < a) {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    (hf : family B E c) (hst : stressOn L B a E c)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ t D : ℝ, 0 < t ∧ 0 < D ∧ ∀ α : ℝ, 0 < α → α < min t (1 / 10) →
      ∀ V : ℝ → ℝ, admissible κ α V →
      ∀ X : Finset Point, X.Nonempty → separated α X →
      missing α X + 2 * κ * strain α X + (∑ x ∈ collar α L X, middleDifference V α X x) -
        B * α ^ ((1 : ℝ) / 4) * strain α X - D * α * (bad α L X).card ≤
          2 * (energy V X - X.card * bulk V) := by
  obtain ⟨b, C, hb, hC, hrows⟩ := energyRows hd B hB κ hκ
  obtain ⟨K, hK, hk⟩ := totalLoss B hB
  refine ⟨min a b, C + K, lt_min ha hb, by positivity, ?_⟩
  intro α hα hsmall V hV X hn hs
  obtain ⟨hab, ht⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp hab
  obtain ⟨u, hu, hbal, herr⟩ := hst α hα (lt_min ha' ht) X hn hs
  have hsl := (cancellation κ α hκ hα ht V hV).1
  refine remove_pressure (e := ∑ e ∈ actualEdges α X, contactChange e) hsl ?_
  filter_upwards [eventually_retained α L X] with T hT
  have hsub : (shellsTo T : Set Point) ⊆ lattice :=
    fun v hv => ((Set.ext_iff.mp (shellsTo_spec T) v).mp hv).1
  have hrow := hrows α L hα (lt_min hb' ht) hL V hV X hn hs u hu _ hsub hT
  rw [orderedChanges] at hrow
  have hcost := herr κ V hV _ hsub
  have hbnd := (abs_le.mp (hk α L κ V hα ht hV X hs E c u hf hu hbal T _ (shellsTo_spec T))).1
  have hrec := reconstructed_lower α L X (shellsTo T) E c u V
  linarith only [hrow, hcost, hbnd, hrec]

end Fcc
