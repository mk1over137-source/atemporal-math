module

public import FccUpper
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
P40. An inscribed basis box gives a cubic lower bound. Disjoint closed balls about
the roots that lose a fixed partner fit into a bounded-width annulus. The relative
loss tends to zero. Apply Tannery's theorem to the signed missing weights.
-/

public section

open MeasureTheory Metric Filter
open scoped Topology

namespace Fcc

/-- Only finitely many FCC sites occur at any given cutoff. -/
theorem ballCut_finite (R : ℝ) :
    (lattice ∩ closedBall (0 : Point) R).Finite := by
  rcases lt_or_ge R 0 with h | h
  · simp [closedBall_eq_empty.mpr h]
  obtain ⟨_, _, hpack⟩ := packingProof.1
  exact (hpack lattice latticeSpaced 0 R h).1

/-- Closed cuts, with the empty set at negative radii. -/
private noncomputable def ballCut (R : ℝ) : Finset Point :=
  (ballCut_finite R).toFinset

private theorem mem_ballCut {R : ℝ} {x : Point} :
    x ∈ ballCut R ↔ x ∈ lattice ∧ ‖x‖ ≤ R := by
  simp [ballCut, mem_closedBall]

/-- The nonnegative basis octant up to strict coordinate bound R/3 fits inside radius R. -/
private theorem inscribed_box (R : ℝ) :
    basisBox ⌈R / 3⌉₊ ⊆ ballCut R := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  have hn := (a 0).pos
  have hR : 0 < R := by linarith [Nat.ceil_pos.mp hn]
  refine mem_ballCut.mpr ⟨(boxLossProof _ hn).2.1 hx, ?_⟩
  have ha (i : Fin 3) := Nat.lt_ceil.mp (a i).isLt
  have hp (i j : Fin 3) :
      (((a i).val : ℝ) + (a j).val) ^ 2 ≤ (2 * R / 3) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith [ha i, ha j]) 2
  have h := twice_norm_sq_grid ![(a 0).val + ((a 1).val : ℤ),
    (a 0).val + ((a 2).val : ℤ), (a 1).val + ((a 2).val : ℤ)]
  simp at h
  rw [← sq_le_sq₀ (norm_nonneg _) hR.le]
  nlinarith [hp 0 1, hp 0 2, hp 1 2]

private theorem ballCut_lower (R : ℝ) :
    (R / 3) ^ 3 ≤ ((ballCut R).card : ℝ) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ((show Odd 3 by decide).pow_nonpos
      (div_nonpos_of_nonpos_of_nonneg hR (by norm_num))).trans (by positivity)
  have hn : 1 ≤ ⌈R / 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h := Finset.card_le_card (inscribed_box R)
  rw [(boxLossProof _ hn).1] at h
  refine le_trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil (R / 3)) 3) ?_
  exact_mod_cast h

/-- Disjoint closed 1/3-balls around lost roots lie in a thickened annulus. -/
private theorem ball_lost_count {v : Point} (hv : v ∈ lattice) (R : ℝ) :
    (((ballCut R).filter fun x => x + v ∉ ballCut R).card : ℝ) ≤
      27 * ((max 0 (R + 1)) ^ 3 - (max 0 (R - (‖v‖ + 1))) ^ 3) := by
  let S := (ballCut R).filter fun x => x + v ∉ ballCut R
  have hx {x} (h : x ∈ S) := mem_ballCut.mp (Finset.mem_filter.mp h).1
  have hd : (↑S : Set Point).PairwiseDisjoint (fun x => closedBall x (1 / 3)) := by
    intro x h y h' hxy
    exact closedBall_disjoint_closedBall (by
      linarith [latticeSpaced x (hx h).1 y (hx h').1 hxy])
  have hu : (⋃ x ∈ S, closedBall x (1 / 3)) ⊆
      closedBall (0 : Point) (max 0 (R + 1)) \ ball 0 (max 0 (R - (‖v‖ + 1))) := by
    intro y hy
    obtain ⟨x, h, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hfar : R < ‖x + v‖ := lt_of_not_ge fun he =>
      (Finset.mem_filter.mp h).2 (mem_ballCut.mpr ⟨add_mem_lattice (hx h).1 hv, he⟩)
    have hy' := mem_closedBall.mp hyx
    have ha := dist_triangle y x 0
    have hb := dist_triangle x y 0
    rw [dist_comm x y] at hb
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at ha hb ⊢
    exact ⟨le_max_of_le_right (by linarith [(hx h).2]),
      max_le (norm_nonneg _) (by linarith [norm_add_le x v])⟩
  have hi := le_max_left (0 : ℝ) (R - (‖v‖ + 1))
  have ho := le_max_left (0 : ℝ) (R + 1)
  have hs := max_le_max_left (0 : ℝ)
    (show R - (‖v‖ + 1) ≤ R + 1 by linarith [norm_nonneg v])
  have hf := (isCompact_closedBall (0 : Point) (max 0 (R + 1))).measure_lt_top (μ := volume)
  have h := measureReal_mono (μ := volume) hu (measure_lt_top_mono Set.sdiff_subset hf).ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
      (fun x _ => (isCompact_closedBall x _).measure_lt_top.ne),
    measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hs))
      measurableSet_ball hf.ne, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume _ ho, Measure.addHaar_real_closedBall volume _ hi,
    ← sub_mul] at h
  simp_rw [Measure.addHaar_real_closedBall volume _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hvol : 0 < volume.real (ball (0 : Point) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  change (S.card : ℝ) ≤ _
  linarith [(mul_le_mul_iff_left₀ hvol).mp h]

/-- Fraction of roots in the closed cut that lose the prescribed outgoing displacement. -/
private noncomputable def ballLoss (R : ℝ) (v : Vec) : ℝ :=
  (((ballCut R).filter fun x => x + v.val ∉ ballCut R).card : ℝ) / (ballCut R).card

private theorem ballLoss_tendsto (v : Vec) :
    Tendsto (fun R => ballLoss R v) atTop (𝓝 0) := by
  let P := fun t : ℝ => 729 * ((1 + t) ^ 3 - (1 - (‖v.val‖ + 1) * t) ^ 3)
  have hc : ContinuousAt P 0 := by unfold P; fun_prop
  have hp : Tendsto (fun R : ℝ => P R⁻¹) atTop (𝓝 0) := by
    have h : P 0 = 0 := by simp [P]
    exact h ▸ hc.tendsto.comp tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun R => by unfold ballLoss; positivity) ?_
  filter_upwards [eventually_ge_atTop (‖v.val‖ + 1)] with R hR
  have h₀ : 0 < R := by linarith [norm_nonneg v.val]
  have hu := ball_lost_count v.property.1 R
  rw [max_eq_right (by positivity : 0 ≤ R + 1), max_eq_right (sub_nonneg.mpr hR)] at hu
  refine le_trans (div_le_div₀ (le_trans (by positivity) hu) hu
    (by positivity) (ballCut_lower R)) (le_of_eq ?_)
  unfold P
  field_simp
  ring

/-- P40. Summability suffices for all real radii above a threshold, including closed cuts. -/
theorem ballOfSummable {V : ℝ → ℝ} (hs : Summable (fun v : Vec => V ‖v.val‖)) :
    ballClaim V := by
  have ht₀ : Tendsto (fun R => ∑' v : Vec, ballLoss R v * V ‖v.val‖) atTop (𝓝 0) := by
    rw [← tsum_zero (β := Vec) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence hs.abs ?_ (Eventually.of_forall ?_)
    · intro v
      simpa only [zero_mul] using (ballLoss_tendsto v).mul_const (V ‖v.val‖)
    · intro R v
      have hl : ballLoss R v ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold ballLoss; positivity :
        0 ≤ ballLoss R v)]
      exact mul_le_of_le_one_left (abs_nonneg _) hl
  intro ε hε
  have ht := tendsto_nhds.mp ht₀ (2 * ε) (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.and (eventually_gt_atTop 0))
  refine ⟨R₀, ?_⟩
  intro R hR
  obtain ⟨h, hpos⟩ := hR₀ R hR.le
  have hc : (0 : ℝ) < (ballCut R).card := lt_of_lt_of_le (by positivity) (ballCut_lower R)
  have hx : (↑(ballCut R) : Set Point) ⊆ lattice := fun _ hx => (mem_ballCut.mp hx).1
  refine ⟨ballCut R, (ballCut_finite R).coe_toFinset,
    Finset.card_pos.mp (by exact_mod_cast hc), ?_⟩
  have he : (∑' v : Vec, ballLoss R v * V ‖v.val‖) =
      2 * (bulk V - energy V (ballCut R) / (ballCut R).card) := by
    simp_rw [ballLoss, div_mul_eq_mul_div]
    rw [((hasSum_missingOutgoing hx hs).div_const ((ballCut R).card : ℝ)).tsum_eq]
    field_simp
  rw [he, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm] at h
  linarith

end Fcc
