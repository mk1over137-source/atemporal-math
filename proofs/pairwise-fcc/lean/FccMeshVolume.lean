module

public import FccMesh
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Occupied cells cover a disjoint union of open balls. The cells may overlap on their
faces, since only an upper bound on the volume of their union is needed. -/

public section

namespace Fcc
open MeasureTheory Metric
open scoped Classical

/-- Bounded triples have only finitely many possible vectors of floors. -/
private theorem finite_gridImage {U : Set Point} (hU : Bornology.IsBounded U) :
    (gridIndex '' U).Finite := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc ⌊100 * -R⌋ ⌊100 * R⌋)).subset ?_
  rintro _ ⟨p, hp, rfl⟩ i
  have hn := mem_closedBall.mp (hR hp)
  rw [dist_zero_right] at hn
  have hi := (PiLp.norm_apply_le p i).trans hn
  rw [Real.norm_eq_abs, abs_le] at hi
  unfold gridIndex
  exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩

/-- Include both faces in every coordinate to use the closed box formula. -/
private noncomputable def gridCell (c : Fin 3 → ℤ) : Set Point :=
  WithLp.ofLp ⁻¹' Set.Icc (fun i => (c i : ℝ) / 100) (fun i => (c i : ℝ) / 100 + 1 / 100)

private theorem gridCell_volume (c : Fin 3 → ℤ) :
    volume (gridCell c) = ENNReal.ofReal (1 / 100) ^ 3 := by
  rw [gridCell, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- Cover a set by one cell per distinct index and apply finite subadditivity. -/
private theorem gridImage_volume {U : Set Point} (hf : (gridIndex '' U).Finite) :
    volume U ≤ (gridIndex '' U).ncard * ENNReal.ofReal (1 / 100) ^ 3 := by
  have hsub : U ⊆ ⋃ c ∈ hf.toFinset, gridCell c := by
    intro p hp
    refine Set.mem_iUnion₂.mpr ⟨gridIndex p, hf.mem_toFinset.mpr ⟨p, hp, rfl⟩, ?_⟩
    change (∀ i, (⌊100 * p i⌋ : ℝ) / 100 ≤ p i) ∧
      (∀ i, p i ≤ (⌊100 * p i⌋ : ℝ) / 100 + 1 / 100)
    constructor
    · intro i
      linarith [Int.floor_le (100 * p i)]
    · intro i
      linarith [Int.lt_floor_add_one (100 * p i)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp only [gridCell_volume, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hf]

/-- The occupied triples count at least the total ball volume in units of a mesh cell. -/
theorem cloudSize {α : ℝ} (ha : 0 < α) (hb : α < 1/10)
    {X : Finset Point} (hs : separated α X) :
    (gridCloud α X).Finite ∧
    (100 : ℝ)^3 * ((X \ deficient α X).card : ℝ) * Real.pi * (1-α)^3 / 6 ≤
      ((gridCloud α X).ncard : ℝ) := by
  let F := X \ deficient α X
  let U := ⋃ x ∈ F, ball x ((1 - α) / 2)
  have hU : Bornology.IsBounded U :=
    (Bornology.isBounded_biUnion_finset F).mpr fun _ _ => isBounded_ball
  have hf := finite_gridImage hU
  refine ⟨hf, ?_⟩
  have hd : (↑F : Set Point).PairwiseDisjoint (fun x => ball x ((1 - α) / 2)) := by
    intro x hx y hy hxy
    have hxy' := hs x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy
    exact ball_disjoint_ball (by linarith)
  have h := gridImage_volume hf
  unfold U at h
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at h
  simp_rw [EuclideanSpace.volume_ball_fin_three, Finset.sum_const, nsmul_eq_mul] at h
  have hr : 0 ≤ (1 - α) / 2 := by linarith
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at h'
  change 100 ^ 3 * (F.card : ℝ) * Real.pi * (1 - α) ^ 3 / 6 ≤
    ((gridIndex '' U).ncard : ℝ)
  linarith only [h']

end Fcc
