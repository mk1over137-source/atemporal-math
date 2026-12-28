module

public import FccSliceProof
public import FccInterfaces

/-! P24–P26. Quantitative integration on a partition subordinate to the segment tube. -/

public section

open Finset
open scoped Classical

namespace Fcc

private theorem along_norm {v : Point} (hv : 0 < ‖v‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖along v s‖ = s := by
  rw [along, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs hv.le),
    div_mul_cancel₀ _ hv.ne']

/-- Clip arclength to the window. Its increments telescope even for disconnected active sets. -/
private theorem windowLength {n : ℕ} {t : ℕ → ℝ} {f : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ht : ∀ i < n, t i ≤ t (i + 1))
    (h : ∀ i < n, f i ≠ 0 → a ≤ t i ∧ t (i + 1) ≤ b) :
    (∑ i ∈ range n, if f i = 0 then 0 else t (i + 1) - t i) ≤ b - a := by
  let g (i : ℕ) := max a (min b (t i))
  calc
    _ ≤ ∑ i ∈ range n, (g (i + 1) - g i) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hle := ht i hi'
      split
      · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl hle))
      · rename_i hf
        obtain ⟨hl, hu⟩ := h i hi' hf
        simp only [g, min_eq_right hu, min_eq_right (hle.trans hu), max_eq_right hl,
          max_eq_right (hl.trans hle), le_refl]
    _ = g n - g 0 := sum_range_sub g n
    _ ≤ _ := sub_le_sub (max_le hab (min_le_left _ _)) (le_max_left _ _)

/-- Active intervals are contained in the radial window of one fixed endpoint. -/
private theorem tubeLength {K : ℝ} {v : Point} {n : ℕ} {t : ℕ → ℝ} {E : Finset Edge}
    {b : ℕ → Edge → ℝ} {u : (Point → Point) → Point → Point}
    (hv : 0 < ‖v‖) (seg : segmented K v n t E b u) (e : Edge) (he : e ∈ E) :
    (∑ i ∈ range n, if b i e = 0 then 0 else t (i + 1) - t i) ≤ 2 * Real.sqrt 2 := by
  obtain ⟨h0, _, hE, _, hs⟩ := seg
  obtain ⟨x, _, y, _, _, heq⟩ := (hE e he).1
  have hx : x ∈ e := heq.symm ▸ Sym2.mem_mk_left x y
  have ht : ∀ j ≤ n, 0 ≤ t j := by
    intro j hj
    induction j with
    | zero => exact h0.ge
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hs j hj).1.le
  have hr := Real.sqrt_nonneg 2
  rw [show 2 * Real.sqrt 2 = (‖x‖ + Real.sqrt 2) - (‖x‖ - Real.sqrt 2) by ring]
  apply windowLength (f := fun i => b i e) (t := t) (by linarith)
    (fun i hi => (hs i hi).1.le)
  intro i hi hne
  obtain ⟨hle, _, _, hclose⟩ := hs i hi
  have bounds (s : ℝ) (hs' : s ∈ Set.Icc (t i) (t (i + 1))) :
      |‖x‖ - s| ≤ Real.sqrt 2 := by
    have h := hclose e he hne x hx s hs'
    rw [dist_eq_norm] at h
    have h' := (abs_norm_sub_norm_le _ _).trans h
    rwa [along_norm hv ((ht i hi.le).trans hs'.1)] at h'
  have left := (abs_le.mp (bounds (t i) ⟨le_rfl, hle.le⟩)).2
  have right := (abs_le.mp (bounds (t (i + 1)) ⟨hle.le, le_rfl⟩)).1
  constructor <;> linarith

/-- P26 before symmetrizing. The constant comes from one window of width twice the
cell diameter per edge. No bound on the number of intervals is used. -/
theorem integrateSegment {K : ℝ} {v : Point} {n : ℕ} {t : ℕ → ℝ} {E : Finset Edge}
    {b : ℕ → Edge → ℝ} {u : (Point → Point) → Point → Point}
    (hK : 0 ≤ K) (hv : 0 < ‖v‖) (hvL : v ∈ lattice) (seg : segmented K v n t E b u) :
    let c := combined n (fun i => t (i + 1) - t i) b
    represents v E c ∧ (∑ e ∈ E, |c e|) ≤ K * ‖v‖ ∧
      ∀ e ∈ E, |c e| ≤ K * (2 * Real.sqrt 2) := by
  have hD := tubeLength hv seg
  obtain ⟨h0, hn, _, hu, hs⟩ := seg
  have hz : (0 : Point) ∈ lattice := by
    refine ⟨0, by simp, ?_⟩
    have hg : grid 0 = 0 := by ext; simp [grid]
    rw [hg, smul_zero]
  let P (i : ℕ) (w : Point → Point) := inner ℝ v (u w (along v (t i))) / ‖v‖
  refine integrateSlices v E n (fun i => t (i + 1) - t i) b P K (2 * Real.sqrt 2)
    (fun i hi => sub_nonneg.mpr (hs i hi).1.le) ?_ (fun i hi => (hs i hi).2.1) hK hD ?_ ?_
  · rw [sum_range_sub t, hn, h0, sub_zero]
  · intro w
    simp only [P, hn, h0, along, div_self hv.ne', one_smul, zero_div, zero_smul,
      (hu w).1 hvL, (hu w).1 hz, longForm, inner_sub_right, sub_div]
  · intro i hi w
    unfold P
    rw [← sub_div, ← inner_sub_right]
    exact (hs i hi).2.2.1 w _ ⟨(hs i hi).1.le, le_rfl⟩

end Fcc
