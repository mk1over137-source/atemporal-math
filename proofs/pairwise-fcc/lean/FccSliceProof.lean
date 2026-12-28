module

public import FccBond

/-! P26. Dilation and integration of the coefficients on a finite segment partition. -/

public section

open Finset
open scoped Classical

namespace Fcc

/-- Dilation forces the total signed coefficient to be the length being represented. -/
theorem dilation : dilationClaim := by
  intro v E c hE hrep
  have hsum : (∑ e ∈ E, c e) = ‖v‖ := by
    calc
      _ = ∑ e ∈ E, c e * edgeForm id e := by
        refine sum_congr rfl ?_
        intro e he
        obtain ⟨i, _, j, _, h, rfl⟩ := hE e he
        simp [edgeForm, h]
      _ = longForm v id := (hrep id).symm
      _ = ‖v‖ := by
        simp only [longForm, id_eq, sub_zero, real_inner_self_eq_norm_sq, sq]
        by_cases h : ‖v‖ = 0
        · simp [h]
        exact mul_div_cancel_right₀ _ h
  exact ⟨hsum, by simpa only [hsum, abs_norm] using abs_sum_le_sum_abs c E⟩

/-- The global coefficient mass is controlled by the sum of the local masses times length. -/
private theorem massFromSlices (n : ℕ) (E : Finset Edge) (l : ℕ → ℝ) (b : ℕ → Edge → ℝ)
    (C : ℝ) (hl : ∀ i < n, 0 ≤ l i) (hb : ∀ i < n, (∑ e ∈ E, |b i e|) ≤ C) :
    (∑ e ∈ E, |combined n l b e|) ≤ C * ∑ i ∈ range n, l i := by
  calc
    _ ≤ ∑ e ∈ E, ∑ i ∈ range n, |l i * b i e| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range n, ∑ e ∈ E, |l i * b i e| := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h := hl i (mem_range.mp hi)
      simp only [abs_mul, abs_of_nonneg h, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hb i (mem_range.mp hi)) h).trans_eq (mul_comm _ _)

/-- An edge can accumulate coefficients only on intervals where it is active. -/
private theorem edgeFromSlices (n : ℕ) (E : Finset Edge) (l : ℕ → ℝ) (b : ℕ → Edge → ℝ)
    (C : ℝ) (hl : ∀ i < n, 0 ≤ l i) (hb : ∀ i < n, (∑ e ∈ E, |b i e|) ≤ C)
    (e : Edge) (he : e ∈ E) :
    |combined n l b e| ≤ C * ∑ i ∈ range n, if b i e = 0 then 0 else l i := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have h := hl i (mem_range.mp hi)
  have hC : |b i e| ≤ C :=
    (single_le_sum (f := fun a => |b i a|) (fun _ _ => abs_nonneg _) he).trans
      (hb i (mem_range.mp hi))
  by_cases hz : b i e = 0
  · simp [hz]
  rw [ite_eq_right hz, abs_mul, abs_of_nonneg h, mul_comm]
  exact mul_le_mul_of_nonneg_right hC h

/-- Integrating the projected increments gives a single representation for every field. -/
theorem integrateSlices : sliceClaim := by
  intro v E n l b u C D hl hlen hb hC hD hend hstep
  refine ⟨?_, ?_, fun e he => (edgeFromSlices n E l b C hl hb e he).trans
    (mul_le_mul_of_nonneg_left (hD e he) hC)⟩
  · intro w
    rw [← hend w, ← sum_range_sub (fun i => u i w) n]
    simp only [combined, sum_mul]
    rw [sum_comm (s := E)]
    refine sum_congr rfl fun i hi => ?_
    rw [hstep i (mem_range.mp hi) w, mul_sum]
    simp only [mul_assoc]
  · exact (massFromSlices n E l b C hl hb).trans_eq (congrArg (C * ·) hlen)

end Fcc
