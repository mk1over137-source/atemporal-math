module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Basic

/-! P24. Partition a segment using closed intervals, allowing degeneracies and overlaps. -/

public section

namespace Fcc

private theorem next_interval {ι : Type*} (I : Finset ι) (a b : ι → ℝ) {x r : ℝ}
    (hx : x < r) (cover : ∀ y ∈ Set.Ioc x r, ∃ j ∈ I, y ∈ Set.Icc (a j) (b j)) :
    ∃ j ∈ I, a j ≤ x ∧ x < b j := by
  have h : ∃ y ∈ insert r (I.image a), x < y :=
    ⟨r, Finset.mem_insert_self _ _, hx⟩
  obtain ⟨z, _, hz, hmin⟩ := Finset.exists_next_right h
  obtain ⟨y, hxy, hyz⟩ := exists_between hz
  obtain ⟨j, hj, hjy, hyj⟩ :=
    cover y ⟨hxy, hyz.le.trans (hmin r (Finset.mem_insert_self _ _) hx)⟩
  refine ⟨j, hj, le_of_not_gt fun hgt => ?_, hxy.trans_le hyj⟩
  have hj' : a j ∈ insert r (I.image a) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hj)
  exact hyz.not_ge ((hmin (a j) hj' hgt).trans hjy)

/-- A finite closed interval cover gives strictly increasing cuts. Each closed piece belongs to
one selected interval, including both endpoints. A zero-length segment needs no pieces. -/
theorem partitionClosedIntervals {ι : Type*} (I : Finset ι) (a b : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (cover : ∀ y ∈ Set.Icc 0 r, ∃ j ∈ I, y ∈ Set.Icc (a j) (b j)) :
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = r ∧
      ∀ i < n, t i < t (i + 1) ∧ ∃ j ∈ I, Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc (a j) (b j) := by
  classical
  suffices sweep : ∀ (J : Finset ι) (x : ℝ), x ≤ r →
      (∀ y ∈ Set.Ioc x r, ∃ j ∈ J, y ∈ Set.Icc (a j) (b j)) →
      ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = x ∧ t n = r ∧
        ∀ i < n, t i < t (i + 1) ∧ ∃ j ∈ J, Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc (a j) (b j) from
    sweep I 0 hr fun y hy => cover y (Set.Ioc_subset_Icc_self hy)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro x hx hc
    rcases hx.eq_or_lt with he | hlt
    · exact ⟨0, fun _ => x, rfl, he, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    obtain ⟨j, hj, haj, hbj⟩ := next_interval J a b hlt hc
    have hstep := lt_min hbj hlt
    have hrest : ∀ y ∈ Set.Ioc (min (b j) r) r, ∃ k ∈ J.erase j, y ∈ Set.Icc (a k) (b k) := by
      intro y hy
      obtain ⟨k, hk, hky⟩ := hc y ⟨hstep.trans hy.1, hy.2⟩
      refine ⟨k, Finset.mem_erase.mpr ⟨?_, hk⟩, hky⟩
      rintro rfl
      exact hy.1.not_ge (le_min hky.2 hy.2)
    obtain ⟨n, t, h0, hn, ht⟩ :=
      ih _ (Finset.erase_ssubset hj) _ (min_le_right _ _) hrest
    refine ⟨n + 1, (fun | 0 => x | i + 1 => t i), rfl, hn, ?_⟩
    rintro (_ | i) hi
    · change x < t 0 ∧ ∃ k ∈ J, Set.Icc x (t 0) ⊆ Set.Icc (a k) (b k)
      rw [h0]
      exact ⟨hstep, j, hj, Set.Icc_subset_Icc haj (min_le_left _ _)⟩
    · obtain ⟨hinc, k, hk, hsub⟩ := ht i (Nat.succ_lt_succ_iff.mp hi)
      exact ⟨hinc, k, Finset.mem_of_mem_erase hk, hsub⟩

end Fcc
