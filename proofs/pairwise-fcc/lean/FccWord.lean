module

public import FccBox
public import FccCharts

/-! P18 and P32. Words in the unit star with a length budget. -/

public section

namespace Fcc

/-- Signed singleton coordinates give first-shell vectors in the primitive basis. -/
theorem unit_step (i : Fin 3) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    boxPoint (Pi.single i d) ∈ star lattice 0 := by
  refine ⟨boxPoint_mem _, ?_⟩
  rw [dist_zero_right]
  have h : ∀ a : Fin 3 → ℤ, 2 * ‖boxPoint a‖ ^ 2 =
      (((a 0 + a 1) ^ 2 + (a 0 + a 2) ^ 2 + (a 1 + a 2) ^ 2 : ℤ) : ℝ) :=
    fun a => twice_norm_sq_grid ![a 0 + a 1, a 0 + a 2, a 1 + a 2]
  have ht := h (Pi.single i d)
  have hs : 2 * ‖boxPoint (Pi.single i d)‖ ^ 2 = 2 := by
    rw [ht]
    rcases hd with rfl | rfl <;> fin_cases i <;> norm_num [Pi.single_apply]
  nlinarith [norm_nonneg (boxPoint (Pi.single i d))]

private theorem smaller_word (a : Fin 3 → ℤ) (h : a ≠ 0) :
    ∃ b : Fin 3 → ℤ, ∃ u ∈ star lattice 0, boxPoint a = u + boxPoint b ∧
      ∑ i, (a i).natAbs = (∑ i, (b i).natAbs) + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let d : ℤ := if 0 < a i then 1 else -1
  let b := a - Pi.single i d
  refine ⟨b, _, unit_step i (d := d) (by unfold d; split <;> simp), ?_, ?_⟩
  · rw [← boxPoint_add, show Pi.single i d + b = a from add_sub_cancel _ _]
  · simp only [Fin.sum_univ_three, b, Pi.sub_apply]
    fin_cases i <;> simp [d] at hi ⊢ <;> split <;> omega

private theorem box_word (a : Fin 3 → ℤ) :
    ∃ p : List Point, (∀ z ∈ p, z ∈ star lattice 0) ∧ p.sum = boxPoint a ∧
      p.length = ∑ i, (a i).natAbs := by
  by_cases h : a = 0
  · subst a
    have hz : boxPoint 0 = 0 := by
      have he := boxPoint_add 0 0
      simpa [eq_comm] using he
    exact ⟨[], by simp, by simp [hz], by simp⟩
  obtain ⟨b, u, hu, he, hn⟩ := smaller_word a h
  obtain ⟨p, hp, hs, hl⟩ := box_word b
  refine ⟨u :: p, ?_, by rw [List.sum_cons, hs, he], by rw [List.length_cons, hl, hn]⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hu
  exact hp _ hz
termination_by ∑ i, (a i).natAbs
decreasing_by rw [hn]; exact Nat.lt_succ_self _

/-- The word cost is bounded by √6 times the Euclidean displacement. -/
theorem lattice_word {v : Point} (hv : v ∈ lattice) :
    ∃ p : List Point, (∀ z ∈ p, z ∈ star lattice 0) ∧ p.sum = v ∧
      (p.length : ℝ) ≤ Real.sqrt 6 * ‖v‖ := by
  obtain ⟨a, rfl⟩ := exists_boxPoint hv
  obtain ⟨p, hp, hs, hl⟩ := box_word a
  exact ⟨p, hp, hs, hl.symm ▸ boxPoint_length a⟩

end Fcc
