module

public import FccNonlinear
import FccWord
import FccGrid
import FccLifts

/-! P28. A bound for every velocity field on a short path, counting each edge once. -/

public section

open Finset
open scoped Classical

namespace Fcc

private theorem wordNorm {p : List Point} (hp : ∀ v ∈ p, v ∈ star lattice 0) :
    p.sum ∈ lattice ∧ ‖p.sum‖ ≤ p.length := by
  induction p with
  | nil => exact ⟨(centre_mem one_pos).1, by simp⟩
  | cons v p ih =>
    obtain ⟨hm, hn⟩ := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw))
    obtain ⟨hv, he⟩ := hp _ List.mem_cons_self
    rw [dist_zero_right] at he
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨add_mem_lattice hv hm, (norm_add_le _ _).trans (by linarith)⟩

private theorem wordEdges {p : List Point} (hp : ∀ v ∈ p, v ∈ star lattice 0) (w : Point → Point) :
    ∃ E : Finset Edge, E.card ≤ p.length ∧
      (∀ e ∈ E, unitBond e ∧ ∀ z ∈ e, ‖z‖ ≤ p.length) ∧
      dist (w p.sum) (w 0) ≤ ∑ e ∈ E, edgeLength w e ∧
      ∀ e ∈ E, ∀ z ∈ e, dist (w z) (w 0) ≤ ∑ e ∈ E, edgeLength w e := by
  induction p with
  | nil => exact ⟨∅, by simp⟩
  | cons v p ih =>
    have hp' : ∀ z ∈ p, z ∈ star lattice 0 := fun _ hz => hp _ (List.mem_cons_of_mem _ hz)
    obtain ⟨E, hn, he, hd, hm⟩ := ih hp'
    let x := (v :: p).sum
    let e := s(p.sum, x)
    have hl : (p.length : ℝ) ≤ (v :: p).length := by simp
    have h₁ : unitBond e := by
      refine ⟨_, (wordNorm hp').1, _, (wordNorm hp).1, ?_, rfl⟩
      simpa only [List.sum_cons, add_sub_cancel_right, dist_zero_right] using
        (hp v List.mem_cons_self).2
    have ht : (∑ a ∈ E, edgeLength w a) ≤ ∑ a ∈ insert e E, edgeLength w a :=
      sum_le_sum_of_subset_of_nonneg (subset_insert ..) (fun _ _ _ => Metric.diam_nonneg)
    have hx : dist (w x) (w 0) ≤ ∑ a ∈ insert e E, edgeLength w a := by
      by_cases hh : e ∈ E
      · exact (hm e hh x (by simp [e])).trans ht
      rw [sum_insert hh, pairLength]
      exact (dist_triangle _ (w p.sum) _).trans (add_le_add le_rfl hd)
    refine ⟨insert e E, (card_insert_le _ _).trans (Nat.add_le_add_right hn 1), ?_, hx, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · refine ⟨h₁, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (wordNorm hp').2.trans hl
        exact (wordNorm hp).2
      exact ⟨(he a ha).1, fun _ hz => ((he a ha).2 _ hz).trans hl⟩
    intro a ha z hz
    rcases mem_insert.mp ha with rfl | ha
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hd.trans ht
      exact hx
    exact (hm a ha z hz).trans ht

/-- A universal short-edge bound also controls the long displacement with linear loss. -/
theorem traceWord {v : Point} (hv : v ∈ lattice) (w : Point → Point) {D : ℝ}
    (h : ∀ E : Finset Edge, (∀ e ∈ E, unitBond e ∧ ∀ z ∈ e, ‖z‖ ≤ 5 / 2 * ‖v‖) →
      ∑ e ∈ E, edgeLength w e ^ 2 ≤ D) :
    dist (w v) (w 0) ^ 2 ≤ 5 / 2 * ‖v‖ * D := by
  obtain ⟨p, hp, he, hn⟩ := lattice_word hv
  obtain ⟨E, hc, hg, hd, -⟩ := wordEdges hp w
  rw [he] at hd
  have hk : (p.length : ℝ) ≤ 5 / 2 * ‖v‖ := hn.trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr (by norm_num)) (norm_nonneg _))
  have hm := h E fun a ha => ⟨(hg a ha).1, fun _ hz => ((hg a ha).2 _ hz).trans hk⟩
  have hs := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (edgeLength w)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  refine (pow_le_pow_left₀ dist_nonneg hd 2).trans (hs.trans ?_)
  exact mul_le_mul ((Nat.cast_le.mpr hc).trans hk) hm (by positivity) (by positivity)

end Fcc
