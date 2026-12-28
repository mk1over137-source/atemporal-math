module

public import FccRingDefs

/-! Choosing three contacts besides a specified one and ordering their arguments. -/

@[expose] public section

noncomputable section
open Real
namespace Fcc.Goel.Ring

variable {S : Set E3} {v u n : E3}

theorem Shell.self (h : Shell S) {p : E3} (hp : p ∈ S) : inner ℝ p p = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit p hp, one_pow]

theorem Shell.finite (h : Shell S) : S.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.card]; decide)

theorem reverseLink (hv : v ∈ S) (hu : u ∈ link S v) : v ∈ link S u :=
  ⟨hv, (real_inner_comm _ _).trans hu.2⟩

theorem Axes.swap (f : Axes v u n) : Axes u v n :=
  ⟨f.uu, f.vv, (real_inner_comm _ _).trans f.vu, f.un, f.vn, f.nn⟩

theorem Axes.rev (f : Axes v u n) : Axes v u (-n) := by
  exact ⟨f.vv, f.uu, f.vu, by rw [inner_neg_right, f.vn, neg_zero],
    by rw [inner_neg_right, f.un, neg_zero], by rw [inner_neg_left, inner_neg_right,
      neg_neg, f.nn]⟩

theorem threeMore (h : Shell S) (hv : v ∈ S) (hu : u ∈ link S v) :
    ∃ p q r, p ∈ link S v \ {u} ∧ q ∈ link S v \ {u} ∧ r ∈ link S v \ {u} ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have ht : 2 < (link S v \ {u}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hu]
    have := h.many v hv
    omega
  exact (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp ht

theorem chooseOrder {P : ℝ → Prop} {x y z : ℝ} (hx : P x) (hy : P y) (hz : P z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ i j k, P i ∧ P j ∧ P k ∧ i < j ∧ j < k := by
  rcases lt_or_gt_of_ne xy with a | a
  · rcases lt_or_gt_of_ne yz with b | b
    · exact ⟨x, y, z, hx, hy, hz, a, b⟩
    rcases lt_or_gt_of_ne xz with c | c
    · exact ⟨x, z, y, hx, hz, hy, c, b⟩
    exact ⟨z, x, y, hz, hx, hy, c, a⟩
  rcases lt_or_gt_of_ne xz with b | b
  · exact ⟨y, x, z, hy, hx, hz, a, b⟩
  rcases lt_or_gt_of_ne yz with c | c
  · exact ⟨y, z, x, hy, hz, hx, c, b⟩
  exact ⟨z, y, x, hz, hy, hx, c, a⟩

theorem turnPeriod (v u n : E3) : turn v u n (2 * π) = u := by
  simp [turn, cos_two_pi, sin_two_pi]

theorem turnSub (v u n : E3) (x : ℝ) : turn v u (-n) x = turn v u n (-x) := by
  simp [turn, cos_neg, sin_neg]

end Fcc.Goel.Ring

