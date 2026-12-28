module

public import FccExceptionalBounds
public import FccRingAxes
public import FccRingChoice
public import FccFourGaps

/-!
# Excluding the exceptional gap

Swapping the pole with the initial contact keeps the same normal. At the far
endpoint, first reverse the arc with the negative transported normal. These
two operations select the inward corners without a global orientation.
-/

@[expose] public section

open Real

namespace Fcc.Goel.Ring

/-- At the contact angle, the two starting vectors have equal coefficients. -/
private theorem swapAlpha (v u n : E3) : turn v u n alpha = turn u v n alpha := by
  unfold turn
  rw [cos_alpha, show (1 - 1 / 3 : ℝ) / 2 = 1 / 3 by norm_num, add_comm _ ((1 / 3 : ℝ) • v)]

/-- On swapping pole and base, an initial contact angle would put a point
strictly inside the original empty arc. -/
theorem oppositeArc {S : Set E3} {v u n : E3} {x y : ℝ} (g : Arc S v u n x)
    (hx : beta < x) (f : Arc S u v n y) : y ≠ alpha := by
  rintro rfl
  have ha : 0 < alpha := lt_trans (by positivity) pi_div_three_lt_alpha
  apply g.empty alpha ha ((alpha_lt_pi_div_two.trans pi_div_two_lt_beta).trans hx)
  refine ⟨?_, (real_inner_comm _ _).trans (turnAxes g.axes alpha).vu⟩
  rw [swapAlpha]
  exact f.last.1

/-- Negating the transported tangent changes addition of angles to subtraction. -/
private theorem reverseTurn (v u n : E3) (x t : ℝ) :
    turn v (turn v u n x) (-turnN v u n x) t = turn v u n (x - t) := by
  rw [turnSub, turnAdd, sub_eq_add_neg]

/-- Reading an empty arc from its far endpoint preserves its length and emptiness. -/
private theorem reverseArc {S : Set E3} {v u n : E3} {x : ℝ} (g : Arc S v u n x) :
    Arc S v (turn v u n x) (-turnN v u n x) x := by
  refine ⟨g.mem, g.last, (turnAxes g.axes x).rev, g.pos, g.small, ?_, ?_⟩
  · rw [reverseTurn, sub_self, turnZero]
    exact g.start
  · intro t ht hl
    rw [reverseTurn]
    exact g.empty _ (sub_pos.mpr hl) (sub_lt_self _ ht)

/-- The inward turns on the two swapped arcs realize the scalar corner product. -/
private theorem cornerInner {v u n : E3} (f : Axes v u n) (x y : ℝ) :
    inner ℝ (turn u v n x)
      (turn (turn v u n exceptional) v (-turnN v u n exceptional) y) = cornerDot x y := by
  simp only [turn, turnN, inner_add_left, inner_add_right, inner_neg_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v u, real_inner_comm v n,
    real_inner_comm u n, f.vv, f.vu, f.uu, f.vn, f.un, f.nn, cornerDot]
  ring

/-- A product strictly above the gap threshold and below one must be a contact. -/
private theorem cornerContact {S : Set E3} (h : Shell S) {p q : E3}
    (hp : p ∈ S) (hq : q ∈ S) (lo : 1 / 8 < inner ℝ p q) (hi : inner ℝ p q < 1) :
    inner ℝ p q = 1 / 2 := by
  have ne : p ≠ q := by
    rintro rfl
    exact hi.ne (h.self hp)
  exact (h.sep hp hq ne).resolve_right lo.not_gt

/-- With the based lists and gap classification, no arc can be exceptional. -/
theorem rejectExceptional {S : Set E3} (h : Shell S)
    (lists : ∀ {v u n : E3}, v ∈ S → u ∈ link S v → Axes v u n →
      ∃ a b c d : ℝ, ListFour S v u n a b c d)
    (kinds : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x →
      x = alpha ∨ (beta < x ∧ x < 2 * π / 3) ∨ x = exceptional)
    {v u n : E3} {x : ℝ} (g : Arc S v u n x) : x ≠ exceptional := by
  rintro rfl
  have large : beta < exceptional := by
    unfold exceptional
    linarith only [five_alpha_lt, pi_div_three_lt_alpha, beta_lt_two_pi_div_three]
  have rev := reverseArc g
  obtain ⟨a, _, _, _, left⟩ := lists g.start.1 (reverseLink g.mem g.start) g.axes.swap
  obtain ⟨b, _, _, _, right⟩ := lists rev.start.1 (reverseLink rev.mem rev.start) rev.axes.swap
  have ha := (kinds left.first).resolve_left (oppositeArc g large left.first)
  have hb := (kinds right.first).resolve_left (oppositeArc rev large right.first)
  have bounds := cornerBounds ha hb
  rw [← cornerInner g.axes a b] at bounds
  exact bounds.2.2 (cornerContact h left.first.last.1 right.first.last.1 bounds.1 bounds.2.1)

end Fcc.Goel.Ring
