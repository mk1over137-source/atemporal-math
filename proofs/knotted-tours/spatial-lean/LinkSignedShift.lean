/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedClip

/-! # Oriented segments under a horizontal shear

The signed overcrossing is determined by the projected determinant
together with the crossing bit. Both are unchanged by a horizontal shear.
-/

open LinkParity EightTrials PlaneNull

namespace LinkOriented

noncomputable section

/-- Orientation of the given side relative to traversal from left to right. -/
def direction (F : Frame) (e : Side) : ℤ := if F.X e.p < F.X e.q then 1 else -1

/-- Signed overcrossing with the spatial orientations of both segments. -/
def weight (F : Frame) (e f : Side) :=
  direction F e * direction F f * signedOver (F.render e) (F.render f)

private def dx (F : Frame) (e : Side) := F.X e.q - F.X e.p

private def dy (F : Frame) (e : Side) := F.apply e.q 1 - F.apply e.p 1

private def projected (F : Frame) (e f : Side) := dx F e * dy F f - dx F f * dy F e

variable {F : Frame} {S : Set Point} {e f : Side}

private theorem resolved (h : F.Good S) (he : e.On S) (hf : f.On S) :
    projected F e f =
      dx F e * dx F f * ((F.render f).m - (F.render e).m) := by
  have slope (s : Side) (hs : s.On S) : dy F s = dx F s * (F.render s).m := by
    rw [Frame.displayed h hs]
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (h.1.ne hs.1 hs.2 s.ne).symm)).symm
  rw [projected,slope e he,slope f hf]
  ring

private def polarity (x : ℝ) : ℤ := if 0 < x then 1 else -1

private theorem polarity_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    polarity (a*b) = polarity a * polarity b := by
  unfold polarity
  simp only [mul_pos_iff]
  split_ifs <;> grind

private theorem by_det (h : F.Good S) (he : e.On S) (hf : f.On S)
    (hd : Disjoint e.image f.image) :
    weight F e f = if (F.render e).cross (F.render f) = 1
      then polarity (projected F e f) else 0 := by
  unfold weight signedOver Piece.cross
  split
  · next over =>
    obtain ⟨t,ht,hy,_⟩ := over
    have hm := Piece.slope_ne (Frame.regular_pair h he hf hd) ht hy
    have hx : dx F e ≠ 0 := sub_ne_zero.mpr (h.1.ne he.1 he.2 e.ne).symm
    have hy : dx F f ≠ 0 := sub_ne_zero.mpr (h.1.ne hf.1 hf.2 f.ne).symm
    rw [ite_eq_left rfl, resolved h he hf,
      polarity_mul (mul_ne_zero hx hy) (sub_ne_zero.mpr hm.symm), polarity_mul hx hy]
    simp only [polarity,dx,sub_pos,direction]
  simp

theorem weight_shift (r : ℝ) (h : F.Good S) (h' : (F.shift r).Good S)
    (he : e.On S) (hf : f.On S) (hd : Disjoint e.image f.image) :
    weight F e f = weight (F.shift r) e f := by
  have hc := Frame.shift_list r h h' (E := [e]) (G := [f])
    (by simpa) (by simpa) (by simpa)
  simp only [crossings,List.map_singleton,List.sum_singleton] at hc
  have eq : projected (F.shift r) e f = projected F e f := by
    simp only [projected,dx,Frame.shift_x,dy]
    change _ * (F.apply f.q 1 - F.apply f.p 1) - _ * (F.apply e.q 1 - F.apply e.p 1) = _
    ring
  rw [by_det h he hf hd, by_det h' he hf hd, hc,eq]

/-- Potential difference evaluated with the orientation of the spatial side. -/
theorem oriented_ends (h : F.Good S) (he : e.On S) (P : Vertex → ℤ) :
    direction F e * (P ((F.render e).atX (F.render e).l) -
      P ((F.render e).atX (F.render e).r)) =
      P (vertex (F.apply e.p)) - P (vertex (F.apply e.q)) := by
  have hn := h.1.ne he.1 he.2 e.ne
  let f := piece (F.apply e.p,F.apply e.q) hn
  rw [Frame.displayed h he]
  change direction F e * (P (f.atX (min (F.X e.p) (F.X e.q))) -
    P (f.atX (max (F.X e.p) (F.X e.q)))) = _
  rw [← (endpoints hn).1, ← (endpoints hn).2]
  rcases hn.lt_or_gt with ho|ho
  · rw [min_eq_left ho.le,max_eq_right ho.le,direction,ite_eq_left ho,one_mul]
    rfl
  rw [min_eq_right ho.le,max_eq_left ho.le,direction,ite_eq_right (not_lt.mpr ho.le)]
  change -1 * (P (f.atX (F.X e.q)) - P (f.atX (F.X e.p))) =
    P (f.atX (F.X e.p)) - P (f.atX (F.X e.q))
  ring

/-- Contribution of a vertex against an oriented spatial segment. -/
def contribution (F : Frame) (P : Piece → Vertex → ℤ) (e : Side) (v : Point) :=
  direction F e * P (F.render e) (vertex (F.apply v))

private theorem boundary_terms (h : F.Good S) (he : e.On S)
    (P : Piece → Vertex → ℤ) :
    direction F e * direction F f *
      (P (F.render f) ((F.render e).atX (F.render e).l) -
        P (F.render f) ((F.render e).atX (F.render e).r)) =
      contribution F P f e.p - contribution F P f e.q := by
  rw [mul_comm (direction F e),mul_assoc,oriented_ends h he,mul_sub]
  rfl

/-- The vertical shear changes the signed counts by a boundary in each variable. -/
theorem weight_raise (r : ℝ) (h : F.Good S) (h' : (F.raise r).Good S)
    (he : e.On S) (hf : f.On S) (hd : Disjoint e.image f.image) :
    weight F e f - weight (F.raise r) e f =
      contribution F (upper r) f e.p - contribution F (upper r) f e.q +
        (contribution F (lower r) e f.p - contribution F (lower r) e f.q) := by
  have hx := F.raise_render r e (h.1.ne he.1 he.2 e.ne)
  have hy := F.raise_render r f (h.1.ne hf.1 hf.2 f.ne)
  have g := Frame.regular_pair h' he hf hd
  rw [hx,hy] at g
  unfold weight
  rw [hx,hy,show direction (F.raise r) = direction F from rfl,← mul_sub,
    signed_tilt r (Frame.regular_pair h he hf hd) g,mul_add,boundary_terms h he,
    mul_comm (direction F e),boundary_terms h hf]

end
end LinkOriented
