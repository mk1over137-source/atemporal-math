/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsReciprocal
import LinkParityEuclid

/-! # Integer crossing signs on actual straight segments

For pieces traversed to the right the projected determinant has the sign
of the second slope minus the first. The difference of the directed
crossing contributions is the drop in the indicator that the first
segment is higher in the projection across the overlap interval.
This drop splits into endpoint ray contributions.
-/

open Finset LinkParity PlaneNull TriangleRank

namespace EightTrials

noncomputable section

private def high (e f : Piece) (x : ℝ) : ℤ :=
  if (f.atX x).y < (e.atX x).y then 1 else 0

/-- Signed crossing contribution for two pieces traversed to the right. -/
def signedOver (e f : Piece) : ℤ := by
  classical
  exact if e.Over f then (if e.m < f.m then 1 else -1) else 0

theorem signed_mod (e f : Piece) : (signedOver e f : ZMod 2) = e.cross f := by
  unfold signedOver Piece.cross
  split_ifs <;> simp [ZMod.neg_eq_self_mod_two]

private theorem drops (e f : Piece) (x : ℝ) (hx : x ∈ e.overlap f)
    (he : (e.atX x).y = (f.atX x).y) (h : e.Regular f) :
    let L := high e f (max e.l f.l)
    let R := high e f (min e.r f.r)
    (if e.m < f.m then (1 : ℤ) else -1) = L - R ∧
    (if f.m < e.m then (1 : ℤ) else -1) = R - L := by
  have ne := Piece.slope_ne h hx he
  obtain ⟨hl,hr⟩ := Set.mem_Ioo.mp hx
  dsimp only [high]
  rcases ne.lt_or_gt with hm|hm
  · rw [ite_eq_left hm,ite_eq_right (not_lt.mpr hm.le)]
    split_ifs <;> first | omega | (simp only [Piece.atX] at *; nlinarith)
  rw [ite_eq_right (not_lt.mpr hm.le),ite_eq_left hm]
  split_ifs <;> first | omega | (simp only [Piece.atX] at *; nlinarith)

private theorem signed_diff (e f : Piece) (h : e.Regular f) :
    signedOver e f - signedOver f e =
      if max e.l f.l < min e.r f.r
      then high e f (max e.l f.l) - high e f (min e.r f.r) else 0 := by
  unfold signedOver
  by_cases he : e.Over f
  · rw [ite_eq_left he,ite_eq_right (Piece.over_exclusive h he),sub_zero]
    obtain ⟨x,hx,hy,_⟩ := he
    rw [ite_eq_left (hx.1.trans hx.2)]
    exact (drops e f x hx hy h).1
  rw [ite_eq_right he]
  by_cases hf : f.Over e
  · rw [ite_eq_left hf,zero_sub]
    obtain ⟨x,hx,hy,_⟩ := hf
    rw [Piece.overlap,max_comm,min_comm] at hx
    rw [ite_eq_left (hx.1.trans hx.2),(drops e f x hx hy.symm h).2,neg_sub]
  rw [ite_eq_right hf,sub_zero]
  split
  next hsep =>
    have eq := Piece.crossing_sum h hsep
    unfold Piece.cross Piece.above at eq
    rw [ite_eq_right he,ite_eq_right hf] at eq
    unfold high
    split_ifs at * <;> simp_all
  rfl

private def interior (f : Piece) (x : ℝ) (H : ℝ → ℤ) :=
  if f.l < x ∧ x < f.r then H x else 0

private theorem ends (e f : Piece) (h : e.Regular f) (H : ℝ → ℤ) :
    (if max e.l f.l < min e.r f.r then H (max e.l f.l) - H (min e.r f.r) else 0) =
    interior e f.l H - interior e f.r H + (interior f e.l H - interior f e.r H) := by
  have he := e.lt
  have hf := f.lt
  unfold interior
  rcases h.1.1.lt_or_gt with hl|hl <;> rcases h.2.1.2.1.lt_or_gt with hr|hr
  · rw [max_eq_right hl.le, min_eq_left hr.le]
    grind
  · rw [max_eq_right hl.le,min_eq_right hr.le]
    grind
  · rw [max_eq_left hl.le,min_eq_left hr.le]
    grind
  · rw [max_eq_left hl.le,min_eq_right hr.le]
    grind

/-- Test an upward ray from a projected point. -/
def abovePoint (e : Piece) (v : Vertex) : ℤ :=
  if e.l < v.x ∧ v.x < e.r then (if v.y < (e.atX v.x).y then 1 else 0) else 0

/-- Test a downward ray from a projected point. -/
def belowPoint (f : Piece) (v : Vertex) : ℤ :=
  if f.l < v.x ∧ v.x < f.r then (if (f.atX v.x).y < v.y then 1 else 0) else 0

theorem end_diff (e f : Piece) (h : e.Regular f) :
    signedOver e f - signedOver f e =
      (abovePoint e (f.atX f.l) - abovePoint e (f.atX f.r)) +
        (belowPoint f (e.atX e.l) - belowPoint f (e.atX e.r)) := by
  rw [signed_diff e f h,ends _ _ h]
  rfl

private def direction (x y : ℝ) : ℤ := if x < y then 1 else -1

private theorem reverse {x y : ℝ} (h : x ≠ y) :
    direction x y = -direction y x := by
  unfold direction
  rcases h.lt_or_gt with e|e <;> split_ifs <;> grind

private theorem read_ends (p q : Point) (h : p 0 ≠ q 0) (F : Vertex → ℤ) :
    let e := piece (p,q) h
    direction (p 0) (q 0) * (F (e.atX e.l) - F (e.atX e.r)) = F (vertex p) - F (vertex q) := by
  let e := piece (p,q) h
  rcases h.lt_or_gt with h'|h'
  · have hl : e.l = p 0 := min_eq_left h'.le
    have hr : e.r = q 0 := max_eq_right h'.le
    change direction _ _ * (F (e.atX e.l) - F (e.atX e.r)) = _
    rw [hl,hr,endpoints h |>.1,endpoints h |>.2,direction,ite_eq_left h',one_mul]
  have hl : e.l = q 0 := min_eq_right h'.le
  have hr : e.r = p 0 := max_eq_left h'.le
  change direction _ _ * (F (e.atX e.l) - F (e.atX e.r)) = _
  rw [hl,hr,endpoints h |>.2,endpoints h |>.1,direction,ite_eq_right (not_lt.mpr h'.le)]
  ring

variable {n : ℕ}

/-- The signed count of crossings where the first segment passes above
the second. Each direction sign records the orientation relative to
increasing horizontal coordinate. Ties in that coordinate give zero. -/
def oriented (x : Fin n → Point) : Cross (Fin n) := fun a b c d =>
  if h : x a 0 ≠ x b 0 then
    if k : x c 0 ≠ x d 0 then
      direction (x a 0) (x b 0) * direction (x c 0) (x d 0) *
        signedOver (piece (x a,x b) h) (piece (x c,x d) k)
    else 0
  else 0

private theorem oriented_left (x : Fin n → Point) (a b c d : Fin n) :
    oriented x a b c d = -oriented x b a c d := by
  unfold oriented
  by_cases h : x a 0 ≠ x b 0
  · rw [dite_eq_left h,dite_eq_left h.symm]
    split
    · rw [piece_symm h,reverse h]
      ring
    simp
  rw [dite_eq_right h,dite_eq_right (fun e => h e.symm),neg_zero]

private theorem oriented_right (x : Fin n → Point) (a b c d : Fin n) :
    oriented x a b c d = -oriented x a b d c := by
  unfold oriented
  split
  · by_cases k : x c 0 ≠ x d 0
    · rw [dite_eq_left k,dite_eq_left k.symm,piece_symm k,reverse k]
      ring
    rw [dite_eq_right k,dite_eq_right (fun e => k e.symm),neg_zero]
  simp

private theorem oriented_mod (x : Fin n → Point) (a b c d : Fin n)
    (h : x a 0 ≠ x b 0) (k : x c 0 ≠ x d 0) :
    (oriented x a b c d : ZMod 2) = (piece (x a,x b) h).cross (piece (x c,x d) k) := by
  have dir (s t : ℝ) : (direction s t : ZMod 2) = 1 := by
    unfold direction
    split <;> simp [ZMod.neg_eq_self_mod_two]
  rw [oriented,dite_eq_left h,dite_eq_left k,Int.cast_mul,Int.cast_mul,dir,dir,
    one_mul,one_mul,signed_mod]

private def potential (x : Fin n → Point) (P : Piece → Vertex → ℤ) (a b c : Fin n) :=
  if h : x a 0 ≠ x b 0 then
    direction (x a 0) (x b 0) * P (piece (x a,x b) h) (vertex (x c))
  else 0

theorem oriented_rule (x : Fin n → Point) (hx : Function.Injective (fun i => x i 0))
    (hy : Projected x) (hz : GeneralPosition x) : EndpointRule (oriented x) := by
  refine ⟨potential x abovePoint,potential x belowPoint,?_⟩
  intro a b c d hn
  have h : x a 0 ≠ x b 0 := hx.ne (by simp at hn; grind)
  have k : x c 0 ≠ x d 0 := hx.ne (by simp at hn; grind)
  let u := piece (x a,x b) h
  let v := piece (x c,x d) k
  have hf := read_ends (x c) (x d) k (abovePoint u)
  have hg := read_ends (x a) (x b) h (belowPoint v)
  simp only [oriented,potential,dite_eq_left h,dite_eq_left k]
  rw [mul_comm (direction (x c 0) (x d 0)) (direction (x a 0) (x b 0)),← mul_sub,
    end_diff u v (regular hx hy hz hn h k)]
  calc
    _ = direction (x a 0) (x b 0) * (abovePoint u (vertex (x c)) - abovePoint u (vertex (x d))) +
        direction (x c 0) (x d 0) * (belowPoint v (vertex (x a)) - belowPoint v (vertex (x b))) := by
      rw [← hf,← hg]
      unfold u v
      ring
    _ = _ := by rw [mul_sub,mul_sub]

/-- All trial inputs follow from the Euclidean configuration and its
regular projection, with no link, parity or frequency hypotheses. -/
theorem euclidean (x : Fin n → Point) (hx : Function.Injective (fun i => x i 0))
    (hy : Projected x) (hz : GeneralPosition x) :
    ∃ D W C, Diagram D W C ∧ Signed (oriented x) C ∧ Reciprocal (oriented x) := by
  obtain ⟨D,W,C,hd,hc⟩ := euclidean_diagram x hx hy hz
  refine ⟨D,W,C,hd,⟨oriented_left x,oriented_right x,?_⟩,reciprocal (oriented_rule x hx hy hz)⟩
  intro a b c d hn
  have h : x a 0 ≠ x b 0 := hx.ne (by simp at hn; grind)
  have k : x c 0 ≠ x d 0 := hx.ne (by simp at hn; grind)
  rw [oriented_mod x a b c d h k,hc a b c d hn h k]

/-- In a regular straight projection at least 6400 of 40320 local
orderings have nonzero signed exchange link. -/
theorem euclidean_facebound (x : Fin n → Point) (hx : Function.Injective (fun i => x i 0))
    (hy : Projected x) (hz : GeneralPosition x) (e : Fin 8 ↪ Fin n) :
    6400 ≤ #{σ : Equiv.Perm (Fin 8) | exchange (oriented x) (σ.toEmbedding.trans e) ≠ 0} := by
  obtain ⟨_,_,_,hd,hs,_⟩ := euclidean x hx hy hz
  exact facebound hd hs e

end

end EightTrials
