/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkProjection
import EightTrialsEuclid

/-! # Signed variation in a depth shear

Crossing parity lifts to a signed identity. The sign of an overcrossing
is fixed by the determinant of the two affine differences in height and
depth. Each change of planar order above depth zero has the same direction
under a given shear.
-/

open LinkParity EightTrials

namespace LinkOriented

noncomputable section

private def high (e f : Piece) (t : ℝ) : ℤ :=
  if (f.atX t).y < (e.atX t).y then 1 else 0

private def changeAt (r : ℝ) (e f : Piece) (t : ℝ) : ℤ :=
  if 0 < e.depth f t then high e f t - high (e.tilt r) (f.tilt r) t else 0

variable {e f : Piece} {r : ℝ}

private theorem parity (r : ℝ) (h : e.Regular f) (g : (e.tilt r).Regular (f.tilt r))
    (hlr : max e.l f.l < min e.r f.r) :
    (2 : ℤ) ∣ signedOver e f - signedOver (e.tilt r) (f.tilt r) -
      (changeAt r e f (max e.l f.l) - changeAt r e f (min e.r f.r)) := by
  have eq (t : ℝ) : (changeAt r e f t : ZMod 2) = Piece.delta r e f t := by
    simp [changeAt,high,Piece.delta,Piece.above,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  have he := Piece.endpoints e f h.1.1 h.2.1.2.1 (Piece.delta r e f)
  rw [ite_eq_left hlr] at he
  rw [← show ((2 : ℕ) : ℤ) = 2 by rfl, ← CharP.intCast_eq_zero_iff (ZMod 2)]
  rw [Int.cast_sub,Int.cast_sub,Int.cast_sub,sub_eq_zero,signed_mod,signed_mod,eq,eq]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,he]
  have h₀ : e.cross f + (e.tilt r).cross (f.tilt r) =
      f.select e.l (Piece.delta r e f) + f.select e.r (Piece.delta r e f) +
        e.select f.l (Piece.delta r e f) + e.select f.r (Piece.delta r e f) := by
    rw [Piece.tilt_rule r h g]
    simp only [Piece.upper,Piece.lower,Piece.select,Piece.delta,Piece.above,Piece.depth,
      Piece.tilt_atX]
    rfl
  exact h₀

private def det (e f : Piece) := (e.m - f.m) * (e.c - f.c) - (e.n - f.n) * (e.b - f.b)

private theorem sign_det (he : e.Over f) :
    signedOver e f = if det e f < 0 then 1 else -1 := by
  unfold signedOver
  rw [ite_eq_left he]
  obtain ⟨x,hx,hy,hz⟩ := he
  have hd : 0 < e.depth f x := sub_pos.mpr hz
  have hs : det e f = (e.m - f.m) * e.depth f x := by
    simp only [Piece.depth,Piece.atX,det] at hy ⊢
    linear_combination (f.n-e.n) * hy
  simp [hs,mul_neg_iff,hd,not_lt_of_ge hd.le]

private theorem preserve
    (he : signedOver e f ≠ 0)
    (hf : signedOver (e.tilt r) (f.tilt r) ≠ 0) :
    signedOver e f = signedOver (e.tilt r) (f.tilt r) := by
  have over {a b : Piece} (ha : signedOver a b ≠ 0) : a.Over b := by
    by_contra hn
    exact ha (by unfold signedOver; rw [ite_eq_right hn])
  have eq : det (e.tilt r) (f.tilt r) = det e f := by
    simp only [det,Piece.tilt]
    ring
  rw [sign_det (over he),sign_det (over hf),eq]

private theorem range (e f : Piece) (r t : ℝ) :
    (0 ≤ r → -1 ≤ changeAt r e f t ∧ changeAt r e f t ≤ 0) ∧
    (r ≤ 0 → 0 ≤ changeAt r e f t ∧ changeAt r e f t ≤ 1) := by
  unfold changeAt high
  constructor <;> intro hr <;> split_ifs <;>
    first | omega | (exfalso; simp only [Piece.depth,Piece.tilt_atX,Piece.tilted] at *; nlinarith)

private theorem signs (h : e.Regular f) :
    signedOver e f = 0 ∨
      (signedOver e f = 1 ∧ high e f (max e.l f.l) = 1 ∧ high e f (min e.r f.r) = 0) ∨
      (signedOver e f = -1 ∧ high e f (max e.l f.l) = 0 ∧ high e f (min e.r f.r) = 1) := by
  unfold signedOver
  split
  · next he =>
    obtain ⟨x,⟨hl,hr⟩,hy,_⟩ := he
    have hn := Piece.slope_ne h ⟨hl,hr⟩ hy
    unfold high
    rcases hn.lt_or_gt with hm|hm
    · right
      left
      rw [ite_eq_left hm]
      split_ifs <;> first | omega | (exfalso; simp only [Piece.atX] at *; nlinarith)
    right
    right
    rw [ite_eq_right (not_lt.mpr hm.le)]
    split_ifs <;> first | omega | (exfalso; simp only [Piece.atX] at *; nlinarith)
  exact .inl rfl

private theorem signed_overlap (h : e.Regular f) (g : (e.tilt r).Regular (f.tilt r))
    (hlr : max e.l f.l < min e.r f.r) :
    signedOver e f - signedOver (e.tilt r) (f.tilt r) =
      changeAt r e f (max e.l f.l) - changeAt r e f (min e.r f.r) := by
  have hp := parity r h g hlr
  have hs : signedOver e f = 0 ∨ signedOver (e.tilt r) (f.tilt r) = 0 ∨
      signedOver e f = signedOver (e.tilt r) (f.tilt r) := by
    by_cases h₁ : signedOver e f = 0
    · exact .inl h₁
    by_cases h₂ : signedOver (e.tilt r) (f.tilt r) = 0
    · exact .inr (.inl h₂)
    exact .inr (.inr (preserve h₁ h₂))
  have hl := range e f r (max e.l f.l)
  have hr := range e f r (min e.r f.r)
  have bound : |changeAt r e f (max e.l f.l) - changeAt r e f (min e.r f.r)| ≤ 1 := by
    rw [abs_le]
    rcases le_total 0 r with hh|hh
    · have := hl.1 hh
      have := hr.1 hh
      omega
    have := hl.2 hh
    have := hr.2 hh
    omega
  rw [abs_le] at bound
  have h₁ := signs h
  have h₂ := signs g
  have rangeHigh (e f : Piece) (t : ℝ) : 0 ≤ high e f t ∧ high e f t ≤ 1 := by
    unfold high
    split <;> omega
  have lo := rangeHigh e f (max e.l f.l)
  have hi := rangeHigh e f (min e.r f.r)
  have lo' := rangeHigh (e.tilt r) (f.tilt r) (max e.l f.l)
  have hi' := rangeHigh (e.tilt r) (f.tilt r) (min e.r f.r)
  clear hl hr
  unfold changeAt at *
  simp only [show ∀ a : Piece, (a.tilt r).l = a.l from fun _ => rfl,
    show ∀ a : Piece, (a.tilt r).r = a.r from fun _ => rfl] at h₂
  split_ifs at * <;> omega

private def select (f : Piece) (x : ℝ) (h : ℝ → ℤ) :=
  if f.l < x ∧ x < f.r then h x else 0

private theorem endpoints (h : e.Regular f) (q : ℝ → ℤ) :
    (if max e.l f.l < min e.r f.r then q (max e.l f.l) - q (min e.r f.r) else 0) =
    select f e.l q - select f e.r q + (select e f.l q - select e f.r q) := by
  have he := e.lt
  have hf := f.lt
  unfold select
  rcases h.1.1.lt_or_gt with hl|hl <;> rcases h.2.1.2.1.lt_or_gt with hr|hr
  · rw [max_eq_right hl.le, min_eq_left hr.le]
    grind
  · rw [max_eq_right hl.le,min_eq_right hr.le]
    grind
  · rw [max_eq_left hl.le,min_eq_left hr.le]
    grind
  · rw [max_eq_left hl.le,min_eq_right hr.le]
    grind

private def delta (r : ℝ) (u v : Vertex) : ℤ :=
  if 0 < u.z - v.z then
    (if v.y < u.y then 1 else 0) -
    (if (Piece.tilted r v).y < (Piece.tilted r u).y then 1 else 0)
  else 0

/-- Change contributed by an endpoint on the upper segment. -/
def upper (r : ℝ) (f : Piece) (u : Vertex) :=
  select f u.x fun t => delta r u (f.atX t)

/-- Change contributed by an endpoint on the lower segment. -/
def lower (r : ℝ) (e : Piece) (v : Vertex) :=
  select e v.x fun t => delta r (e.atX t) v

private theorem no_cross (h : ¬max e.l f.l < min e.r f.r) : signedOver e f = 0 := by
  unfold signedOver
  exact ite_eq_right fun ⟨_,hx,_⟩ => h (hx.1.trans hx.2)

/-- Changing the projected ordinate by a fixed multiple of depth changes
the signed crossing count by four endpoint terms. -/
theorem signed_tilt (r : ℝ) (h : e.Regular f) (g : (e.tilt r).Regular (f.tilt r)) :
    signedOver e f - signedOver (e.tilt r) (f.tilt r) =
      upper r f (e.atX e.l) - upper r f (e.atX e.r) +
        (lower r e (f.atX f.l) - lower r e (f.atX f.r)) := by
  have eq : signedOver e f - signedOver (e.tilt r) (f.tilt r) =
      if max e.l f.l < min e.r f.r
      then changeAt r e f (max e.l f.l) - changeAt r e f (min e.r f.r) else 0 := by
    split
    · exact signed_overlap h g (by assumption)
    · next hn =>
      rw [no_cross hn,no_cross (e := e.tilt r) (f := f.tilt r) hn,sub_zero]
  rw [eq,endpoints h]
  simp only [upper,lower,select,delta,changeAt,high,Piece.tilt_atX]
  rfl

end
end LinkOriented
