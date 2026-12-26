/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParityDraw

/-! # Restricting a crossing calculation to positive depth

At each abscissa the difference in depth is affine. Its positive part,
restricted to the common horizontal range, is an open interval. The directed
crossing count is the change in planar order at the two ends.
-/

namespace LinkParity

noncomputable section

namespace Piece

/-- The difference in depth. -/
def depth (e f : Piece) (t : ℝ) := (e.atX t).z - (f.atX t).z

variable {e f : Piece} {u v : ℝ}

private theorem clipped (h : e.Regular f) (huv : u ≤ v)
    (hu : (e.atX u).y ≠ (f.atX u).y) (hv : (e.atX v).y ≠ (f.atX v).y)
    (hd : ∀ t, (u < t ∧ t < v) ↔ t ∈ e.overlap f ∧ 0 < e.depth f t) :
    e.cross f = e.above f u + e.above f v := by
  unfold cross
  by_cases he : e.Over f
  · rw [ite_eq_left he]
    obtain ⟨x,hx,hx',hz⟩ := he
    obtain ⟨hl,hr⟩ := (hd x).mpr ⟨hx,sub_pos.mpr hz⟩
    exact (sign_change h hx hl hr hx').symm
  rw [ite_eq_right he]
  apply no_change huv hu hv
  rintro ⟨x,hx,eq⟩
  obtain ⟨hx',hz⟩ := (hd x).mp hx
  exact he ⟨x,hx',sub_eq_zero.mp eq,sub_pos.mp hz⟩

private theorem compare (e f : Piece) {x y : ℝ} (h : x ≤ y) :
    (f.n ≤ e.n → e.depth f x ≤ e.depth f y) ∧
    (e.n ≤ f.n → e.depth f y ≤ e.depth f x) := by
  unfold depth atX
  dsimp
  constructor <;> intro <;> nlinarith

private theorem positive_span (e f : Piece) {l r : ℝ} (hlr : l < r)
    (hp : 0 < e.depth f l ∨ 0 < e.depth f r) :
    ∃ u v : ℝ, u ≤ v ∧ u ∈ Set.Icc l r ∧ v ∈ Set.Icc l r ∧
      (if 0 < e.depth f l then u = l else e.depth f u = 0) ∧
      (if 0 < e.depth f r then v = r else e.depth f v = 0) ∧
      ∀ t, (u < t ∧ t < v) ↔ (l < t ∧ t < r) ∧ 0 < e.depth f t := by
  have hc : Continuous (e.depth f) := by unfold depth atX; fun_prop
  by_cases hl : 0 < e.depth f l
  · by_cases hr : 0 < e.depth f r
    · refine ⟨l,r,hlr.le,⟨le_rfl,hlr.le⟩,⟨hlr.le,le_rfl⟩,
        by simp [hl],by simp [hr],fun t => ⟨fun h => ⟨h,?_⟩,And.left⟩⟩
      rcases le_total f.n e.n with hn|hn
      · exact hl.trans_le ((compare e f h.1.le).1 hn)
      · exact hr.trans_le ((compare e f h.2.le).2 hn)
    obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' hlr.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨le_of_not_gt hr,hl.le⟩)
    refine ⟨l,s,hs.1,⟨le_rfl,hlr.le⟩,hs,by simp [hl],by simp [hr,hz],?_⟩
    have hn : e.n < f.n :=
      lt_of_not_ge fun h => hr (hl.trans_le ((compare e f hlr.le).1 h))
    have eq (t : ℝ) : 0 < e.depth f t ↔ t < s := by
      unfold depth atX at hz ⊢
      dsimp at hz ⊢
      constructor <;> intro h <;> nlinarith
    intro t
    rw [eq]
    grind
  have hr := hp.resolve_left hl
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc hlr.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨le_of_not_gt hl,hr.le⟩)
  refine ⟨s,r,hs.2,hs,⟨hlr.le,le_rfl⟩,by simp [hl,hz],by simp [hr],?_⟩
  have hn : f.n < e.n := lt_of_not_ge fun h => hl (hr.trans_le ((compare e f hlr.le).2 h))
  have eq (t : ℝ) : 0 < e.depth f t ↔ s < t := by
    unfold depth atX at hz ⊢
    dsimp at hz ⊢
    constructor <;> intro h <;> nlinarith
  intro t
  rw [eq]
  grind

/-- A shear of the projected ordinate by the depth. -/
def tilt (d : ℝ) (e : Piece) : Piece :=
  ⟨e.l,e.r,e.lt,e.m + d*e.n,e.b + d*e.c,e.n,e.c⟩

/-- Change of coordinates of one point. -/
def tilted (d : ℝ) (p : Vertex) : Vertex := ⟨p.x,p.y+d*p.z,p.z⟩

theorem tilt_atX (d : ℝ) (e : Piece) (t : ℝ) : (e.tilt d).atX t = tilted d (e.atX t) := by
  simp [atX, tilt, tilted]
  ring

private theorem shift_end (h : e.Regular f) (hs : max e.l f.l < min e.r f.r)
    {t x : ℝ} (ht : t ∈ Set.Icc (max e.l f.l) (min e.r f.r))
    (he : x = max e.l f.l ∨ x = min e.r f.r)
    (hz : if 0 < e.depth f x then t = x else e.depth f t = 0) :
    (e.atX t).y ≠ (f.atX t).y := by
  obtain ⟨hl,hr⟩ := end_clear h hs
  by_cases hc : t = max e.l f.l ∨ t = min e.r f.r
  · rcases hc with rfl|rfl
    · exact hl
    · exact hr
  split at hz
  · exact (hc (hz.symm ▸ he)).elim
  push Not at hc
  have hx : t ∈ e.overlap f := ⟨ht.1.lt_of_ne hc.1.symm, ht.2.lt_of_ne hc.2⟩
  exact fun hy => h.2.2.2.2 t hx hy (sub_eq_zero.mp hz)

private theorem low_count (e f : Piece)
    (hl : ¬ 0 < e.depth f (max e.l f.l)) (hr : ¬ 0 < e.depth f (min e.r f.r)) :
    e.cross f = 0 := by
  unfold cross
  apply ite_eq_right
  rintro ⟨t,⟨h₁,h₂⟩,_,h₃⟩
  have h : 0 < e.depth f t := sub_pos.mpr h₃
  rcases le_total e.n f.n with hn|hn
  · exact hl (h.trans_le ((compare e f h₁.le).2 hn))
  · exact hr (h.trans_le ((compare e f h₂.le).1 hn))

/-- Directed velocity correction at one common x. -/
def delta (d : ℝ) (e f : Piece) (t : ℝ) : ZMod 2 :=
  if 0 < e.depth f t then e.above f t + (e.tilt d).above (f.tilt d) t else 0

private theorem end_delta (d : ℝ) (e f : Piece) (t x : ℝ)
    (hz : if 0 < e.depth f x then t = x else e.depth f t = 0) :
    e.above f t + (e.tilt d).above (f.tilt d) t = delta d e f x := by
  unfold delta
  split at hz
  · next hp => rw [ite_eq_left hp, hz]
  · next hp =>
    rw [ite_eq_right hp]
    have hv := sub_eq_zero.mp hz
    unfold above
    rw [tilt_atX, tilt_atX]
    simp only [tilted, hv, add_lt_add_iff_right]
    exact CharTwo.add_self_eq_zero _

private theorem shear_overlap (d : ℝ) (h : e.Regular f) (g : (e.tilt d).Regular (f.tilt d))
    (hs : max e.l f.l < min e.r f.r) :
    e.cross f + (e.tilt d).cross (f.tilt d) =
    delta d e f (max e.l f.l) + delta d e f (min e.r f.r) := by
  by_cases hp : 0 < e.depth f (max e.l f.l) ∨ 0 < e.depth f (min e.r f.r)
  · obtain ⟨u,v,huv,hu,hv,hl,hr,hc⟩ := positive_span e f hs hp
    rw [clipped h huv (shift_end h hs hu (.inl rfl) hl) (shift_end h hs hv (.inr rfl) hr) hc,
      clipped g huv (shift_end g hs hu (.inl rfl) hl) (shift_end g hs hv (.inr rfl) hr) hc,
      ← end_delta d e f u _ hl, ← end_delta d e f v _ hr]
    ac_rfl
  push Not at hp
  have hl := not_lt_of_ge hp.1
  have hr := not_lt_of_ge hp.2
  rw [low_count e f hl hr, low_count (e.tilt d) (f.tilt d) hl hr]
  simp [delta, hl, hr]

private def bitPair (d : ℝ) (u v : Vertex) : ZMod 2 :=
  if 0 < u.z - v.z then
    (if v.y < u.y then 1 else 0) + (if (tilted d v).y < (tilted d u).y then 1 else 0)
  else 0

/-- Contribution to the variation when an endpoint belongs to the upper edge. -/
def upper (d : ℝ) (f : Piece) (v : Vertex) : ZMod 2 :=
  select f v.x fun x => bitPair d v (f.atX x)

/-- Contribution when the endpoint belongs to the lower edge. -/
def lower (d : ℝ) (e : Piece) (v : Vertex) : ZMod 2 :=
  select e v.x fun x => bitPair d (e.atX x) v

theorem tilt_rule (d : ℝ) (h : e.Regular f) (g : (e.tilt d).Regular (f.tilt d)) :
    e.cross f + (e.tilt d).cross (f.tilt d) =
      upper d f (e.atX e.l) + upper d f (e.atX e.r) +
      lower d e (f.atX f.l) + lower d e (f.atX f.r) := by
  have hr : e.cross f + (e.tilt d).cross (f.tilt d) =
      if max e.l f.l < min e.r f.r then
        delta d e f (max e.l f.l) + delta d e f (min e.r f.r) else 0 := by
    split
    · exact shear_overlap d h g (by assumption)
    · next hn =>
      rw [no_overlap e f hn, no_overlap (e.tilt d) (f.tilt d) hn, zero_add]
  rw [hr, endpoints e f h.1.1 h.2.1.2.1 (delta d e f)]
  simp only [upper,lower,select,delta,depth,above,bitPair,tilt_atX]
  rfl

end Piece
end
end LinkParity
