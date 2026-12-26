/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkTilt

/-! # Changing the first coordinate within a fixed planar projection -/

namespace LinkParity

open PlaneNull

noncomputable section

namespace Frame

/-- Shear in the projection plane, preserving both projected coincidences and depth. -/
def shift (F : Frame) (t : ℝ) : Frame := ⟨F.a+t,F.b+t*F.c,F.c⟩

theorem shift_x (F : Frame) (t : ℝ) (p : Point) :
    (F.shift t).X p = F.X p + t * F.apply p 1 := by
  simp [shift,apply,X]
  ring

variable {F : Frame} {S : Set Point} {e f : Side}

theorem good_shift (h : F.Good S) (t : ℝ) (hs : S.InjOn (F.shift t).X) :
    (F.shift t).Good S := by
  refine ⟨hs,?_⟩
  intro p hp q hq hpq r hr w hw hx hy
  change F.apply w 1 = F.apply r 1 at hy
  rw [shift_x, shift_x, hy, add_left_inj] at hx
  exact h.2 p hp q hq hpq r hr w hw hx hy

private theorem incident (h : F.Good S) (he : e.On S) {w : Point} (hw : w ∈ e.image) :
    F.X w ∈ Set.Icc (F.render e).l (F.render e).r ∧
      vertex (F.apply w) = (F.render e).atX (F.X w) := by
  rw [Side.image, segment_eq_image_lineMap] at hw
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hw
  have hh := h.1.ne he.1 he.2 e.ne
  rw [displayed h he]
  have heq : F.X ((AffineMap.lineMap e.p e.q) t) = t * (F.X e.q - F.X e.p) + F.X e.p := by
    rw [X,F.line,AffineMap.lineMap_apply_module']
    rfl
  constructor
  · rw [heq]
    change _ ∈ Set.Icc (min (F.X e.p) (F.X e.q)) (max (F.X e.p) (F.X e.q))
    rcases hh.lt_or_gt with hp|hp
    · rw [min_eq_left hp.le,max_eq_right hp.le]
      constructor <;> nlinarith
    · rw [min_eq_right hp.le,max_eq_left hp.le]
      constructor <;> nlinarith
  · rw [F.line, heq]
    have eq : (t * (F.X e.q - F.X e.p) + F.X e.p - F.X e.p) / (F.X e.q - F.X e.p) = t := by
      rw [add_sub_cancel_right, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hh.symm)]
    refine Eq.trans ?_ (piece_line (p := F.apply e.p) (q := F.apply e.q) hh _)
    exact congrArg (fun s => vertex (AffineMap.lineMap (F.apply e.p) (F.apply e.q) s)) eq.symm

private theorem interior {i j : Piece} (h : i.Regular j) {t : ℝ}
    (hi : t ∈ Set.Icc i.l i.r) (hj : t ∈ Set.Icc j.l j.r)
    (hy : (i.atX t).y = (j.atX t).y) : i.l < t ∧ t < i.r := by
  have contra (hc : i.Clear j t) : False :=
    hc.2.2 (hj.1.lt_of_ne hc.1.symm) (hj.2.lt_of_ne hc.2.1) hy
  exact ⟨hi.1.lt_of_ne (fun he => contra (he ▸ h.1)),
    hi.2.lt_of_ne (fun he => contra (he.symm ▸ h.2.1))⟩

private theorem over_iff (h : F.Good S) (he : e.On S) (hf : f.On S)
    (hd : Disjoint e.image f.image) :
    (F.render e).Over (F.render f) ↔
      ∃ p ∈ e.image, ∃ q ∈ f.image, F.X p = F.X q ∧ F.apply p 1 = F.apply q 1 ∧ q 2 < p 2 := by
  constructor
  · rintro ⟨t,ht,hy,hz⟩
    rw [Piece.overlap, Set.mem_Ioo, max_lt_iff, lt_min_iff] at ht
    obtain ⟨p,hp,hp'⟩ := recover h he t ht.1.1.le ht.2.1.le
    obtain ⟨q,hq,hq'⟩ := recover h hf t ht.1.2.le ht.2.2.le
    rw [← hp', ← hq'] at hy hz
    exact ⟨p,hp,q,hq,(congrArg Vertex.x hp').trans (congrArg Vertex.x hq').symm,hy,hz⟩
  · rintro ⟨p,hp,q,hq,hx,hy,hz⟩
    obtain ⟨hl,hl'⟩ := incident h he hp
    obtain ⟨hr,hr'⟩ := incident h hf hq
    rw [← hx] at hr hr'
    have eq : ((F.render e).atX (F.X p)).y = ((F.render f).atX (F.X p)).y := by
      rw [← hl',← hr']
      exact hy
    have hreg := regular_pair h he hf hd
    obtain ⟨a,b⟩ := interior hreg hl hr eq
    obtain ⟨c,d⟩ := interior hreg.symm hr hl eq.symm
    refine ⟨_,⟨max_lt a c,lt_min b d⟩,eq,?_⟩
    rw [← hl', ← hr']
    exact hz

private theorem shift_piece (r : ℝ) (h : F.Good S) (h' : (F.shift r).Good S)
    (he : e.On S) (hf : f.On S) (hd : Disjoint e.image f.image) :
    (F.render e).cross (F.render f) = ((F.shift r).render e).cross ((F.shift r).render f) := by
  have eq : (F.render e).Over (F.render f) ↔
      ((F.shift r).render e).Over ((F.shift r).render f) := by
    rw [over_iff h he hf hd, over_iff h' he hf hd]
    constructor
    · rintro ⟨p,hp,q,hq,hx,hy,hz⟩
      exact ⟨p,hp,q,hq,by rw [shift_x,shift_x,hx,hy],hy,hz⟩
    · rintro ⟨p,hp,q,hq,hx,hy,hz⟩
      change F.apply p 1 = F.apply q 1 at hy
      rw [shift_x,shift_x,hy,add_left_inj] at hx
      exact ⟨p,hp,q,hq,hx,hy,hz⟩
  unfold Piece.cross
  split_ifs <;> tauto

theorem shift_list (r : ℝ) (h : F.Good S) (h' : (F.shift r).Good S) {E G : List Side}
    (he : ∀ e ∈ E, e.On S) (hg : ∀ f ∈ G, f.On S)
    (hd : ∀ e ∈ E, ∀ f ∈ G, Disjoint e.image f.image) :
    crossings (E.map F.render) (G.map F.render) =
      crossings (E.map (F.shift r).render) (G.map (F.shift r).render) := by
  simp only [crossings,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro e h₁
  congr 1
  exact List.map_congr_left fun f h₂ => shift_piece r h h' (he _ h₁) (hg _ h₂)
    (hd e h₁ f h₂)

end Frame
end
end LinkParity
