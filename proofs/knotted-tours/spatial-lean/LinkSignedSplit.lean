/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedMotion

/-! # Inserting one corner in a signed segment pairing

In a common good projection the new corner misses the other piece.
A crossing belongs to exactly one of the two open subsegments.
-/

open LinkParity PlaneNull EightTrials

namespace LinkOriented

noncomputable section

private def test (rev : Bool) (e f : Piece) : Prop :=
  if rev then f.Over e else e.Over f

private def hit (rev : Bool) (e f : Piece) (x : ℝ) : Prop :=
  (e.atX x).y = (f.atX x).y ∧
    if rev then (e.atX x).z < (f.atX x).z else (f.atX x).z < (e.atX x).z

private theorem test_iff (rev : Bool) (e f : Piece) :
    test rev e f ↔ ∃ x ∈ e.overlap f, hit rev e f x := by
  cases rev
  · rfl
  simp only [test,Piece.Over,hit,ite_true,Piece.overlap]
  rw [max_comm,min_comm]
  simp only [eq_comm]

private def signAt (rev : Bool) (e f : Piece) : ℤ :=
  if rev then (if f.m < e.m then 1 else -1) else (if e.m < f.m then 1 else -1)

private def countAt (rev : Bool) (e f : Piece) : ℤ :=
  if rev then signedOver f e else signedOver e f

private theorem hit_eq (rev : Bool) (e f : Piece) (h : test rev e f) :
    countAt rev e f = signAt rev e f := by
  cases rev
  · exact ite_eq_left h
  exact ite_eq_left h

private theorem miss_eq (rev : Bool) (e f : Piece) (h : ¬test rev e f) :
    countAt rev e f = 0 := by
  cases rev
  · exact ite_eq_right h
  exact ite_eq_right h

variable {a b e f : Piece}

private def SameLine (a e : Piece) :=
  a.m = e.m ∧ ∀ t, a.atX t = e.atX t

private theorem test_restrict (rev : Bool) (ha : SameLine a e)
    (hl : e.l ≤ a.l) (hr : a.r ≤ e.r) (h : test rev a f) : test rev e f := by
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := (test_iff rev a f).mp h
  rw [max_lt_iff] at h₁
  rw [lt_min_iff] at h₂
  exact (test_iff rev e f).mpr ⟨x,⟨max_lt (hl.trans_lt h₁.1) h₁.2,
    lt_min (h₂.1.trans_le hr) h₂.2⟩,by simpa only [hit,ha.2] using hx⟩

private theorem test_partition (rev : Bool) (ha : SameLine a e) (hb : SameLine b e)
    (hl : a.l = e.l) (hm : a.r = b.l) (hr : b.r = e.r)
    (hc : a.Regular f) (h : test rev e f) :
    test rev a f ∨ test rev b f := by
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := (test_iff rev e f).mp h
  rw [max_lt_iff,← hl] at h₁
  rw [lt_min_iff,← hr] at h₂
  have hn : x ≠ a.r := by
    rintro rfl
    apply hc.2.1.2.2 h₁.2 h₂.2
    rw [ha.2]
    exact hx.1
  rcases hn.lt_or_gt with ho|ho
  · exact .inl ((test_iff rev a f).mpr ⟨x,⟨max_lt h₁.1 h₁.2,lt_min ho h₂.2⟩,
      by simpa only [hit,ha.2] using hx⟩)
  exact .inr ((test_iff rev b f).mpr ⟨x,⟨max_lt (hm ▸ ho) h₁.2,lt_min h₂.1 h₂.2⟩,
    by simpa only [hit,hb.2] using hx⟩)

private theorem unique_half (rev : Bool) (ha : SameLine a e) (hb : SameLine b e)
    (hm : a.r = b.l) (hc : a.Regular f)
    (h : test rev a f) (k : test rev b f) : False := by
  obtain ⟨x,hx,hy,_⟩ := (test_iff rev a f).mp h
  obtain ⟨z,hz,hw,_⟩ := (test_iff rev b f).mp k
  have hn := Piece.slope_ne hc hx hy
  have hl : x < z := by
    rw [Piece.overlap,Set.mem_Ioo,max_lt_iff,lt_min_iff] at hx hz
    exact hx.2.1.trans (hm.symm ▸ hz.1.1)
  rw [hb.2,← ha.2] at hw
  apply mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hl.ne)
  simp only [Piece.atX] at hy hw
  linear_combination hy - hw

private theorem count_partition (rev : Bool) (ha : SameLine a e) (hb : SameLine b e)
    (hl : a.l = e.l) (hm : a.r = b.l) (hr : b.r = e.r) (hc : a.Regular f) :
    countAt rev e f = countAt rev a f + countAt rev b f := by
  by_cases h : test rev e f
  · rcases test_partition rev ha hb hl hm hr hc h with h₁|h₂
    · rw [hit_eq _ _ _ h, hit_eq _ _ _ h₁,miss_eq _ _ _ (unique_half rev ha hb hm hc h₁),
        add_zero]
      simp only [signAt,ha.1]
    rw [hit_eq _ _ _ h,hit_eq _ _ _ h₂,
      miss_eq _ _ _ (fun h₁ => unique_half rev ha hb hm hc h₁ h₂),zero_add]
    simp only [signAt,hb.1]
  have h₁ : ¬ test rev a f :=
    mt (test_restrict rev ha hl.ge (by rw [hm,← hr]; exact b.lt.le)) h
  have h₂ : ¬ test rev b f :=
    mt (test_restrict rev hb (by rw [← hl,← hm]; exact a.lt.le) hr.le) h
  rw [miss_eq _ _ _ h,miss_eq _ _ _ h₁,miss_eq _ _ _ h₂,zero_add]

private theorem line_eq {x y : ℝ} (h : x ≠ y)
    (hx : a.atX x = e.atX x) (hy : a.atX y = e.atX y) : SameLine a e := by
  have equal (m b r c : ℝ) (h₁ : m*x+b = r*x+c) (h₂ : m*y+b = r*y+c) :
      m = r ∧ b = c := by
    have eq : m = r := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (m-r)*(x-y) = 0 by linear_combination h₁ - h₂)).resolve_right (sub_ne_zero.mpr h))
    exact ⟨eq,by rw [eq] at h₁; exact add_left_cancel h₁⟩
  obtain ⟨hm,hb⟩ := equal a.m a.b e.m e.b (congrArg Vertex.y hx) (congrArg Vertex.y hy)
  obtain ⟨hn,hc⟩ := equal a.n a.c e.n e.c (congrArg Vertex.z hx) (congrArg Vertex.z hy)
  exact ⟨hm,fun t => by simp [Piece.atX,hm,hb,hn,hc]⟩

variable {F : Frame} {S : Set Point} {u v d w : Side}

private theorem interior (h : F.Good S) (hd : d.On S) {p : Point}
    (hp : p ∈ openSegment ℝ d.p d.q) :
    ((F.X d.p < F.X p ∧ F.X p < F.X d.q) ∨
     (F.X d.q < F.X p ∧ F.X p < F.X d.p)) ∧
    (F.render d).atX (F.X p) = vertex (F.apply p) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t,⟨hl,hr⟩,rfl⟩ := hp
  have hh := h.1.ne hd.1 hd.2 d.ne
  have heq : F.X (AffineMap.lineMap d.p d.q t) = t * (F.X d.q - F.X d.p) + F.X d.p := by
    rw [Frame.X,F.line,AffineMap.lineMap_apply_module']
    rfl
  rw [heq,Frame.displayed h hd,F.line]
  constructor
  · rcases hh.lt_or_gt with hh|hh
    · left; constructor <;> nlinarith
    right; constructor <;> nlinarith
  have eq : (t * (F.X d.q - F.X d.p) + F.X d.p - F.X d.p) / (F.X d.q - F.X d.p) = t := by
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hh.symm)]
  exact (piece_line (p := F.apply d.p) (q := F.apply d.q) hh _).symm.trans
    (congrArg (fun s => vertex (AffineMap.lineMap (F.apply d.p) (F.apply d.q) s)) eq)

private theorem ends_frame (h : F.Good S) (hu : u.On S) :
    (F.render u).atX (F.X u.p) = vertex (F.apply u.p) ∧
    (F.render u).atX (F.X u.q) = vertex (F.apply u.q) := by
  rw [Frame.displayed h hu]
  exact endpoints (h.1.ne hu.1 hu.2 u.ne)

private theorem bounds (h : F.Good S) (hu : u.On S) :
    (F.render u).l = min (F.X u.p) (F.X u.q) ∧ (F.render u).r = max (F.X u.p) (F.X u.q) := by
  rw [Frame.displayed h hu]
  exact ⟨rfl,rfl⟩

/-- Replacing one oriented side by two successive subsegments adds their
signed counts, regardless of which strand passes over the other. -/
theorem subdivide (h : F.Good S) (hd : d.On S) (hw : w.On S)
    (hx : u.q ∈ S) (hp : u.p = d.p) (hm : u.q = v.p) (hq : v.q = d.q)
    (hit : u.q ∈ openSegment ℝ d.p d.q) (dis : Disjoint d.image w.image) :
    weight F d w = weight F u w + weight F v w ∧
    weight F w d = weight F w u + weight F w v := by
  have hu : u.On S := ⟨hp.symm ▸ hd.1,hx⟩
  have hv : v.On S := ⟨hm ▸ hx,hq.symm ▸ hd.2⟩
  obtain ⟨ho,hx'⟩ := interior h hd hit
  have hu' := line_eq (h.1.ne hu.1 hu.2 u.ne)
    ((ends_frame h hu).1.trans (hp.symm ▸ (ends_frame h hd).1.symm))
    ((ends_frame h hu).2.trans hx'.symm)
  have hv' := line_eq (h.1.ne hv.1 hv.2 v.ne)
    ((ends_frame h hv).1.trans (hm ▸ hx'.symm))
    ((ends_frame h hv).2.trans (hq.symm ▸ (ends_frame h hd).2.symm))
  have hc := openSegment_subset_segment ℝ _ _ hit
  have h₁ := Frame.regular_pair h hu hw (dis.mono_left
    ((convex_segment (𝕜 := ℝ) d.p d.q).segment_subset (hp.symm ▸ left_mem_segment ℝ _ _) hc))
  have h₂ := Frame.regular_pair h hv hw (dis.mono_left
    ((convex_segment (𝕜 := ℝ) d.p d.q).segment_subset (hm ▸ hc) (hq.symm ▸ right_mem_segment ℝ _ _)))
  have eq (rev : Bool) : countAt rev (F.render d) (F.render w) =
      countAt rev (F.render u) (F.render w) + countAt rev (F.render v) (F.render w) := by
    obtain ⟨ul,ur⟩ := bounds h hu
    obtain ⟨vl,vr⟩ := bounds h hv
    obtain ⟨dl,dr⟩ := bounds h hd
    rcases ho with hl|hr
    · apply count_partition rev hu' hv' _ _ _ h₁ <;> grind
    rw [add_comm]
    apply count_partition rev hv' hu' _ _ _ h₂ <;> grind
  have hdir : direction F u = direction F d ∧ direction F v = direction F d := by
    unfold direction
    split_ifs <;> grind
  have hleft : signedOver (F.render d) (F.render w) = _ := eq false
  have hright : signedOver (F.render w) (F.render d) = _ := eq true
  simp only [weight,hdir.1,hdir.2,hleft,hright,countAt,mul_add,ite_true,
    Bool.false_eq_true,ite_false,and_self]

end
end LinkOriented
