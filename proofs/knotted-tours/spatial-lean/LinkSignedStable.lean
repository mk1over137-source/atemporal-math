/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedExchange

/-! # Stability of signed crossings

A strict overcrossing persists when the two segments move a little.
Noncrossings persist by tracking the order at the ends of the overlap.
This second argument includes parallel supporting lines.
-/

open LinkParity PlaneNull EightTrials Filter Topology

namespace LinkOriented

noncomputable section

/-- Convergence in the six coordinates of an affine piece. -/
structure Converges (e : ℕ → Piece) (p : Piece) : Prop where
  left : Tendsto (fun k => (e k).l) atTop (𝓝 p.l)
  right : Tendsto (fun k => (e k).r) atTop (𝓝 p.r)
  slope : Tendsto (fun k => (e k).m) atTop (𝓝 p.m)
  offset : Tendsto (fun k => (e k).b) atTop (𝓝 p.b)
  height : Tendsto (fun k => (e k).n) atTop (𝓝 p.n)
  intercept : Tendsto (fun k => (e k).c) atTop (𝓝 p.c)

variable {e f : ℕ → Piece} {p q : Piece}

private theorem over_open (hp : Converges e p) (hq : Converges f q)
    (h : p.Regular q) (ho : p.Over q) :
    ∀ᶠ k in atTop, (e k).Over (f k) ∧ signedOver (e k) (f k) = signedOver p q := by
  obtain ⟨x,hx,hy,hz⟩ := ho
  have hm := Piece.slope_ne h hx hy
  let X := fun k => ((f k).b - (e k).b) / ((e k).m - (f k).m)
  have hx' : x = (q.b - p.b) / (p.m - q.m) := by
    apply (eq_div_iff (sub_ne_zero.mpr hm)).mpr
    simp only [Piece.atX] at hy
    linarith
  have hX : Tendsto X atTop (𝓝 x) := by
    rw [hx']
    exact (hq.offset.sub hp.offset).div (hp.slope.sub hq.slope) (sub_ne_zero.mpr hm)
  have hd := ((hq.height.mul hX).add hq.intercept).eventually_lt
    ((hp.height.mul hX).add hp.intercept) hz
  have hl := (hp.left.max hq.left).eventually_lt hX hx.1
  have hr := hX.eventually_lt (hp.right.min hq.right) hx.2
  have hs : ∀ᶠ k in atTop, (e k).m ≠ (f k).m ∧ ((e k).m < (f k).m ↔ p.m < q.m) := by
    rcases hm.lt_or_gt with a|a
    · exact (hp.slope.eventually_lt hq.slope a).mono fun _ b => ⟨b.ne,iff_of_true b a⟩
    exact (hq.slope.eventually_lt hp.slope a).mono fun _ b =>
      ⟨b.ne.symm,iff_of_false b.not_gt a.not_gt⟩
  filter_upwards [hd,hl,hr,hs] with k hdk hlk hrk hsk
  have ho : (e k).Over (f k) := by
    refine ⟨X k,⟨hlk,hrk⟩,?_,hdk⟩
    have eq := div_mul_cancel₀ ((f k).b - (e k).b) (sub_ne_zero.mpr hsk.1)
    simp only [Piece.atX,X]
    linarith
  exact ⟨ho,by simp [signedOver,ho,show p.Over q from ⟨x,hx,hy,hz⟩,hsk.2]⟩

private theorem above_stable (hp : Converges e p) (hq : Converges f q)
    {X : ℕ → ℝ} {x : ℝ} (hX : Tendsto X atTop (𝓝 x))
    (hxy : (p.atX x).y ≠ (q.atX x).y) :
    ∀ᶠ k in atTop, (e k).above (f k) (X k) = p.above q x := by
  have h₁ := (hp.slope.mul hX).add hp.offset
  have h₂ := (hq.slope.mul hX).add hq.offset
  rcases hxy.lt_or_gt with h|h
  · filter_upwards [h₁.eventually_lt h₂ h] with k hk
    exact (ite_eq_right hk.not_gt).trans (ite_eq_right h.not_gt).symm
  filter_upwards [h₂.eventually_lt h₁ h] with k hk
  exact (ite_eq_left hk).trans (ite_eq_left h).symm

private theorem no_over {a b : Piece} (h : ¬max a.l b.l < min a.r b.r) :
    ¬a.Over b := fun ⟨_,hx,_⟩ => h (hx.1.trans hx.2)

private theorem no_over_open (hp : Converges e p) (hq : Converges f q)
    (h : p.Regular q) (h' : ∀ k, (e k).Regular (f k)) (ho : ¬p.Over q) :
    ∀ᶠ k in atTop, ¬(e k).Over (f k) := by
  by_cases hm : q.Over p
  · filter_upwards [over_open hq hp h.symm hm] with k hk
    exact Piece.over_exclusive (h' k).symm hk.1
  have hl := hp.left.max hq.left
  have hr := hp.right.min hq.right
  by_cases hs : max p.l q.l < min p.r q.r
  · obtain ⟨ha,hb⟩ := Piece.end_clear h hs
    have eq := Piece.crossing_sum h hs
    unfold Piece.cross at eq
    rw [ite_eq_right ho,ite_eq_right hm,zero_add] at eq
    filter_upwards [hl.eventually_lt hr hs,above_stable hp hq hl ha,above_stable hp hq hr hb]
      with k hk ha' hb'
    intro hc
    have eq' := Piece.crossing_sum (h' k) hk
    unfold Piece.cross at eq'
    rw [ite_eq_left hc,ite_eq_right (Piece.over_exclusive (h' k) hc),add_zero,
      ha',hb',← eq] at eq'
    exact one_ne_zero eq'
  have lt : min p.r q.r < max p.l q.l := by
    have h₁ := h.1.2.1
    have h₂ := h.2.1.1
    have h₃ := p.lt
    have h₄ := q.lt
    grind
  exact (hr.eventually_lt hl lt).mono fun _ hk => no_over hk.not_gt

theorem signed_stable (hp : Converges e p) (hq : Converges f q)
    (h : p.Regular q) (h' : ∀ k, (e k).Regular (f k)) :
    ∀ᶠ k in atTop, signedOver (e k) (f k) = signedOver p q := by
  by_cases ho : p.Over q
  · exact (over_open hp hq h ho).mono fun _ hk => hk.2
  filter_upwards [no_over_open hp hq h h' ho] with k hk
  simp [signedOver,hk,ho]

variable {F : Frame} {S : Set Point} {a b : ℕ → Side} {u v : Side}

private theorem coord (F : Frame) {p : ℕ → Point} {z : Point}
    (h : Tendsto p atTop (𝓝 z)) (i : Fin 3) :
    Tendsto (fun k => F.apply (p k) i) atTop (𝓝 (F.apply z i)) := by
  have hc (j : Fin 3) : Tendsto (fun k => p k j) atTop (𝓝 (z j)) :=
    ((EuclideanSpace.proj j).continuous.tendsto _).comp h
  fin_cases i
  · exact ((hc 0).add (tendsto_const_nhds.mul (hc 1))).add (tendsto_const_nhds.mul (hc 2))
  · exact (hc 1).add (tendsto_const_nhds.mul (hc 2))
  exact hc 2

/-- Under a fixed good projection, convergence of endpoints implies convergence
of all six affine parameters and of the orientation signs. -/
theorem segment_stable (h : F.Good S) (ha : ∀ k, (a k).On S) (hu : u.On S)
    (hp : Tendsto (fun k => (a k).p) atTop (𝓝 u.p))
    (hq : Tendsto (fun k => (a k).q) atTop (𝓝 u.q)) :
    Converges (fun k => F.render (a k)) (F.render u) ∧
    ∀ᶠ k in atTop, direction F (a k) = direction F u := by
  have hn := h.1.ne hu.1 hu.2 u.ne
  have h₁ := coord F hp 0
  have h₂ := coord F hq 0
  have hc (i : Fin 3) := ((coord F hq i).sub (coord F hp i)).div (h₂.sub h₁)
    (sub_ne_zero.mpr hn.symm)
  constructor
  · simp only [Frame.displayed h hu,fun k => Frame.displayed h (ha k)]
    exact ⟨h₁.min h₂,h₁.max h₂,hc 1,(coord F hp 1).sub ((hc 1).mul h₁),
      hc 2,(coord F hp 2).sub ((hc 2).mul h₁)⟩
  rcases hn.lt_or_gt with he|he
  · filter_upwards [h₁.eventually_lt h₂ he] with k hk
    exact (ite_eq_left hk).trans (ite_eq_left he).symm
  filter_upwards [h₂.eventually_lt h₁ he] with k hk
  exact (ite_eq_right hk.not_gt).trans (ite_eq_right he.not_gt).symm

/-- The signed overcrossing eventually agrees with its limiting value. -/
theorem weight_stable (h : F.Good S) (ha : ∀ k, (a k).On S) (hb : ∀ k, (b k).On S)
    (hu : u.On S) (hv : v.On S) (hd : Disjoint u.image v.image)
    (hd' : ∀ k, Disjoint (a k).image (b k).image)
    (hp : Tendsto (fun k => (a k).p) atTop (𝓝 u.p))
    (hq : Tendsto (fun k => (a k).q) atTop (𝓝 u.q))
    (hp' : Tendsto (fun k => (b k).p) atTop (𝓝 v.p))
    (hq' : Tendsto (fun k => (b k).q) atTop (𝓝 v.q)) :
    ∀ᶠ k in atTop, weight F (a k) (b k) = weight F u v := by
  obtain ⟨he,hs⟩ := segment_stable h ha hu hp hq
  obtain ⟨hf,ht⟩ := segment_stable h hb hv hp' hq'
  have hz := signed_stable he hf (Frame.regular_pair h hu hv hd)
    (fun k => Frame.regular_pair h (ha k) (hb k) (hd' k))
  filter_upwards [hs,ht,hz] with k he' hf' hz'
  rw [weight,weight,he',hf',hz']

end
end LinkOriented
