/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkShift

/-! # Independence of the regular frame for closed polygonal links

A horizontal shear fixes each crossing. A vertical shear changes each
crossing table by endpoint terms which sum to zero on closed chains.
Two good frames can be connected by a finite sequence of the two shears
whose intermediate frames are also good.
-/

namespace LinkParity

open PlaneNull Filter

noncomputable section

namespace Frame

variable {F G : Frame} {S : Set Point}

private def ratio (G : Frame) (A B c : ℝ) : ℝ := (A*c - B)/(c - G.c)

private theorem shift_separates (G : Frame) {p q : Point} (hx : G.X p ≠ G.X q)
    {A B : ℝ} (hn : B ≠ A*G.c) :
    ∀ᶠ c : ℝ in atTop, (G.shift (ratio G A B c)).X p ≠ (G.shift (ratio G A B c)).X q := by
  let x := G.X p - G.X q
  let y := G.apply p 1 - G.apply q 1
  filter_upwards [eventually_ne_atTop G.c, separate 0 (x+A*y) (G.c*x+B*y) 0] with c hc hs
  intro he
  rw [shift_x,shift_x] at he
  have eq : x + ratio G A B c * y = 0 := by unfold x y; linarith
  unfold ratio at eq
  have h := sub_ne_zero.mpr hc
  field_simp at eq
  obtain ⟨h₁,h₂⟩ := hs (by linarith)
  have hz : (B - A*G.c)*y = 0 := by linear_combination -h₁ - G.c*h₂
  have hy := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  rw [hy,mul_zero,add_zero] at h₂
  exact (sub_ne_zero.mpr hx) h₂

private theorem raise_good (F : Frame) (hs : S.Finite) (h : S.InjOn F.X) :
    ∀ᶠ c : ℝ in atTop, Good ⟨F.a,F.b,c⟩ S := by
  have he := (eventually_all_finite hs).mpr fun p _ =>
    (eventually_all_finite hs).mpr fun q _ =>
      (eventually_all_finite hs).mpr fun r _ => vertical F p q r
  exact he.mono fun _ hc =>
    ⟨h, fun p hp q hq hn r hr => hc p hp q hq r hr (h.ne hp hq hn)⟩

private theorem change_x (hG : G.Good S) (hs : S.Finite) {A B : ℝ} (hn : B ≠ A*G.c) :
    ∀ᶠ c : ℝ in atTop, (G.shift (ratio G A B c)).Good S := by
  have he : ∀ᶠ c : ℝ in atTop, ∀ p ∈ S, ∀ q ∈ S,
      (G.shift (ratio G A B c)).X p = (G.shift (ratio G A B c)).X q → p = q := by
    refine (eventually_all_finite hs).mpr fun p hp =>
      (eventually_all_finite hs).mpr fun q hq => ?_
    by_cases h : p = q
    · exact Eventually.of_forall fun _ _ => h
    exact (shift_separates G (hG.1.ne hp hq h) hn).mono fun _ hv he => (hv he).elim
  exact he.mono fun _ hx => good_shift hG _ fun p hp q hq => hx p hp q hq

private theorem bridge (hs : S.Finite) (hF : F.Good S) (hG : G.Good S) :
    ∃ c u : ℝ, Good ⟨F.a,F.b,c⟩ S ∧ (G.shift u).Good S ∧
      F.b + (G.a + u - F.a)*c = G.b + u*G.c := by
  let A := F.a - G.a
  let B := F.b - G.b
  by_cases hn : B = A*G.c
  · have he : G.shift A = ⟨F.a,F.b,G.c⟩ := by
      unfold A B at *
      simp only [shift,Frame.mk.injEq]
      exact ⟨by linarith,by linarith,trivial⟩
    have hh := good_shift hG A (by rw [he]; exact hF.1)
    refine ⟨G.c,A, he ▸ hh,hh,?_⟩
    unfold A B at *
    linarith
  obtain ⟨c,⟨hf,hg⟩,hc⟩ :=
    (((raise_good F hs hF.1).and (change_x hG hs hn)).and (eventually_ne_atTop G.c)).exists
  refine ⟨c,ratio G A B c,hf,hg,?_⟩
  have eq : ratio G A B c * (c-G.c) = A*c - B :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hc)
  unfold A B at *
  linarith

private theorem same_x (L : Frame → ZMod 2)
    (vert : ∀ (H : Frame) r, H.Good S → (H.raise r).Good S → L H = L (H.raise r))
    (hF : F.Good S) (hG : G.Good S) (ha : F.a = G.a) (hb : F.b = G.b) : L F = L G := by
  have eq : F.raise (G.c-F.c) = G := by
    cases G
    simp [raise,ha,hb]
  exact (vert F _ hF (eq.symm ▸ hG)).trans (congrArg L eq)

theorem compare (L : Frame → ZMod 2)
    (vert : ∀ (H : Frame) r, H.Good S → (H.raise r).Good S → L H = L (H.raise r))
    (horiz : ∀ (H : Frame) r, H.Good S → (H.shift r).Good S → L H = L (H.shift r))
    (hs : S.Finite) (hF : F.Good S) (hG : G.Good S) : L F = L G := by
  obtain ⟨c,u,hh,hk,he⟩ := bridge hs hF hG
  let H : Frame := ⟨F.a,F.b,c⟩
  let K := G.shift u
  let t := G.a + u - F.a
  have ha : (H.shift t).a = K.a := by simp [H,K,t,shift]
  have hb : (H.shift t).b = K.b := he
  have heq : (H.shift t).X = K.X := by
    funext p
    change _ + (H.shift t).a * _ + (H.shift t).b * _ = _
    rw [ha,hb]
    rfl
  have h' : (H.shift t).Good S := good_shift hh _ (by rw [heq]; exact hk.1)
  exact (same_x L vert hF hh rfl rfl).trans ((horiz H t hh h').trans
    ((same_x L vert h' hk ha hb).trans (horiz G u hG hk).symm))

end Frame

/-- Projection independence of the directed crossing parity of closed chains.
This compares the actual segment crossings in any two good frames. -/
theorem closed_independent {S : Set Point} (hs : S.Finite) {F G : Frame}
    (hF : F.Good S) (hG : G.Good S) {A B : List Side}
    (hu : Closed A) (hv : Closed B)
    (he : ∀ e ∈ A, e.On S) (hg : ∀ f ∈ B, f.On S)
    (hd : ∀ e ∈ A, ∀ f ∈ B, Disjoint e.image f.image) :
    crossings (A.map F.render) (B.map F.render) =
      crossings (A.map G.render) (B.map G.render) :=
  Frame.compare (fun H => crossings (A.map H.render) (B.map H.render))
    (fun _ r h h' => raise_closed r h h' hu hv he hg hd)
    (fun _ r h h' => Frame.shift_list r h h' he hg hd) hs hF hG

end
end LinkParity
