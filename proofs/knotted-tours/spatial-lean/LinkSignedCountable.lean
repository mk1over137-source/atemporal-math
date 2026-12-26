/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedStable

/-! # A simultaneous projection for a countable family of vertices

There is a single good frame for the union of the corner sets along a
convergent sequence of polygonal links and its limit. Each choice of a
shear parameter excludes only countably many real numbers.
-/

open LinkParity PlaneNull

namespace LinkOriented

noncomputable section

private theorem separate {ι : Type*} [Countable ι] (x y : ι → ℝ × ℝ) :
    ∃ t : ℝ, ∀ i, (x i).1 + t*(x i).2 = (y i).1 + t*(y i).2 → x i = y i := by
  let f (i : ι) := ((y i).1 - (x i).1) / ((x i).2 - (y i).2)
  have hn : Set.range f ≠ Set.univ := fun h =>
    Set.not_countable_univ (h ▸ Set.countable_range f)
  obtain ⟨t,ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  refine ⟨t, fun i h => ?_⟩
  by_cases he : (x i).2 = (y i).2
  · exact Prod.ext (by rw [he] at h; exact add_right_cancel h) he
  exact (ht ⟨i, (eq_div_iff (sub_ne_zero.mpr he) |>.mpr (show
    t * ((x i).2 - (y i).2) = (y i).1 - (x i).1 by linarith)).symm⟩).elim

variable {S : Set Point}

private theorem horizontal (hs : S.Countable) : ∃ a b : ℝ, S.InjOn (Frame.mk a b 0).X := by
  let := hs.to_subtype
  obtain ⟨a,ha⟩ := separate (fun i : S × S => (i.1.val 0, i.1.val 1))
    (fun i => (i.2.val 0, i.2.val 1))
  obtain ⟨b,hb⟩ := separate (fun i : S × S => (i.1.val 0 + a*i.1.val 1, i.1.val 2))
    (fun i => (i.2.val 0 + a*i.2.val 1, i.2.val 2))
  refine ⟨a,b,?_⟩
  intro p hp q hq hx
  let i : S × S := (⟨p,hp⟩,⟨q,hq⟩)
  have hz : p 2 = q 2 := congrArg Prod.snd (hb i hx)
  have he : (p 0,p 1) = (q 0,q 1) := ha i (congrArg Prod.fst (hb i hx))
  simp only [Prod.mk.injEq] at he
  ext j
  fin_cases j <;> simp [he,hz]

private def level (F : Frame) (p q r : Point) :=
  AffineMap.lineMap p q ((F.X r - F.X p)/(F.X q - F.X p))

private theorem level_eq {F : Frame} {p q r w : Point}
    (hpq : F.X p ≠ F.X q) (hw : w ∈ segment ℝ p q) (hx : F.X w = F.X r) :
    w = level F p q r := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t,_,rfl⟩ := hw
  apply congrArg (AffineMap.lineMap p q)
  apply (eq_div_iff (sub_ne_zero.mpr hpq.symm)).mpr
  unfold Frame.X at hx ⊢
  rw [F.line, AffineMap.lineMap_apply_module'] at hx
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hx
  linarith

/-- One good frame for any countable set of spatial corners. -/
theorem countable_frame (hs : S.Countable) : ∃ F : Frame, F.Good S := by
  let := hs.to_subtype
  obtain ⟨a,b,hx⟩ := horizontal hs
  let H : Frame := ⟨a,b,0⟩
  let z (i : S × S × S) := level H i.1.val i.2.1.val i.2.2.val
  obtain ⟨c,hc⟩ := separate (fun i => (z i 1,z i 2))
    (fun i => (i.2.2.val 1,i.2.2.val 2))
  refine ⟨⟨a,b,c⟩,hx,?_⟩
  intro p hp q hq hn r hr w hw he hy
  have heq := level_eq (F := H) (hx.ne hp hq hn) hw (show H.X w = H.X r from he)
  have hz : w 2 = r 2 := by
    rw [heq] at hy ⊢
    exact congrArg Prod.snd (hc (⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩) hy)
  apply (Frame.mk a b c).injective
  ext i
  fin_cases i
  · exact he
  · exact hy
  exact hz

end
end LinkOriented
