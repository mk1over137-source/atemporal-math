/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientStar

/-! # Opening a page tip into a vertical segment

In page i let s be its radial coordinate and u the affine scale. Subtract
the midpoint height times min(u,2s). On u ≤ 2s the height on either
edge is then ±u times the half separation. The slide raises u to max(u,s),
leaving it alone for u ≥ 2s. Restore the midpoint at the new scale.
-/
namespace PetalAmbient
noncomputable section

private def liftZ : Space := ((0,1),0)
private def liftU : Space := ((1,0),0)

private def recenter (i : ℕ) (m : ℝ) (v : Space) : ℝ :=
  min v.1.1 (2 * gate i v.2) * m

private def widen (i : ℕ) (d : ℝ) (v : Space) : ℝ :=
  max 0 (min (gate i v.2 - |v.1.2|/d) (gate i v.2 - v.1.1/2))

private theorem recenter_slide (i : ℕ) (m : ℝ) : Slide liftZ (recenter i m) := by
  have hc := gate_cont i
  apply Slide.of_slope _ _ zero_lt_one
  · intro x u
    simp [recenter,liftZ]
  · unfold recenter
    fun_prop
  · intro r hr v
    simp only [recenter,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,gate_hom i r hr]
    rw [mul_left_comm 2, ← mul_min_of_nonneg _ _ hr,mul_assoc]

private theorem widen_slide (i : ℕ) (d : ℝ) : Slide liftU (widen i d) := by
  have hc := gate_cont i
  apply (Slide.zero liftU).maximum
  apply Slide.minimum
  · refine Slide.of_slope (by fun_prop) ?_ zero_lt_one ?_
    · intro r hr v
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,gate_hom i r hr,abs_mul,
        abs_of_nonneg hr,mul_sub,mul_div_assoc]
    · intro x u
      simp [liftU]
  · refine Slide.of_slope (by fun_prop) ?_ (show (1:ℝ)/2 < 1 by norm_num) ?_
    · intro r hr v
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,gate_hom i r hr,mul_sub,mul_div_assoc]
    · intro x u
      simp [liftU]
      ring

private def openPage (i : ℕ) (m d : ℝ) (x : Space) : Space :=
  let z := x.1.2 - recenter i m x
  let u := x.1.1 + widen i d ((x.1.1,z),x.2)
  ((u, z + recenter i m ((u,z),x.2)),x.2)

private theorem page_motion (i : ℕ) (m d : ℝ) :
    ∃ H : Motion, ∀ v, H.map 1 v = openPage i m d v := by
  obtain ⟨A,hA⟩ := (recenter_slide i (-m)).motion
  obtain ⟨B,hB⟩ := (widen_slide i d).motion
  obtain ⟨C,hC⟩ := (recenter_slide i m).motion
  refine ⟨(A.follow B).follow C,fun v => ?_⟩
  change C.map 1 (B.map 1 (A.map 1 v)) = _
  rw [hA,hB,hC]
  obtain ⟨⟨u,z⟩,y⟩ := v
  simp [openPage,liftZ,liftU,recenter,sub_eq_add_neg]

private theorem open_off (i : ℕ) (m d : ℝ) (u z : ℝ) (v : Plane)
    (hu : 0 ≤ u) (hv : gate i v = 0) :
    openPage i m d ((u,z),v) = ((u,z),v) := by
  have hn : min (0 - |z|/d) (0-u/2) ≤ 0 :=
    (min_le_right _ _).trans (sub_nonpos.mpr (div_nonneg hu (by norm_num)))
  simp only [openPage,recenter,widen,hv,mul_zero,min_eq_right hu,zero_mul,
    sub_zero,max_eq_left hn,add_zero]

private theorem width (i h : ℕ) (m d u s : ℝ) (hd : 0 < d)
    (he : |(h:ℝ)-m| = d) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    widen i d ((u,u*h - min u (2*s)*m),s • tip i) = max 0 (s-u) := by
  unfold widen
  dsimp
  rw [gate_hom i s hs,gate_tip,mul_one]
  by_cases l : 2*s ≤ u
  · rw [max_eq_left (show s-u ≤ 0 by linarith)]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [min_eq_left (le_of_not_ge l),← mul_sub,abs_mul,he,abs_of_nonneg hu,
    mul_div_cancel_right₀ _ hd.ne',min_eq_left (by linarith)]

private theorem open_on (i h : ℕ) (m d u s : ℝ) (hd : 0 < d)
    (he : |(h:ℝ)-m| = d) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    openPage i m d ((u,u*h),s • tip i) =
      ((max u s,u*h + (max u s-u)*m),s • tip i) := by
  have g : gate i (s • tip i) = s := by rw [gate_hom i s hs,gate_tip,mul_one]
  simp only [openPage,recenter,g,width i h m d u s hd he hu hs]
  rcases le_total s u with l|l
  · rw [max_eq_left l, max_eq_left (sub_nonpos.mpr l)]
    simp
  rw [max_eq_right l,max_eq_right (sub_nonneg.mpr l),add_sub_cancel,
    min_eq_left (by linarith : u ≤ 2*s),min_eq_left (by linarith : s ≤ 2*s)]
  congr 2
  ring

private theorem open_edge (i h k : ℕ) (d : ℝ) (hd : 0 < d)
    (he : |(h:ℝ)-mid h k| = d) :
    openPage i (mid h k) d '' edge h i = spoke h i ∪ halfLink h k i := by
  rw [edge_tip]
  ext v
  constructor
  · rintro ⟨_,⟨u,s,hu,hs,rfl⟩,rfl⟩
    rw [open_on i h _ _ _ _ hd he hu hs]
    rcases le_total s u with l|l
    · rw [max_eq_left l,sub_self,zero_mul,add_zero]
      exact .inl ⟨u,s,hs,l,rfl⟩
    rw [max_eq_right l]
    exact .inr ⟨s,u,hu,l,rfl⟩
  · rintro (⟨u,s,hs,l,rfl⟩|⟨u,s,hs,l,rfl⟩)
    · refine ⟨_,⟨u,s,hs.trans l,hs,rfl⟩,?_⟩
      rw [open_on i h _ _ _ _ hd he (hs.trans l) hs, max_eq_left l, sub_self,zero_mul,add_zero]
    · refine ⟨_,⟨s,u,hs,hs.trans l,rfl⟩,?_⟩
      rw [open_on i h _ _ _ _ hd he hs (hs.trans l),max_eq_right l]

/-- Position of the other pages in affine coordinates. -/
def sheet (j : ℕ) : Set Space :=
  {v | 0 ≤ v.1.1 ∧ ∃ s : ℝ, 0 ≤ s ∧ v.2 = s • tip j}

theorem closed_subset (h k j : ℕ) : edge h j ∪ edge k j ⊆ sheet j := by
  rw [edge_tip,edge_tip]
  rintro _ (⟨u,s,hu,hs,rfl⟩|⟨u,s,hu,hs,rfl⟩) <;> exact ⟨hu,s,hs,rfl⟩

theorem opened_subset (h k j : ℕ) : (spoke h j ∪ spoke k j) ∪ link h k j ⊆ sheet j := by
  rintro _ ((⟨u,s,hs,l,rfl⟩|⟨u,s,hs,l,rfl⟩)|(⟨u,s,hs,l,rfl⟩|⟨u,s,hs,l,rfl⟩))
  · exact ⟨hs.trans l,s,hs,rfl⟩
  · exact ⟨hs.trans l,s,hs,rfl⟩
  · exact ⟨hs.trans l,u,hs.trans l,rfl⟩
  · exact ⟨hs.trans l,u,hs.trans l,rfl⟩

/-- Open one marked tip to a vertical connector, fixing the other pages. -/
theorem open_page (i h k : ℕ) (hne : h ≠ k) :
    ∃ H : Motion, H.map 1 '' (edge h i ∪ edge k i) =
      (spoke h i ∪ spoke k i) ∪ link h k i ∧
      ∀ j, j ≠ i → Set.EqOn (H.map 1) id (sheet j) := by
  let d := |(h:ℝ)-mid h k|
  have hd : 0 < d := by
    apply abs_pos.mpr
    have h' : (h:ℝ) ≠ k := by exact_mod_cast hne
    unfold mid
    exact sub_ne_zero.mpr (fun e => h' (by linarith))
  have hm : mid k h = mid h k := by unfold mid; rw [add_comm]
  have he : |(k:ℝ)-mid k h| = d := by
    rw [show (k:ℝ)-mid k h = -(h-mid h k) by unfold mid; ring,abs_neg]
  obtain ⟨H,e⟩ := page_motion i (mid h k) d
  refine ⟨H,?_,?_⟩
  · have h₂ := open_edge i k h d hd he
    rw [hm] at h₂
    rw [funext e,Set.image_union, open_edge i h k d hd rfl,h₂,link]
    exact Set.union_union_union_comm _ _ _ _
  · rintro j hj ⟨⟨u,z⟩,v⟩ ⟨hu,s,hs,hv⟩
    rw [e]
    apply open_off _ _ _ _ _ _ hu
    change v = _ at hv
    rw [hv,gate_hom i s hs,gate_off hj,mul_zero]

end
end PetalAmbient
