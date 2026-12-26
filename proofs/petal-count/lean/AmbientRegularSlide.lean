/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientRegularCut

/-! # Moving a vertical connector together with its two incident chords

A height band selects one of two horizontal levels. At these levels use
tangent distances to interpolate along their chords. Between levels use
the separating cut to move just the chosen vertical connector. -/

namespace PetalAmbient.CyclicTips
noncomputable section

private def band (h : ℕ) (z : Space) : ℝ :=
  z.1.1 - |z.1.2 - h*z.1.1|

private theorem band_slide (a b : ℝ) (h : ℕ) : Slide (shift a b) (band h) := by
  refine Slide.of_slope (by unfold band; fun_prop) ?_ zero_lt_one ?_
  · intro r hr z
    simp [band,mul_left_comm (h:ℝ) r,← mul_sub,abs_mul,abs_of_nonneg hr]
  · intro z u
    simp [band,shift]

private theorem band_le (x y : ℝ) (i j h : ℕ) (s t : ℝ) :
    band h (s • node x i + t • node y j) ≤ s+t := by
  simp only [band, node, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
  exact sub_le_self _ (abs_nonneg _)

private theorem band_on (x y : ℝ) (h : ℕ) (s t : ℝ) :
    band h (s • node x h + t • node y h) = s+t := by
  simp [band,node,mul_comm (h:ℝ),add_mul]

private theorem band_off (x y : ℝ) {h i : ℕ} (hi : i ≠ h)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    band h (s • node x i + t • node y i) ≤ 0 := by
  simp only [band, node, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
  rw [← add_mul,mul_comm (h:ℝ),← mul_sub,abs_mul,abs_of_nonneg (add_nonneg hs ht)]
  exact sub_nonpos.mpr (le_mul_of_one_le_right (add_nonneg hs ht) (separated hi))

/-- Values required of the slide on the connector and chord cones. -/
private structure Controls (a : ℝ) (S : Finset ℝ) (h k : ℕ) (f : Space → ℝ) : Prop where
  move : ∀ i j, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s • node a i + t • node a j) = s+t
  incident : ∀ x ∈ S, ∀ i, i = h ∨ i = k → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    f (s • node a i + t • node x i) = s
  vertical : ∀ x ∈ S, ∀ i j, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    f (s • node x i + t • node x j) = 0
  horizontal : ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ≠ h → i ≠ k → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    f (s • node x i + t • node y i) = 0

private theorem controlled (a b : ℝ) (S : Finset ℝ) (h k : ℕ)
    (hp : ∀ x ∈ S, 0 < (x-a)*(x-b)) :
    ∃ f, Slide (shift a b) f ∧ Controls a S h k f := by
  have hn (x : ℝ) (hx : x ∈ S) : a ≠ x ∧ b ≠ x := by
    have p := hp x hx
    constructor <;> intro e <;> rw [e] at p <;> simp at p
  obtain ⟨f,hf,fi,fv,_⟩ := tangent_min a b S hn
  obtain ⟨g,hg,gm,gi,gf⟩ := separating_cut a b S hp
  have hb := (band_slide a b h).maximum (band_slide a b k)
  refine ⟨_, (Slide.zero _).maximum (hg.maximum (hf.minimum hb)), ?_, ?_, ?_, ?_⟩
  · intro i j s t hs ht
    rw [gm, max_eq_left ((min_le_right _ _).trans
      (max_le (band_le _ _ _ _ _ _ _) (band_le _ _ _ _ _ _ _))),
      max_eq_right (add_nonneg hs ht)]
  · intro x hx i hi s t hs ht
    have hl : s ≤ max (band h (s • node a i + t • node x i))
        (band k (s • node a i + t • node x i)) := by
      rcases hi with rfl|rfl
      · rw [band_on]; exact le_max_of_le_left (le_add_of_nonneg_right ht)
      · rw [band_on]; exact le_max_of_le_right (le_add_of_nonneg_right ht)
    rw [fi x hx i i s t ht, min_eq_left hl, max_eq_right (gi x hx i i s t ht), max_eq_right hs]
  · intro x hx i j s t hs ht
    exact max_eq_left (max_le (gf x hx x hx i j s t hs ht)
      ((min_le_left _ _).trans (fv x hx i j s t)))
  · intro x hx y hy i hi hk s t hs ht
    exact max_eq_left (max_le (gf x hx y hy i i s t hs ht) ((min_le_right _ _).trans
      (max_le (band_off _ _ hi hs ht) (band_off _ _ hk hs ht))))

/-- Homogeneous cone over a segment in the affine chart. -/
def side (A B : Space) : Set Space :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • A + t • B}

theorem side_swap (A B : Space) : side A B = side B A := by
  ext z
  constructor <;> rintro ⟨s,t,hs,ht,rfl⟩ <;> exact ⟨t,s,ht,hs,add_comm _ _⟩

private theorem side_image {F : Space → Space} {A B C D : Space}
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F (s • A + t • B) = s • C + t • D) :
    F '' side A B = side C D := by
  ext z
  constructor
  · rintro ⟨_,⟨s,t,hs,ht,rfl⟩,rfl⟩
    exact ⟨s,t,hs,ht,h s t hs ht⟩
  · rintro ⟨s,t,hs,ht,rfl⟩
    exact ⟨_,⟨s,t,hs,ht,rfl⟩,h s t hs ht⟩

/-- Sliding a connector carries both incident chords to straight chords and
fixes every other connector and every chord on a different height. -/
theorem connector_motion (a b : ℝ) (S : Finset ℝ) (h k : ℕ)
    (hp : ∀ x ∈ S, 0 < (x-a)*(x-b)) :
    ∃ H : Motion,
      (∀ i j, H.map 1 '' side (node a i) (node a j) = side (node b i) (node b j)) ∧
      (∀ x ∈ S, ∀ i, i = h ∨ i = k →
        H.map 1 '' side (node a i) (node x i) = side (node b i) (node x i)) ∧
      (∀ x ∈ S, ∀ i j,
        H.map 1 '' side (node x i) (node x j) = side (node x i) (node x j)) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ≠ h → i ≠ k →
        H.map 1 '' side (node x i) (node y i) = side (node x i) (node y i) := by
  obtain ⟨f,hf,hc⟩ := controlled a b S h k hp
  obtain ⟨H,e⟩ := hf.motion
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply side_image
    intro s t hs ht
    rw [e,hc.move i j s t hs ht,add_smul,add_add_add_comm,←smul_add,←smul_add,
      node_shift,node_shift]
  · intro x hx i hi
    apply side_image
    intro s t hs ht
    rw [e,hc.incident x hx i hi s t hs ht,add_right_comm,←smul_add,node_shift]
  · intro x hx i j
    apply side_image
    intro s t hs ht
    rw [e,hc.vertical x hx i j s t hs ht,zero_smul,add_zero]
  · intro x hx y hy i hi hk
    apply side_image
    intro s t hs ht
    rw [e,hc.horizontal x hx y hy i hi hk s t hs ht,zero_smul,add_zero]

end
end PetalAmbient.CyclicTips
