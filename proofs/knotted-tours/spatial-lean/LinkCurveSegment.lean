/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedSplit

/-! # Straight images of segments

A continuous injection carrying an entire side into its chord also
carries each half into its own chord. No affine time change is required.
-/

open PlaneNull LinkParity

namespace LinkOriented

noncomputable section

/-- Join the two image endpoints by a straight side. -/
def chord (f : Point ↪ Point) (e : Side) : Side :=
  ⟨f e.p, f e.q, f.injective.ne e.ne⟩

/-- The image of a side lies in its chord. -/
def Straight (f : Point ↪ Point) (e : Side) : Prop :=
  Set.MapsTo f e.image (chord f e).image

variable {p q m : Point} {f : Point ↪ Point} {e : Side}

private theorem radial_inj (hn : p ≠ q) :
    Set.InjOn (dist p) (segment ℝ p q) := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ eq
  rw [dist_left_lineMap,dist_left_lineMap,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg hu.1] at eq
  rw [mul_right_cancel₀ (dist_pos.mpr hn).ne' eq]

private theorem radial_hit {u v : Point} {g : Point → Point}
    (hg : Continuous g) (hr : dist p u ≤ dist p (g v)) (hp : g q = p) :
    ∃ x ∈ segment ℝ q v, dist p (g x) = dist p u := by
  apply (convex_segment (𝕜 := ℝ) q v).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    (continuous_const.dist hg).continuousOn
  exact ⟨by simp [hp],hr⟩

theorem Straight.image (h : Straight f e) (hc : Continuous f) :
    f '' e.image = (chord f e).image := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr h) fun x hx => ?_
  have hx' : dist (f e.p) x ≤ dist (f e.p) (f e.q) := by
    rw [dist_comm]
    exact segment_subset_closedBall_left _ _ hx
  obtain ⟨y,hy,he⟩ := radial_hit hc hx' (rfl : f e.p = f e.p)
  exact ⟨y,hy,radial_inj (f.injective.ne e.ne) (h hy) hx he⟩

private theorem straight_left (hn : p ≠ q) (hc : Continuous f)
    (h : Set.MapsTo f (segment ℝ p q) (segment ℝ (f p) (f q)))
    (hm : m ∈ segment ℝ p q) :
    Set.MapsTo f (segment ℝ p m) (segment ℝ (f p) (f m)) := by
  intro x hx
  have cv := convex_segment (𝕜 := ℝ) p q
  have hl := left_mem_segment ℝ p q
  have hu := cv.segment_subset hl hm hx
  have inj := radial_inj (f.injective.ne hn)
  have hd : dist (f p) (f x) ≤ dist (f p) (f m) := by
    by_contra! hlt
    obtain ⟨y,hy,he⟩ := radial_hit hc hlt.le (rfl : f p = f p)
    have ey := f.injective (inj (h (cv.segment_subset hl hu hy)) (h hm) he)
    rw [ey] at hy
    have hz := dist_add_dist_of_mem_segment hx
    have hw := dist_add_dist_of_mem_segment hy
    rw [dist_comm m x] at hw
    have : x = m := dist_eq_zero.mp (by linarith)
    exact hlt.ne (by rw [this])
  obtain ⟨z,hz,he⟩ := radial_hit continuous_id hd (rfl : id (f p) = f p)
  have hsub := (convex_segment (𝕜 := ℝ) (f p) (f q)).segment_subset
    (left_mem_segment ℝ _ _) (h hm)
  exact inj (hsub hz) (h hu) he ▸ hz

/-- The two halves, in the order of the Boolean sum. -/
def half (e : Side) : Bool → Side
  | true => ⟨e.p,midpoint ℝ e.p e.q, fun eq => e.ne ((midpoint_eq_left_iff ℝ).mp eq.symm)⟩
  | false => ⟨midpoint ℝ e.p e.q,e.q, fun eq => e.ne ((midpoint_eq_right_iff ℝ).mp eq)⟩

theorem Straight.half_image (h : Straight f e) (hc : Continuous f) (b : Bool) :
    Straight f (half e b) := by
  cases b
  · change Set.MapsTo f (segment ℝ (midpoint ℝ e.p e.q) e.q)
      (segment ℝ (f (midpoint ℝ e.p e.q)) (f e.q))
    rw [segment_symm,segment_symm ℝ _ (f e.q)]
    apply straight_left e.ne.symm hc
    · rw [segment_symm,segment_symm ℝ _ (f e.p)]
      exact h
    rw [segment_symm]
    exact midpoint_mem_segment _ _
  exact straight_left e.ne hc h (midpoint_mem_segment _ _)

theorem half_subset (e : Side) (b : Bool) : (half e b).image ⊆ e.image := by
  have hc := convex_segment (𝕜 := ℝ) e.p e.q
  have hm := midpoint_mem_segment (𝕜 := ℝ) e.p e.q
  cases b
  · exact hc.segment_subset hm (right_mem_segment ℝ _ _)
  exact hc.segment_subset (left_mem_segment ℝ _ _) hm

theorem half_length (e : Side) (b : Bool) :
    dist (half e b).p (half e b).q = dist e.p e.q / 2 := by
  cases b
  · change dist (midpoint ℝ e.p e.q) e.q = _
    rw [dist_midpoint_right,Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    ring
  change dist e.p (midpoint ℝ e.p e.q) = _
  rw [dist_left_midpoint,Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  ring

end
end LinkOriented
