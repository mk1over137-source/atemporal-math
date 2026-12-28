module

public import FccWeight
public import Mathlib.Analysis.Convex.Combination

/-! The same diagonal test proves affine independence and agreement on overlaps.
Neither argument requires that an intersection have positive volume. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- All distinct vertex pairs attain the lower squared-distance bound. -/
def tightFace (h : Point → ℝ) (S : Finset Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → reducedDist h x y = 0

private theorem diagonalTerm (h c : Point → ℝ) (x : Point) (hx : 0 ≤ h x) :
    c x * (c x * reducedDist h x x) ≤ 0 := by
  rw [← mul_assoc, ← sq]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  rw [reducedDist, dist_self]
  linarith

/-- Every tight face has affinely independent vertices. -/
theorem tightIndependent (h : Point → ℝ) (S : Finset Point)
    (hn : ∀ x ∈ S, 0 ≤ h x) (ht : tightFace h S) :
    AffineIndependent ℝ (fun x : S => x.val) := by
  rw [affineIndependent_iff]
  intro I w hw hm i hi
  let c (x : Point) := if hx : x ∈ S then w ⟨x, hx⟩ else 0
  let J : Finset Point := I.image Subtype.val
  have hc (x : S) : c x = w x := by simp [c, x.property]
  have hj (x : Point) (hx : x ∈ J) : x ∈ S := by
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact z.property
  have hs : ∑ x ∈ J, c x = 0 := by
    rw [sum_image (Function.Injective.injOn Subtype.val_injective)]
    simpa only [hc] using hw
  have hm' : ∑ x ∈ J, c x • x = 0 := by
    rw [sum_image (Function.Injective.injOn Subtype.val_injective)]
    simpa only [hc] using hm
  rw [← hc i]
  refine reducedUnique h c J hs hm' ?_ i.val (mem_image_of_mem _ hi)
  intro y hy x hx
  rcases eq_or_ne x y with rfl | hxy
  · exact diagonalTerm h c x (hn x (hj x hx))
  rw [ht x (hj x hx) y (hj y hy) hxy, mul_zero, mul_zero]

private theorem signTerm {h c : Point → ℝ} {S T : Finset Point}
    (hs : tightFace h S) (ht : tightFace h T)
    (hp : ∀ x, 0 < c x → x ∈ S) (hm : ∀ x, c x < 0 → x ∈ T)
    {x y : Point} (hne : x ≠ y) (hd : 0 ≤ reducedDist h x y) :
    c y * (c x * reducedDist h x y) ≤ 0 := by
  rw [← mul_assoc]
  rcases le_or_gt (c y * c x) 0 with hle | hgt
  · exact mul_nonpos_of_nonpos_of_nonneg hle hd
  rcases mul_pos_iff.mp hgt with ⟨hy, hx⟩ | ⟨hy, hx⟩
  · rw [hs x (hp x hx) y (hp y hy) hne, mul_zero]
  · rw [ht x (hm x hx) y (hm y hy) hne, mul_zero]

private theorem paddedWeights {S U : Finset Point} {z : Point}
    (h : z ∈ convexHull ℝ (S : Set Point)) (hu : S ⊆ U) :
    ∃ a : Point → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, x ∉ S → a x = 0) ∧
      ∑ x ∈ U, a x = 1 ∧ ∑ x ∈ U, a x • x = z := by
  obtain ⟨w, hp, hsum, hm⟩ := mem_convexHull'.mp h
  let a (x : Point) := if x ∈ S then w x else 0
  have hout (x : Point) (hx : x ∉ S) : a x = 0 := ite_eq_right hx
  refine ⟨a, ?_, hout, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · simpa only [a, ite_eq_left hx] using hp x hx
    exact (hout x hx).ge
  · rw [← sum_subset hu (fun x _ hx => hout x hx)]
    exact (sum_congr rfl (fun x hx => ite_eq_left hx)).trans hsum
  · rw [← sum_subset hu (fun x _ hx => by rw [hout x hx, zero_smul])]
    exact (sum_congr rfl (fun x hx => by rw [show a x = w x from ite_eq_left hx])).trans hm

/-- The intersection of convex hulls is carried by common vertices, even when
one face includes an auxiliary centre of weight zero. -/
theorem tightOverlap {h : Point → ℝ} {S T : Finset Point} {z : Point}
    (hn : ∀ x ∈ S ∪ T, 0 ≤ h x)
    (hd : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, x ≠ y → 0 ≤ reducedDist h x y)
    (hs : tightFace h S) (ht : tightFace h T)
    (hz : z ∈ convexHull ℝ (S : Set Point)) (hz' : z ∈ convexHull ℝ (T : Set Point)) :
    z ∈ convexHull ℝ ((S ∩ T : Finset Point) : Set Point) := by
  let U := S ∪ T
  obtain ⟨a, ha, oa, sa, ma⟩ := paddedWeights hz (subset_union_left (s₂ := T))
  obtain ⟨b, hb, ob, sb, mb⟩ := paddedWeights hz' (subset_union_right (s₁ := S))
  let c := fun x => a x - b x
  have sc : ∑ x ∈ U, c x = 0 := by rw [sum_sub_distrib, sa, sb, sub_self]
  have mc : ∑ x ∈ U, c x • x = 0 := by
    simp only [c, U, sub_smul, sum_sub_distrib, ma, mb, sub_self]
  have hp (x : Point) (hx : 0 < c x) : x ∈ S := by
    by_contra he
    exact (not_lt_of_ge ((oa x he).le.trans (hb x))) (sub_pos.mp hx)
  have hm (x : Point) (hx : c x < 0) : x ∈ T := by
    by_contra he
    exact (not_lt_of_ge ((ob x he).le.trans (ha x))) (sub_neg.mp hx)
  have eq : ∀ x ∈ U, c x = 0 := by
    refine reducedUnique h c U sc mc ?_
    intro y hy x hx
    rcases eq_or_ne x y with rfl | hxy
    · exact diagonalTerm h c x (hn x hx)
    exact signTerm hs ht hp hm hxy (hd x hx y hy hxy)
  have ho (x : Point) (hx : x ∈ U) (he : x ∉ S ∩ T) : a x = 0 := by
    by_cases hx' : x ∈ S
    · exact (sub_eq_zero.mp (eq x hx)).trans (ob x (fun h' => he (mem_inter.mpr ⟨hx', h'⟩)))
    exact oa x hx'
  have hu : S ∩ T ⊆ U := inter_subset_left.trans subset_union_left
  exact mem_convexHull'.mpr ⟨a, fun x _ => ha x, (sum_subset hu ho).trans sa,
    (sum_subset hu (fun x hx he => by rw [ho x hx he, zero_smul])).trans ma⟩

end Fcc
