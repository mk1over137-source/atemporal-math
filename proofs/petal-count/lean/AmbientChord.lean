/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientStar
import Mathlib.Tactic.Module

/-! # Straightening a pair of horizontal radii

Each inscribed tip has a supporting linear functional attaining its
strict maximum there. Their minimum slack vanishes at every connector,
and on a radius the slack is exactly the distance in the radial parameter
from its outer end. The selected radii therefore move to the two halves
of their chord without affecting any connector or other strand.
-/

namespace PetalAmbient
noncomputable section

private def tangent (i : ℕ) : Plane →ₗ[ℝ] ℝ where
  toFun y := (1 - (i:ℝ)^2) * y.1 + 2*i*y.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

private theorem support (i j : ℕ) :
    tangent i (tip j) = 1 - ((j:ℝ)-i)^2 / weight j := by
  have h := (weight_pos j).ne'
  change (1-(i:ℝ)^2) * ((weight j)⁻¹ * 1) + 2*i*((weight j)⁻¹ * j) = _
  field_simp
  unfold weight
  ring

private theorem strict_support {i j : ℕ} (hne : j ≠ i) : tangent i (tip j) < 1 := by
  have h : (j:ℝ) ≠ i := by exact_mod_cast hne
  rw [support]
  exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (weight_pos j))

private theorem support_le (i j : ℕ) : tangent i (tip j) ≤ 1 := by
  rw [support]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (weight_pos j).le)

private def toward (i j : ℕ) : Space :=
  (0,(1/2:ℝ) • (tip i + tip j))

private theorem tangent_slide (i j k : ℕ) (hne : i ≠ j) :
    Slide (toward i j) (fun x => x.1.1 - tangent k x.2) := by
  have hl : tangent k (toward i j).2 < 1 := by
    simp only [toward,map_smul,map_add,smul_eq_mul]
    by_cases he : i = k
    · subst i
      linarith [strict_support hne.symm, support_le k k]
    · linarith [strict_support he, support_le k j]
  refine Slide.of_slope (by unfold tangent; simp; fun_prop) ?_ hl ?_
  · intro r _ x
    simp [mul_sub]
  · intro x u
    simp [toward]
    ring

private def band (h : ℕ) (x : Space) : ℝ :=
  x.1.1 - |x.1.2 - h*x.1.1|

private theorem band_slide (h i j : ℕ) : Slide (toward i j) (band h) := by
  refine Slide.of_slope (by unfold band; fun_prop) ?_ zero_lt_one ?_
  · intro r hr x
    simp [band,mul_left_comm (h:ℝ) r,← mul_sub,abs_mul,abs_of_nonneg hr]
  · intro x u
    simp [band,toward]

private theorem barriers (h i j : ℕ) (hne : i ≠ j) (S : Finset ℕ) :
    ∃ f, Slide (toward i j) f ∧ (∀ x, f x ≤ band h x) ∧
      (∀ k ∈ S, ∀ x, f x ≤ x.1.1 - tangent k x.2) ∧
      ∀ k : ℕ, ∀ s u : ℝ, 0 ≤ s → u-s ≤ f ((u,u*h),s • tip k) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,band_slide h i j,fun _ => le_rfl,by simp,?_⟩
    intro k s u hs
    simp [band,mul_comm (h:ℝ) u,hs]
  | @insert a S _ ih =>
    obtain ⟨f,hf,b,c,d⟩ := ih
    refine ⟨_,hf.minimum (tangent_slide i j a hne),fun x => (min_le_left _ _).trans (b x),
      ?_,?_⟩
    · intro k hk x
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (c k hk x)
    · intro k s u hs
      refine le_min (d k s u hs) ?_
      simp only [map_smul,smul_eq_mul]
      exact sub_le_sub_left (mul_le_of_le_one_right hs (support_le a k)) u

/-- Plane of a horizontal strand in the affine chart, including the origin. -/
def layer (h : ℕ) : Set Space := {x | 0 ≤ x.1.1 ∧ x.1.2 = x.1.1 * h}

/-- Entire vertical line above a tip. -/
def vertical (k : ℕ) : Set Space := {x | x.2 = x.1.1 • tip k}

private theorem strand_motion (h i j : ℕ) (hne : i ≠ j) (S : Finset ℕ) :
    ∃ H : Motion,
      (∀ k ∈ S, ∀ u s : ℝ, 0 ≤ s → s ≤ u →
        H.map 1 ((u,u*h),s • tip k) =
          ((u,u*h),s • tip k + ((u-s)/2) • (tip i + tip j))) ∧
      (∀ k ∈ S, Set.EqOn (H.map 1) id (vertical k)) ∧
      ∀ k, k ≠ h → Set.EqOn (H.map 1) id (layer k) := by
  obtain ⟨f,hf,b,c,d⟩ := barriers h i j hne S
  obtain ⟨H,e⟩ := ((Slide.zero _).maximum hf).motion
  have fix (x : Space) (l : f x ≤ 0) : H.map 1 x = x := by
    rw [e,max_eq_left l,zero_smul,add_zero]
  refine ⟨H,?_,?_,?_⟩
  · intro k hk u s hs hl
    have he : f ((u,u*h),s • tip k) = u-s := by
      apply le_antisymm _ (d k s u hs)
      apply (c k hk _).trans
      simp [support]
    rw [e,he,max_eq_right (sub_nonneg.mpr hl)]
    simp only [toward,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,smul_smul]
    rw [← div_eq_mul_one_div]
  · intro k hk x hx
    apply fix x
    apply (c k hk _).trans
    change x.2 = _ at hx
    rw [hx,map_smul,support]
    simp
  · intro k hk x hx
    apply fix x
    apply (b x).trans
    unfold band
    rw [hx.2,mul_comm (h:ℝ),← mul_sub,abs_mul,abs_of_nonneg hx.1]
    exact sub_nonpos.mpr (le_mul_of_one_le_right hx.1 (separated hk))

/-- Straighten the two radii into the whole chord, with exact endpoint image. -/
theorem straighten (h i j : ℕ) (hne : i ≠ j) (S : Finset ℕ) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ H : Motion, H.map 1 '' (spoke h i ∪ spoke h j) = chord h i j ∧
      (∀ k ∈ S, Set.EqOn (H.map 1) id (vertical k)) ∧
      ∀ k, k ≠ h → Set.EqOn (H.map 1) id (layer k) := by
  obtain ⟨H,e,fix,other⟩ := strand_motion h i j hne S
  refine ⟨H,?_,fix,other⟩
  ext v
  constructor
  · rintro ⟨_,(⟨u,s,hs,l,rfl⟩|⟨u,s,hs,l,rfl⟩),rfl⟩
    · refine ⟨(u+s)/2,(u-s)/2,by linarith,by linarith,?_⟩
      rw [e i hi u s hs l,show (u+s)/2 + (u-s)/2 = u by ring]
      exact Prod.ext rfl (by dsimp; module)
    · refine ⟨(u-s)/2,(u+s)/2,by linarith,by linarith,?_⟩
      rw [e j hj u s hs l,show (u-s)/2 + (u+s)/2 = u by ring]
      exact Prod.ext rfl (by dsimp; module)
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases le_total b a with l|l
    · have d : a-b ≤ a+b := by linarith
      refine ⟨_,.inl ⟨a+b,a-b,sub_nonneg.mpr l,d,rfl⟩,?_⟩
      rw [e i hi _ _ (sub_nonneg.mpr l) d]
      exact Prod.ext rfl (by dsimp; module)
    · have d : b-a ≤ a+b := by linarith
      refine ⟨_,.inr ⟨a+b,b-a,sub_nonneg.mpr l,d,rfl⟩,?_⟩
      rw [e j hj _ _ (sub_nonneg.mpr l) d]
      exact Prod.ext rfl (by dsimp; module)

end
end PetalAmbient
