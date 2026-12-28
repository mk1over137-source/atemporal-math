-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted on 27 December 2026 from the four-neighbours file GeometricReduction.lean.
-- Original statement by @nlhoahiep, geometric reduction by @drdedge
-- (https://github.com/lefttosolve2/open-math-agents/pull/355617),
-- adapted by @bigdog69-lab. Here H1 and H2 use Goel's E3, and the marked
-- star construction gives a gap for all pairs before the local classification.
import FccGoelLayer

/-! From two spherical estimates and a local classification to the stars
of an arbitrary packing with twelve neighbours at each site. -/

namespace Fcc.Goel

/-- H1. At least four other vectors have squared distance at most 7/4 from the mark. -/
def shellCountNear : Prop :=
  ∀ (e : E3) (u : Fin 11 → E3), inner ℝ e e = 1 →
    (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) →
    (∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1) →
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1 ≤ 8 * inner ℝ (u (I j)) e

/-- H2. Open unit balls cover the annulus with squared radii in (1, 7/4]. -/
def shellCoverNear : Prop :=
  ∀ (e : E3) (u : Fin 11 → E3), inner ℝ e e = 1 →
    (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) →
    (∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1) →
    ∀ y : E3, 1 < inner ℝ y y → 4 * inner ℝ y y ≤ 7 →
      inner ℝ y y < 2 * inner ℝ y e ∨ ∃ i, inner ℝ y y < 2 * inner ℝ y (u i)

/-- Local classification of twelve unit vectors with the strict gap and four contacts each. -/
def shellClass : Prop :=
  ∀ S : Set E3, S.ncard = 12 → (∀ x ∈ S, ‖x‖ = 1) →
    S.Pairwise (fun x y => inner ℝ x y = 1/2 ∨ inner ℝ x y < 1/8) →
    (∀ x ∈ S, ∃ u : Fin 4 → E3, Function.Injective u ∧
      ∀ i, u i ∈ S ∧ inner ℝ (u i) x = 1/2) →
    ∃ g : E3 ≃ₗᵢ[ℝ] E3, S = g '' starF ∨ S = g '' starH

/-- Translating relative vectors back to their sites preserves the size of the star. -/
private theorem starCount {X : Set E3} {x : E3} (hc : {y ∈ X | dist x y = 1}.ncard = 12) :
    (starOf X x).ncard = 12 := by
  have he : (fun v => x + v) '' starOf X x = {y ∈ X | dist x y = 1} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.1, by rw [dist_self_add_right, hv.2]⟩
    rintro ⟨hy, hd⟩
    refine ⟨y - x, ⟨by rwa [add_sub_cancel], ?_⟩, add_sub_cancel x y⟩
    rwa [← dist_eq_norm, dist_comm]
  rw [← he, Set.ncard_image_of_injective _ (fun _ _ h => add_left_cancel h)] at hc
  exact hc

/-- Mark one contact and select the other eleven without repetition. -/
private theorem markedShell {X : Set E3} {x e : E3} (hc : (starOf X x).ncard = 12)
    (hb : (starOf X x).Pairwise (fun v w => 2 * inner ℝ v w ≤ 1)) (he : e ∈ starOf X x) :
    ∃ u : Fin 11 → E3, Function.Injective u ∧ (∀ i, u i ∈ starOf X x \ {e}) ∧
      (∀ i, inner ℝ (u i) (u i) = 1 ∧ 2 * inner ℝ (u i) e ≤ 1) ∧
      ∀ i j, i ≠ j → 2 * inner ℝ (u i) (u j) ≤ 1 := by
  have hn := (starOf X x \ {e}).ncard_le_encard
  rw [Set.ncard_sdiff_singleton_of_mem he, hc] at hn
  obtain ⟨u, hu, hi⟩ := (Set.le_encard_iff_exists_fin_injective (starOf X x \ {e}) 11).mp hn
  refine ⟨u, hi, hu, fun i => ⟨?_, hb (hu i).1 he (hu i).2⟩,
    fun i j hij => hb (hu i).1 (hu j).1 (hi.ne hij)⟩
  rw [real_inner_self_eq_norm_sq, (hu i).1.2, one_pow]

/-- A site beyond the unit shell is at least unit distance from each site on it. -/
private theorem outsideShell {X : Set E3} {x y w : E3}
    (hs : X.Pairwise (fun a b => 1 ≤ dist a b)) (hy : y ∈ X)
    (hd : 1 < dist x y) (hw : w ∈ starOf X x) :
    2 * inner ℝ (y - x) w ≤ inner ℝ (y - x) (y - x) := by
  have hne : y ≠ x + w := by
    rintro rfl
    rw [dist_self_add_right, hw.2] at hd
    exact lt_irrefl _ hd
  have h := norm_sub_sq_real (y - x) w
  rw [← sub_add_eq_sub_sub, ← dist_eq_norm y (x + w), hw.2] at h
  rw [real_inner_self_eq_norm_sq]
  linarith only [h, pow_le_pow_left₀ zero_le_one (hs hy hw.1 hne) 2]

/-- Apply the annulus cover at the first site of each pair, including the outer sphere. -/
theorem packingGap (hv : shellCoverNear) {X : Set E3}
    (hs : X.Pairwise (fun x y => 1 ≤ dist x y))
    (hc : ∀ x ∈ X, {y ∈ X | dist x y = 1}.ncard = 12) :
    X.Pairwise (fun x y => dist x y = 1 ∨ 7 < 4 * dist x y ^ 2) := by
  intro x hx y hy hne
  rcases (hs hx hy hne).eq_or_lt with hd | hd
  · exact Or.inl hd.symm
  right
  by_contra! hle
  have hn := starCount (hc x hx)
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (s := starOf X x) (by rw [hn]; decide)
  have hb : (starOf X x).Pairwise (fun v w => 2 * inner ℝ v w ≤ 1) := by
    intro v hv' w hw hne'
    linarith only [inner_le_half hv'.2 hw.2 (starOf_separated hs x hv' hw hne')]
  obtain ⟨u, _, hu, ha, hp⟩ := markedShell hn hb he
  have hsq : inner ℝ (y - x) (y - x) = dist x y ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
  have hcov := hv e u (by rw [real_inner_self_eq_norm_sq, he.2, one_pow]) ha hp (y - x)
    (by rw [hsq]; nlinarith only [hd]) (by rwa [hsq])
  rcases hcov with h | ⟨i, h⟩
  · exact (outsideShell hs hy hd he).not_gt h
  exact (outsideShell hs hy hd (hu i).1).not_gt h

/-- The site gap gives the strict inner-product alternative on every translated star. -/
private theorem starInnerGap {X : Set E3}
    (hg : X.Pairwise (fun x y => dist x y = 1 ∨ 7 < 4 * dist x y ^ 2)) (x : E3) :
    (starOf X x).Pairwise (fun v w => inner ℝ v w = 1/2 ∨ inner ℝ v w < 1/8) := by
  intro v hv w hw hne
  have h : dist (x + v) (x + w) = 1 ∨ 7 < 4 * dist (x + v) (x + w) ^ 2 :=
    hg hv.1 hw.1 (fun h => hne (add_left_cancel h))
  rw [dist_add_left] at h
  have ht := norm_sub_sq_real v w
  rw [← dist_eq_norm, hv.2, hw.2] at ht
  rcases h with hd | hd
  · rw [hd] at ht
    exact Or.inl (by linarith only [ht])
  exact Or.inr (by linarith only [ht, hd])

/-- The four near neighbours supplied by H1 must be contacts by the strict gap. -/
theorem halesOfGap (hm : shellCountNear) (hf : shellClass) {X : Set E3}
    (hg : X.Pairwise (fun x y => dist x y = 1 ∨ 7 < 4 * dist x y ^ 2))
    (hc : ∀ x ∈ X, {y ∈ X | dist x y = 1}.ncard = 12) :
    ∀ x ∈ X, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf X x = g '' starF ∨ starOf X x = g '' starH := by
  intro x hx
  have hn := starCount (hc x hx)
  have hgap := starInnerGap hg x
  refine hf _ hn (fun _ h => starOf_norm h) hgap ?_
  intro e he
  have hb : (starOf X x).Pairwise (fun v w => 2 * inner ℝ v w ≤ 1) := by
    intro v hv w hw hne
    rcases hgap hv hw hne with h | h <;> linarith only [h]
  obtain ⟨u, hi, hu, ha, hp⟩ := markedShell hn hb he
  obtain ⟨I, hI, hclose⟩ := hm e u (by rw [real_inner_self_eq_norm_sq, he.2, one_pow]) ha hp
  refine ⟨u ∘ I, hi.comp hI, fun j => ⟨(hu (I j)).1, ?_⟩⟩
  exact (hgap (hu (I j)).1 he (hu (I j)).2).resolve_right (by linarith only [hclose j])

/-- The two spherical estimates and local shell classification imply Hales's conclusion. -/
theorem halesOfShell (hm : shellCountNear) (hv : shellCoverNear) (hf : shellClass) : Hales12 := by
  intro X _ hs hc
  exact halesOfGap hm hf (packingGap hv hs hc) hc

end Fcc.Goel
