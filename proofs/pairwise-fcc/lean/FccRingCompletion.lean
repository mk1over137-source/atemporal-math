module

public import FccGoelHex
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Completing a great hexagon

Align two adjacent vertices by their Gram data, apply Dave Goel's `star_of_hex`,
and normalize the cap shifts by a half turn about the vertical axis.
-/

@[expose] public section

noncomputable section

open Set Submodule

namespace Fcc.Goel

/-- Two consecutive vertices and the four remaining vertices of the ring belong to `S`.
The ambient unit norm hypothesis is supplied separately. -/
def hasHexagon (S : Set E3) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, inner ℝ a b = 1/2 ∧ b - a ∈ S ∧ -a ∈ S ∧ -b ∈ S ∧ a - b ∈ S

/-- Equal two-vector Gram data allow two reflections. The second fixes the first target. -/
private theorem alignPair {a b p q : E3} (ha : ‖a‖ = ‖p‖) (hb : ‖b‖ = ‖q‖)
    (hab : inner ℝ a b = inner ℝ p q) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, A a = p ∧ A b = q := by
  let F := (ℝ ∙ (a - p))ᗮ.reflection
  have hF : F a = p := reflection_sub ha
  let G := (ℝ ∙ (F b - q))ᗮ.reflection
  have hG : G p = p := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, sub_eq_zero]
    calc
      inner ℝ p (F b) = inner ℝ (F a) (F b) := by rw [hF]
      _ = inner ℝ p q := (F.inner_map_map a b).trans hab
  have hG' : G (F b) = q :=
    reflection_sub (v := F b) (w := q) ((F.norm_map b).trans hb)
  refine ⟨F.trans G, ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hF, hG]
  · rw [LinearIsometryEquiv.trans_apply, hG']

/-- Transport all six ring members to the same standard basal hexagon. -/
private theorem alignHexagon {S : Set E3} (hu : ∀ v ∈ S, ‖v‖ = 1) (hh : hasHexagon S) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, pos '' (Hex : Set Z3) ⊆ A '' S := by
  obtain ⟨a, ha, b, hb, hab, hba, hna, hnb, hab'⟩ := hh
  let P : Z3 := (3, 0, 0)
  let Q : Z3 := (0, 3, 0)
  have hp : ‖pos P‖ = 1 := norm_pos_eq_one.mpr (by norm_num [N, P])
  have hq : ‖pos Q‖ = 1 := norm_pos_eq_one.mpr (by norm_num [N, Q])
  have hpq : inner ℝ (pos P) (pos Q) = 1/2 := by norm_num [inner_pos, B, P, Q]
  obtain ⟨A, ha', hb'⟩ := alignPair ((hu a ha).trans hp.symm) ((hu b hb).trans hq.symm)
    (hab.trans hpq.symm)
  refine ⟨A, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  simp only [Finset.mem_coe, Hex, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a, ha, ha'⟩
  · exact ⟨-a, hna, (map_neg A a).trans ((congrArg Neg.neg ha').trans (pos_neg P).symm)⟩
  · exact ⟨b, hb, hb'⟩
  · exact ⟨-b, hnb, (map_neg A b).trans ((congrArg Neg.neg hb').trans (pos_neg Q).symm)⟩
  · refine ⟨a - b, hab', ?_⟩
    rw [map_sub, ha', hb', ← pos_sub]
    rfl
  · refine ⟨b - a, hba, ?_⟩
    rw [map_sub, ha', hb', ← pos_sub]
    rfl

/-- A half turn around the vertical axis fixes the layer index. -/
private def halfTurn : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ (EuclideanSpace.single 2 1 : E3)).reflection

/-- The action of the half turn on lattice triples. -/
private def turnTriple (P : Z3) : Z3 := (-P.1, -P.2.1, P.2.2)

/-- The site map intertwines the two half turns. -/
private theorem halfTurn_pos (P : Z3) : halfTurn (pos P) = pos (turnTriple P) := by
  rw [halfTurn, reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left, turnTriple, two_smul]
  ring

/-- The basal ring is preserved and both shifts reverse together. -/
private theorem halfTurn_star (ε δ : ℤ) :
    halfTurn '' (pos '' (Star ε δ : Set Z3)) = pos '' (Star (-ε) (-δ) : Set Z3) := by
  have hHex : Hex.image turnTriple = Hex := by decide +kernel
  have hCap (s k : ℤ) : (Cap s k).image turnTriple = Cap (-s) k := by
    simp only [Cap, Finset.image_insert, Finset.image_singleton, turnTriple, mul_neg]
  have ht : (Star ε δ).image turnTriple = Star (-ε) (-δ) := by
    simp only [Star, Finset.image_union, hHex, hCap]
  rw [← ht, Finset.coe_image, image_image, image_image]
  exact image_congr fun P _ => halfTurn_pos P

/-- Choose coordinates with positive upper shift, then identify the lower shift. -/
private theorem normalizeStar {S : Set E3} (A : E3 ≃ₗᵢ[ℝ] E3) {ε δ : ℤ}
    (hε : ε ∈ ({1, -1} : Set ℤ)) (hδ : δ ∈ ({1, -1} : Set ℤ))
    (h : A '' S = pos '' (Star ε δ : Set Z3)) :
    ∃ g : E3 ≃ₗᵢ[ℝ] E3, g '' S = starF ∨ g '' S = starH := by
  simp only [mem_insert_iff, mem_singleton_iff] at hε
  rcases hε with rfl | rfl
  · refine ⟨A, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact Or.inr h
    · exact Or.inl h
  · refine ⟨A.trans halfTurn, ?_⟩
    rw [LinearIsometryEquiv.coe_trans, image_comp, h, halfTurn_star, neg_neg]
    simp only [mem_insert_iff, mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact Or.inl rfl
    · rw [neg_neg]
      exact Or.inr rfl

/-- Twelve separated unit vectors containing a great hexagon form an FCC or HCP star. -/
theorem hexCompletes {S : Set E3} (hc : S.ncard = 12) (hu : ∀ v ∈ S, ‖v‖ = 1)
    (hs : S.Pairwise fun a b => 1 ≤ dist a b) (hh : hasHexagon S) :
    ∃ g : E3 ≃ₗᵢ[ℝ] E3, S = g '' starF ∨ S = g '' starH := by
  obtain ⟨A, hA⟩ := alignHexagon hu hh
  have hunit : ∀ v ∈ A '' S, ‖v‖ = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact (A.norm_map v).trans (hu v hv)
  have hsep : (A '' S).Pairwise fun a b => 1 ≤ dist a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    rw [A.dist_map]
    exact hs ha hb (fun h => hne (congrArg A h))
  have hcard : 12 ≤ (A '' S).encard := by
    have hfin := finite_of_ncard_ne_zero (s := S) (by rw [hc]; decide)
    rw [A.injective.encard_image, ← hfin.cast_ncard_eq, hc]
    norm_num
  obtain ⟨_, hε, _, hδ, h⟩ := star_of_hex hunit hsep hA hcard
  obtain ⟨g, hg⟩ := normalizeStar A hε hδ h
  refine ⟨g.symm, ?_⟩
  have hinv : g.symm '' (g '' S) = S := g.toEquiv.symm_image_image S
  rcases hg with hF | hH
  · exact Or.inl (by rw [← hF, hinv])
  · exact Or.inr (by rw [← hH, hinv])

end Fcc.Goel
