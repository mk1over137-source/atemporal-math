/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientRegularSlide

/-! # Arbitrary increasing real labels on the projection circle

Update one label at a time in decreasing order of index, first passing from
the original labels to the pointwise maximum of the two systems. Then reverse
the same construction starting at the target labels. -/

namespace PetalAmbient.CyclicTips
open PetalGrid Finset
noncomputable section

variable {n : ℕ}

/-- Tip index in counterclockwise order. -/
def label (i : Fin (2*n+1)) : Fin (2*n+1) := ⟨page i, by unfold page; split <;> omega⟩

private theorem label_inj : Function.Injective (label (n := n)) :=
  fun _ _ h => page_injective n (congrArg Fin.val h)

private theorem label_surj : Function.Surjective (label (n := n)) :=
  Finite.surjective_of_injective label_inj

variable (w : Equiv.Perm (Fin (2*n+1)))

/-- A cone over all horizontal chords and vertical connectors. The points
are indexed counterclockwise, and the permutation is in traversal order. -/
def drawing (p : Fin (2*n+1) → ℝ) : Set Space :=
  (⋃ i, side (node (p (label (i-1))) (w i).val) (node (p (label i)) (w i).val)) ∪
    (⋃ i, side (node (p (label i)) (w i).val) (node (p (label i)) (w (i+1)).val))

private theorem drawing_step (p q : Fin (2*n+1) → ℝ) (j : Fin (2*n+1))
    (h : ∀ i, i ≠ j → p (label i) = q (label i))
    (hp : ∀ i, i ≠ j → 0 < (p (label i) - p (label j)) * (p (label i) - q (label j))) :
    Moves (drawing w p) (drawing w q) := by
  let S := (univ.erase j).image (p ∘ label)
  have hm (i) (hi : i ≠ j) : p (label i) ∈ S :=
    mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ i⟩)
  have hx (x) (h : x ∈ S) : 0 < (x - p (label j)) * (x - q (label j)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hp i (mem_erase.mp hi).1
  obtain ⟨H,m,a,v,f⟩ := connector_motion _ _ S (w j).val (w (j+1)).val hx
  refine ⟨H, ?_⟩
  rw [drawing,drawing,Set.image_union,Set.image_iUnion,Set.image_iUnion]
  congr 1
  · apply Set.iUnion_congr
    intro i
    by_cases h₁ : i-1 = j
    · rw [h₁]
      by_cases h₂ : i = j
      · rw [h₂]
        exact m _ _
      rw [← h i h₂]
      exact a _ (hm _ h₂) _ (.inr (by rw [← h₁, sub_add_cancel]))
    · rw [← h _ h₁]
      by_cases h₂ : i = j
      · rw [h₂, side_swap, side_swap (node (p (label (j-1))) _)]
        subst i
        exact a _ (hm _ h₁) _ (.inl rfl)
      rw [← h i h₂]
      have hw : Function.Injective (fun x => (w x).val) := Fin.val_injective.comp w.injective
      exact f _ (hm _ h₁) _ (hm _ h₂) _ (hw.ne h₂) (hw.ne (mt sub_eq_iff_eq_add.mpr h₁))
  · apply Set.iUnion_congr
    intro i
    by_cases hi : i = j
    · subst i
      exact m _ _
    rw [← h i hi]
    exact v _ (hm _ hi) _ _

private theorem one_label {p q : Fin (2*n+1) → ℝ} (hp : StrictMono p) (hq : StrictMono q)
    (j : Fin (2*n+1)) (h : ∀ i, i ≠ j → p i = q i) :
    Moves (drawing w p) (drawing w q) := by
  obtain ⟨k,rfl⟩ := label_surj j
  have eq (i) (h₁ : i ≠ k) := h _ (label_inj.ne h₁)
  refine drawing_step w p q k eq ?_
  intro i hi
  rcases (label_inj.ne hi).lt_or_gt with hl | hl
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hp hl))
      (sub_neg.mpr (by rw [eq i hi]; exact hq hl))
  · exact mul_pos (sub_pos.mpr (hp hl))
      (sub_pos.mpr (by rw [eq i hi]; exact hq hl))

private theorem increasing {p q : Fin (2*n+1) → ℝ} (hp : StrictMono p) (hq : StrictMono q)
    (h : ∀ i, p i ≤ q i) : Moves (drawing w p) (drawing w q) := by
  let piece (k : ℕ) (i : Fin (2*n+1)) := if i.val < k then p i else q i
  have mono (k : ℕ) : StrictMono (piece k) := by
    intro i j hij
    unfold piece
    split_ifs
    · exact hp hij
    · exact (hp hij).trans_le (h j)
    · omega
    · exact hq hij
  have move (k : ℕ) (hk : k ≤ 2*n+1) : Moves (drawing w (piece k)) (drawing w q) := by
    induction k with
    | zero =>
      have eq : piece 0 = q := by funext i; simp [piece]
      rw [eq]
      obtain ⟨H,hH⟩ := (Slide.zero 0).motion
      have he : ⇑(H.map 1) = id := by funext x; simp [hH]
      exact ⟨H, by rw [he, Set.image_id]⟩
    | succ k ih =>
      refine (one_label w (mono (k+1)) (mono k) ⟨k,hk⟩ ?_).trans (ih (by omega))
      intro i hi
      have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      unfold piece
      split_ifs <;> first | rfl | omega
  have he : piece (2*n+1) = p := by
    funext i
    exact ite_eq_left i.isLt
  rw [← he]
  exact move _ le_rfl

/-- All strictly ordered real label systems give ambient equivalent cones. -/
theorem move_drawing {p q : Fin (2*n+1) → ℝ} (hp : StrictMono p) (hq : StrictMono q) :
    Moves (drawing w p) (drawing w q) := by
  have hm : StrictMono (fun i => max (p i) (q i)) := by
    intro i j hij
    exact max_lt (lt_max_of_lt_left (hp hij)) (lt_max_of_lt_right (hq hij))
  exact (increasing w hp hm (fun _ => le_max_left _ _)).trans
    (increasing w hq hm (fun _ => le_max_right _ _)).symm

end
end PetalAmbient.CyclicTips
