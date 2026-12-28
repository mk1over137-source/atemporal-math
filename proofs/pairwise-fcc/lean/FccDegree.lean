module

public import FccEstimates

/-!
P08. The projection of a closed constraint set over thirteen compact factors is closed.
The exact three-dimensional kissing bound excludes zero from this projection, hence
excludes all sufficiently small perturbations uniformly over all centres and finite sets.
-/

public section

open Metric

namespace Fcc

/-- A labelled exact configuration would have thirteen distinct points on the unit sphere. -/
private theorem no_thirteen
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (f : Fin 13 → Point) (hn : ∀ i, ‖f i‖ = 1)
    (hd : ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) : False := by
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    have h := hd i j hne
    rw [he, dist_self] at h
    exact one_pos.not_ge h
  have h := hk (Finset.univ.image f) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn i) (by
    intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hd i j (fun he => hne (congrArg f he)))
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The relaxed inequalities exclude every sequence of feasible errors tending to zero. -/
private theorem stable_thirteen
    (h : ∀ f : Fin 13 → Point, (∀ i, ‖f i‖ = 1) →
      (∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) → False) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, α < a → ∀ f : Fin 13 → Point,
      (∀ i, |‖f i‖ - 1| ≤ α) → (∀ i j, i ≠ j → 1 - α ≤ dist (f i) (f j)) → False := by
  let S : Set (ℝ × (Fin 13 → ↥(closedBall (0 : Point) 2))) :=
    {p | (∀ i, |‖(p.2 i).val‖ - 1| ≤ p.1) ∧
      ∀ i j, i ≠ j → 1 - p.1 ≤ dist (p.2 i).val (p.2 j).val}
  have hc : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_fst) ?_
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  have h0 : (0 : ℝ) ∉ Prod.fst '' S := by
    rintro ⟨⟨α, f⟩, ⟨hn, hd⟩, he⟩
    change α = 0 at he
    subst α
    refine h (fun i => (f i).val) (fun i => ?_) (fun i j hij => ?_)
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp (hn i))
    · simpa using hd i j hij
  have hp := isClosedMap_fst_of_compactSpace S hc
  obtain ⟨a, ha, hball⟩ := isOpen_iff.mp hp.isOpen_compl 0 h0
  refine ⟨min a 1, lt_min ha zero_lt_one, ?_⟩
  intro α hα f hn hd
  have hα₀ := (abs_nonneg _).trans (hn 0)
  have hmem : α ∈ ball (0 : ℝ) a := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hα₀]
    exact (lt_min_iff.mp hα).1
  let g : Fin 13 → ↥(closedBall (0 : Point) 2) := fun i => ⟨f i, by
    rw [mem_closedBall, dist_zero_right]
    linarith [(abs_le.mp (hn i)).2, (lt_min_iff.mp hα).2]⟩
  exact hball hmem ⟨(α, g), ⟨hn, hd⟩, rfl⟩

/-- Each deficient site contributes at least one unit, and all other terms are nonnegative. -/
private theorem deficient_le_missing {α : ℝ} {X : Finset Point}
    (hd : ∀ x ∈ X, (contacts α X x).card ≤ 12) :
    ((deficient α X).card : ℝ) ≤ missing α X := by
  rw [deficient, Finset.natCast_card_filter, missing]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · rename_i hlt
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast Nat.succ_le_of_lt hlt
  · exact sub_nonneg.mpr (by exact_mod_cast hd x hx)

/-- P08. The exact upper kissing bound implies a uniform contact threshold and deficit count. -/
theorem degreeOfKissing
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12) : degreeClaim := by
  obtain ⟨a, ha, hstable⟩ := stable_thirteen (no_thirteen hk)
  refine ⟨a, ha, ?_⟩
  intro α _ hα X hX
  have herr (x : Point) (hx : x ∈ X) (y : Point) (hy : y ∈ contacts α X x) :
      |dist x y - 1| ≤ α := by
    obtain ⟨hy, hne, hle⟩ := Finset.mem_filter.mp hy
    have hsep := hX x hx y hy hne.symm
    rw [abs_le]
    constructor <;> linarith
  have hd (x : Point) (hx : x ∈ X) : (contacts α X x).card ≤ 12 := by
    by_contra! hm
    obtain ⟨e⟩ : Nonempty (Fin 13 ↪ ↥(contacts α X x)) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact hm)
    refine hstable α (lt_min_iff.mp hα).1 (fun i => (e i).val - x) ?_ ?_
    · intro i
      rw [← dist_eq_norm, dist_comm]
      exact herr x hx _ (e i).property
    · intro i j hij
      rw [dist_sub_right]
      have hy (k) := (Finset.mem_filter.mp (e k).property).1
      exact (hX _ (hy i) _ (hy j) (fun h => hij (e.injective (Subtype.ext h)))).le
  exact ⟨fun x hx => ⟨hd x hx, herr x hx⟩, deficient_le_missing hd⟩

end Fcc
