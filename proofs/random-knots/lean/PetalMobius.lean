import Mathlib

/-!
# Alternating sums over subsets

The function `mobius w S` is the alternating sum of `w` over the subsets of `S`. In the paper it is
the functional `Φ` of Section 2, where `w T` is the value of the invariant on the knot that
keeps only the loops in `T`.
-/

namespace Petal

open Finset

variable {κ : Type*} [DecidableEq κ]

/-- The alternating sum of `w` over the subsets of `S`. -/
def mobius (w : Finset κ → ℝ) (S : Finset κ) : ℝ :=
  ∑ T ∈ S.powerset, (-1) ^ (S.card + T.card) * w T

omit [DecidableEq κ] in
theorem mobius_empty (w : Finset κ → ℝ) : mobius w ∅ = w ∅ := by simp [mobius]

/-- One element at a time, `mobius` is a finite difference. -/
theorem mobius_insert (w : Finset κ → ℝ) {a : κ} {S : Finset κ} (ha : a ∉ S) :
    mobius w (insert a S) = mobius (fun T ↦ w (insert a T)) S - mobius w S := by
  rw [mobius, sum_powerset_insert ha, mobius, mobius, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun T hT ↦ ?_
  · rw [card_insert_of_notMem ha, card_insert_of_notMem fun h ↦ ha (mem_powerset.1 hT h)]
    ring
  · rw [card_insert_of_notMem ha]
    ring

omit [DecidableEq κ] in
theorem mobius_congr {w w' : Finset κ → ℝ} {S : Finset κ} (h : ∀ T ⊆ S, w T = w' T) :
    mobius w S = mobius w' S :=
  sum_congr rfl fun T hT ↦ by rw [h T (mem_powerset.1 hT)]

/-- Summing the alternating sums over all subsets gives back the function. -/
theorem sum_mobius (w : Finset κ → ℝ) (X : Finset κ) : ∑ S ∈ X.powerset, mobius w S = w X := by
  induction X using Finset.induction_on generalizing w with
  | empty => simp [mobius_empty]
  | insert a X ha ih =>
    rw [sum_powerset_insert ha, sum_congr rfl fun S hS ↦
      mobius_insert w fun h ↦ ha (mem_powerset.1 hS h), sum_sub_distrib, ih, ih]
    ring

/-- The alternating sum vanishes if one element does not matter. -/
theorem mobius_eq_zero {w : Finset κ → ℝ} {S : Finset κ} {k : κ} (hk : k ∈ S)
    (h : ∀ T ⊆ S.erase k, w (insert k T) = w T) : mobius w S = 0 := by
  rw [← insert_erase hk, mobius_insert w (notMem_erase k S), mobius_congr h, sub_self]

omit [DecidableEq κ] in
theorem abs_mobius_le {w : Finset κ → ℝ} {S : Finset κ} {K : ℝ} (h : ∀ T ⊆ S, |w T| ≤ K) :
    |mobius w S| ≤ 2 ^ S.card * K := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ K fun T hT ↦ ?_).trans_eq (by simp [card_powerset])
  simpa [abs_mul] using h T (mem_powerset.1 hT)

theorem mobius_image {μ : Type*} [DecidableEq μ] (w : Finset μ → ℝ) {f : κ → μ} {S : Finset κ}
    (hf : Set.InjOn f S) : mobius w (S.image f) = mobius (fun T ↦ w (T.image f)) S := by
  induction S using Finset.induction_on generalizing w with
  | empty => simp [mobius_empty]
  | insert a S ha ih =>
    have hS : Set.InjOn f S := hf.mono (by simp)
    have haS : f a ∉ S.image f := fun h ↦ by
      obtain ⟨b, hb, hab⟩ := mem_image.1 h
      exact ha (hf (by simp [hb]) (by simp) hab ▸ hb)
    rw [image_insert, mobius_insert _ haS, mobius_insert _ ha, ih _ hS, ih _ hS]
    simp only [image_insert]

/-- If inserting both `a` and `b` changes nothing, the alternating sums with `a` and with `b` add up
to minus the one with both. This is Lemma 7 of the paper. -/
theorem mobius_reverse {w : Finset κ → ℝ} {a b : κ} {S : Finset κ} (hab : a ≠ b) (ha : a ∉ S)
    (hb : b ∉ S) (h : ∀ T ⊆ S, w (insert a (insert b T)) = w T) :
    mobius w (insert a S) + mobius w (insert b S) = -mobius w (insert a (insert b S)) := by
  have hab' : a ∉ insert b S := by simp [hab, ha]
  rw [mobius_insert w hab', mobius_insert _ hb, mobius_insert _ hb, mobius_insert _ ha,
    mobius_congr h]
  ring

/-- Several places at once. The place `k` can carry `p k` or `q k`. -/
theorem sum_mobius_reverse {ι : Type*} [DecidableEq ι] (w : Finset κ → ℝ) {p q : ι → κ}
    (R : Finset ι) (hpq : Function.Injective (Sum.elim p q)) (A : Finset κ)
    (hA : ∀ k ∈ R, p k ∉ A ∧ q k ∉ A)
    (h : ∀ k ∈ R, ∀ T ⊆ A ∪ R.image p ∪ R.image q, p k ∉ T → q k ∉ T →
      w (insert (p k) (insert (q k) T)) = w T) :
    ∑ U ∈ R.powerset, mobius w (A ∪ (R \ U).image p ∪ U.image q)
      = (-1) ^ R.card * mobius w (A ∪ R.image p ∪ R.image q) := by
  have hp : ∀ {i j}, p i = p j → i = j := fun e ↦ Sum.inl_injective (hpq (by simpa using e))
  have hq : ∀ {i j}, q i = q j → i = j := fun e ↦ Sum.inr_injective (hpq (by simpa using e))
  have hne : ∀ i j, p i ≠ q j := fun i j e ↦ by
    simpa using hpq (a₁ := Sum.inl i) (a₂ := Sum.inr j) (by simpa using e)
  induction R using Finset.induction_on generalizing A with
  | empty => simp
  | insert k R hk ih =>
    have hkA := hA k (by simp)
    have hpk (U : Finset ι) (hU : U ⊆ R) : p k ∉ A ∪ (R \ U).image p ∪ U.image q := by
      simp only [mem_union, mem_image, mem_sdiff, not_or, not_exists, not_and]
      exact ⟨⟨hkA.1, fun j hj e ↦ hk (hp e ▸ hj.1)⟩, fun j _ e ↦ hne _ _ e.symm⟩
    have hqk (U : Finset ι) (hU : U ⊆ R) : q k ∉ A ∪ (R \ U).image p ∪ U.image q := by
      simp only [mem_union, mem_image, mem_sdiff, not_or, not_exists, not_and]
      exact ⟨⟨hkA.2, fun j _ e ↦ hne _ _ e⟩, fun j hj e ↦ hk (hq e ▸ hU hj)⟩
    have key (U : Finset ι) (hU : U ⊆ R) :
        mobius w (A ∪ (insert k R \ U).image p ∪ U.image q)
          + mobius w (A ∪ (insert k R \ insert k U).image p ∪ (insert k U).image q)
        = -mobius w (insert (p k) (insert (q k) A) ∪ (R \ U).image p ∪ U.image q) := by
      have hkU : k ∉ U := fun h ↦ hk (hU h)
      have e1 : A ∪ (insert k R \ U).image p ∪ U.image q
          = insert (p k) (A ∪ (R \ U).image p ∪ U.image q) := by
        rw [insert_sdiff_of_notMem _ hkU, image_insert, union_insert, insert_union]
      have e2 : A ∪ (insert k R \ insert k U).image p ∪ (insert k U).image q
          = insert (q k) (A ∪ (R \ U).image p ∪ U.image q) := by
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hk, image_insert, union_insert]
      have e3 : insert (p k) (insert (q k) A) ∪ (R \ U).image p ∪ U.image q
          = insert (p k) (insert (q k) (A ∪ (R \ U).image p ∪ U.image q)) := by
        simp only [insert_union]
      rw [e1, e2, e3]
      refine mobius_reverse (hne k k) (hpk U hU) (hqk U hU) fun T hT ↦
        h k (by simp) T (hT.trans ?_) (fun e ↦ hpk U hU (hT e)) fun e ↦ hqk U hU (hT e)
      exact union_subset_union (union_subset_union_right (image_subset_image
        (sdiff_subset.trans (subset_insert _ _))))
        (image_subset_image (hU.trans (subset_insert _ _)))
    rw [sum_powerset_insert hk, ← sum_add_distrib,
      sum_congr rfl fun U hU ↦ key U (mem_powerset.1 hU), sum_neg_distrib, ih]
    · rw [card_insert_of_notMem hk, image_insert, image_insert]
      have : insert (p k) (insert (q k) A) ∪ R.image p ∪ R.image q
          = A ∪ insert (p k) (R.image p) ∪ insert (q k) (R.image q) := by
        ext; simp only [mem_union, mem_insert]; tauto
      rw [this]
      ring
    · intro j hj
      have hjk : j ≠ k := fun e ↦ hk (e ▸ hj)
      have := hA j (by simp [hj])
      simp only [mem_insert, not_or]
      exact ⟨⟨fun e ↦ hjk (hp e), hne _ _, this.1⟩, fun e ↦ hne _ _ e.symm, fun e ↦ hjk (hq e),
        this.2⟩
    · intro j hj T hT
      refine h j (by simp [hj]) T (hT.trans ?_)
      intro x
      simp only [mem_union, mem_insert, image_insert]
      tauto

/-- If all alternating sums over sets with `m + 1` elements vanish, at every base point, then so do
those over larger sets. -/
theorem mobius_eq_zero_of_lt {g : Finset κ → ℝ} {m : ℕ}
    (h : ∀ D E, E.card = m + 1 → mobius (fun T ↦ g (D ∪ T)) E = 0) {E : Finset κ}
    (hE : m < E.card) : mobius g E = 0 := by
  obtain ⟨E₀, hE₀, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hE)
  have key (F : Finset κ) (hF : Disjoint E₀ F) (g' : Finset κ → ℝ)
      (h' : ∀ D, mobius (fun T ↦ g' (D ∪ T)) E₀ = 0) : mobius g' (E₀ ∪ F) = 0 := by
    induction F using Finset.induction_on generalizing g' with
    | empty => simpa using h' ∅
    | insert a F ha ih =>
      rw [disjoint_insert_right] at hF
      have : a ∉ E₀ ∪ F := by simp [ha, hF.1]
      rw [union_insert, mobius_insert _ this, ih hF.2 _ fun D ↦ ?_, ih hF.2 _ h', sub_zero]
      simpa [insert_union] using h' (insert a D)
  have := key (E \ E₀) disjoint_sdiff g fun D ↦ h D E₀ hc
  rwa [union_sdiff_of_subset hE₀] at this

/-- The degree bound. The function `g` has degree at most `m` in the elements of `P`, each element
of `D T` is governed by at most two places, and more than `2 m` places are varied. -/
theorem mobius_comp_eq_zero {P : Type*} [DecidableEq P] {g : Finset P → ℝ} {m : ℕ}
    (hg : ∀ D E, E.card = m + 1 → mobius (fun T ↦ g (D ∪ T)) E = 0)
    (D : Finset κ → Finset P) (touch : P → Finset κ) (htouch : ∀ p, (touch p).card ≤ 2)
    (hD : ∀ p k T, k ∉ touch p → (p ∈ D (insert k T) ↔ p ∈ D T))
    {S : Finset κ} (hS : 2 * m < S.card) : mobius (fun T ↦ g (D T)) S = 0 := by
  let X := S.powerset.biUnion D
  have e (T) (hT : T ⊆ S) :
      g (D T) = ∑ E ∈ X.powerset, if E ⊆ D T then mobius g E else 0 := by
    rw [← sum_mobius g (D T), ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext E
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (subset_biUnion_of_mem D (mem_powerset.2 hT)), h⟩, And.right⟩
  rw [mobius_congr e]
  rw [mobius, sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_comm]
  refine sum_eq_zero fun E _ ↦ ?_
  by_cases hE : m < E.card
  · simp [mobius_eq_zero_of_lt hg hE]
  · have hc : (E.biUnion touch).card < S.card :=
      (card_biUnion_le_card_mul _ _ 2 fun p _ ↦ htouch p).trans_lt (by omega)
    obtain ⟨k, hkS, hk⟩ := exists_mem_notMem_of_card_lt_card hc
    refine mobius_eq_zero (w := fun T ↦ if E ⊆ D T then mobius g E else 0) hkS fun T _ ↦ ?_
    have : E ⊆ D (insert k T) ↔ E ⊆ D T := forall₂_congr fun p hp ↦
      hD p k T fun h ↦ hk (mem_biUnion.2 ⟨p, hp, h⟩)
    simp only [this]

/-- A product of functions of degree at most `m` and `m'` has degree at most `m + m'`. -/
theorem mobius_mul_eq_zero {g g' : Finset κ → ℝ} {m m' : ℕ} {E : Finset κ}
    (h : ∀ A ⊆ E, m < A.card → mobius g A = 0) (h' : ∀ A ⊆ E, m' < A.card → mobius g' A = 0)
    (hE : m + m' < E.card) : mobius (fun T ↦ g T * g' T) E = 0 := by
  have expand (w : Finset κ → ℝ) (T) (hT : T ⊆ E) :
      w T = ∑ A ∈ E.powerset, if A ⊆ T then mobius w A else 0 := by
    rw [← sum_mobius w T, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h ↦ ⟨h.trans hT, h⟩, And.right⟩
  have e (T) (hT : T ⊆ E) : g T * g' T = ∑ A ∈ E.powerset, ∑ B ∈ E.powerset,
      if A ∪ B ⊆ T then mobius g A * mobius g' B else 0 := by
    rw [expand g T hT, expand g' T hT, sum_mul_sum]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    by_cases hAT : A ⊆ T <;> by_cases hBT : B ⊆ T <;> simp [union_subset_iff, hAT, hBT]
  rw [mobius_congr e, mobius, sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_comm]
  refine sum_eq_zero fun A hA ↦ ?_
  rw [sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_comm]
  refine sum_eq_zero fun B hB ↦ ?_
  rw [mem_powerset] at hA hB
  by_cases hAm : m < A.card
  · simp [h A hA hAm]
  by_cases hBm : m' < B.card
  · simp [h' B hB hBm]
  obtain ⟨k, hkE, hk⟩ := exists_mem_notMem_of_card_lt_card
    ((card_union_le A B).trans_lt (by omega : A.card + B.card < E.card))
  refine mobius_eq_zero (w := fun T ↦ if A ∪ B ⊆ T then mobius g A * mobius g' B else 0) hkE
    fun T _ ↦ ?_
  simp only [subset_insert_iff_of_notMem hk]

end Petal
