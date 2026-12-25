import PetalKernel

/-!
# The size of a sum of kernels

Two kernels `φ S` and `φ S'` are orthogonal if `S ∪ S'` has more than `2 m` loops. Hence a sum of
kernels over a family of sets of loops has a second moment bounded by the number of pairs
whose union is small. This plays the role of Lemma 9 of the paper.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory

/-- The uniform law on the unit interval. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- Independent uniform heights for all strands. -/
noncomputable def law : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ unif

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The law does not change when the strands are renamed. -/
theorem law_map_comp {f : ℕ → ℕ} (hf : Function.Injective f) :
    law.map (fun ω ↦ ω ∘ f) = law :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ unif) hf

theorem measurable_comp (f : ℕ → ℕ) : Measurable fun ω : ℕ → ℝ ↦ ω ∘ f :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

theorem measurable_swap (U : Finset ℕ) : Measurable (swap U) := by
  rw [show swap U = fun ω ↦ ω ∘ swapStrand U from funext (swap_eq_comp U)]
  exact measurable_comp _

theorem integral_swap (U : Finset ℕ) {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (swap U ω) ∂law = ∫ ω, g ω ∂law := by
  have hinj : Function.Injective (swapStrand U) :=
    Function.LeftInverse.injective (swapStrand_swapStrand U)
  conv_rhs => rw [← law_map_comp hinj]
  rw [integral_map (measurable_comp _).aemeasurable hg.aestronglyMeasurable]
  simp only [swap_eq_comp]

variable {m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

namespace IsKernel

theorem nonneg (h : IsKernel m K φ) : 0 ≤ K := (abs_nonneg _).trans (h.bound ∅ 0)

theorem integrable (h : IsKernel m K φ) (S : Finset ℕ) : Integrable (φ S) law :=
  .of_bound (h.measurable S).aestronglyMeasurable K (.of_forall fun ω ↦ h.bound S ω)

theorem integrable_mul (h : IsKernel m K φ) (S S' : Finset ℕ) :
    Integrable (fun ω ↦ φ S ω * φ S' ω) law :=
  (h.integrable S').bdd_mul (h.measurable S).aestronglyMeasurable
    (.of_forall fun ω ↦ h.bound S ω)

/-- Exchanging strands of loops outside `S` changes nothing. -/
theorem swap_eq (h : IsKernel m K φ) {S U : Finset ℕ} (hU : Disjoint U S) (ω : ℕ → ℝ) :
    φ S (Petal.swap U ω) = φ S ω := by
  refine h.congr S _ _ fun a ha ha' ↦ if_neg fun hc ↦ ?_
  exact disjoint_left.1 hU hc.2 ((mem_strands.1 ha).resolve_left ha').2

theorem integral_mul_of_lt (h : IsKernel m K φ) {S S' : Finset ℕ}
    (hS : 2 * m < S.card + (S \ S').card) : ∫ ω, φ S ω * φ S' ω ∂law = 0 := by
  have key : ∑ U ∈ (S \ S').powerset, ∫ ω, φ S ω * φ S' ω ∂law = 0 := by
    have e (U) (hU : U ∈ (S \ S').powerset) : ∫ ω, φ S ω * φ S' ω ∂law
        = ∫ ω, φ S (Petal.swap U ω) * φ S' ω ∂law := by
      rw [← integral_swap U (g := fun ω ↦ φ S ω * φ S' ω)
        ((h.measurable S).mul (h.measurable S'))]
      simp only [h.swap_eq (disjoint_of_subset_left (mem_powerset.1 hU) sdiff_disjoint)]
    rw [sum_congr rfl e, ← integral_finsetSum]
    · simp [← sum_mul, h.swap sdiff_subset hS]
    · intro U _
      exact (h.integrable S').bdd_mul
        ((h.measurable S).comp (measurable_swap U)).aestronglyMeasurable
        (.of_forall fun ω ↦ h.bound S _)
  rw [sum_const, smul_eq_zero] at key
  exact key.resolve_left (by simp)

/-- Orthogonality. -/
theorem integral_mul_eq_zero (h : IsKernel m K φ) {S S' : Finset ℕ}
    (hS : 2 * m < (S ∪ S').card) : ∫ ω, φ S ω * φ S' ω ∂law = 0 := by
  by_cases h1 : 2 * m < S.card + (S \ S').card
  · exact h.integral_mul_of_lt h1
  · have e1 := card_sdiff_add_card S S'
    have e2 := card_sdiff_add_card S' S
    rw [union_comm] at e2
    simp only [mul_comm (φ S _)]
    exact h.integral_mul_of_lt (by omega)

/-- The second moment of a sum of kernels. -/
theorem integral_sq_le (h : IsKernel m K φ) (B : Finset (Finset ℕ)) {b : ℝ}
    (hφ : ∀ S ∈ B, ∫ ω, |φ S ω| ∂law ≤ b) :
    ∫ ω, (∑ S ∈ B, φ S ω) ^ 2 ∂law
      ≤ K * b * ((B ×ˢ B).filter fun p ↦ (p.1 ∪ p.2).card ≤ 2 * m).card := by
  have e : ∫ ω, (∑ S ∈ B, φ S ω) ^ 2 ∂law
      = ∑ p ∈ B ×ˢ B, ∫ ω, φ p.1 ω * φ p.2 ω ∂law := by
    rw [← integral_finsetSum _ fun p _ ↦ h.integrable_mul p.1 p.2]
    simp only [sq, sum_mul_sum, sum_product]
  have h0 : ∑ p ∈ B ×ˢ B with ¬(p.1 ∪ p.2).card ≤ 2 * m, ∫ ω, φ p.1 ω * φ p.2 ω ∂law = 0 :=
    sum_eq_zero fun p hp ↦ h.integral_mul_eq_zero (not_le.1 (mem_filter.1 hp).2)
  rw [e, ← sum_filter_add_sum_filter_not _ fun p ↦ (p.1 ∪ p.2).card ≤ 2 * m, h0, add_zero,
    mul_comm (K * b), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
  have hp2 : p.2 ∈ B := (mem_product.1 (mem_filter.1 hp).1).2
  calc ∫ ω, φ p.1 ω * φ p.2 ω ∂law ≤ ∫ ω, K * |φ p.2 ω| ∂law := by
        refine integral_mono (h.integrable_mul _ _) ((h.integrable _).abs.const_mul K) fun ω ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h.bound _ _) (abs_nonneg _)
    _ = K * ∫ ω, |φ p.2 ω| ∂law := integral_const_mul _ _
    _ ≤ K * b := mul_le_mul_of_nonneg_left (hφ _ hp2) h.nonneg

theorem integral_abs_le (h : IsKernel m K φ) (S : Finset ℕ) : ∫ ω, |φ S ω| ∂law ≤ K := by
  have := integral_mono (h.integrable S).abs (integrable_const (μ := law) K) fun ω ↦ h.bound S ω
  simpa using this

end IsKernel

/-! ### Counting -/

/-- There are at most `(n + 1) ^ k` sets with at most `k` elements in a set with `n` elements. -/
theorem card_small_subsets_le {X : Finset ℕ} (k : ℕ) :
    (X.powerset.filter fun U ↦ U.card ≤ k).card ≤ (X.card + 1) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    simp only [mem_filter, card_eq_zero, Nat.le_zero] at ha hb
    rw [ha.2, hb.2]
  | succ k ih =>
    let g (p : Option ℕ × Finset ℕ) : Finset ℕ := p.1.elim p.2 fun x ↦ insert x p.2
    have : (X.powerset.filter fun U ↦ U.card ≤ k + 1) ⊆
        (insertNone X ×ˢ X.powerset.filter fun U ↦ U.card ≤ k).image g := by
      intro U hU
      rw [mem_filter, mem_powerset] at hU
      rw [mem_image]
      by_cases hk : U.card ≤ k
      · exact ⟨(none, U), by simp [hU.1, hk], rfl⟩
      · obtain ⟨x, hx⟩ : U.Nonempty := card_pos.1 (by omega)
        refine ⟨(some x, U.erase x), ?_, insert_erase hx⟩
        simp only [mem_product, some_mem_insertNone, mem_filter, mem_powerset, card_erase_of_mem hx]
        exact ⟨hU.1 hx, (erase_subset _ _).trans hU.1, by omega⟩
    refine (card_le_card this).trans (card_image_le.trans ?_)
    rw [card_product, card_insertNone, pow_succ']
    exact Nat.mul_le_mul_left _ ih

/-- The number of pairs with a small union, in terms of the number of unions. -/
theorem card_pairs_le {B C : Finset (Finset ℕ)} {k : ℕ}
    (hC : ∀ S ∈ B, ∀ S' ∈ B, (S ∪ S').card ≤ k → S ∪ S' ∈ C) :
    ((B ×ˢ B).filter fun p ↦ (p.1 ∪ p.2).card ≤ k).card ≤ 4 ^ k * C.card := by
  refine card_le_mul_card_image_of_maps_to (f := fun p ↦ p.1 ∪ p.2) (fun p hp ↦ ?_) _ fun U _ ↦ ?_
  · rw [mem_filter, mem_product] at hp
    exact hC _ hp.1.1 _ hp.1.2 hp.2
  · by_cases hU : U.card ≤ k
    · have : {p ∈ (B ×ˢ B).filter fun p ↦ (p.1 ∪ p.2).card ≤ k | p.1 ∪ p.2 = U} ⊆
          U.powerset ×ˢ U.powerset := by
        intro p hp
        rw [mem_filter] at hp
        rw [mem_product, mem_powerset, mem_powerset, ← hp.2]
        exact ⟨subset_union_left, subset_union_right⟩
      refine (card_le_card this).trans ?_
      rw [card_product, card_powerset, ← mul_pow]
      exact Nat.pow_le_pow_right (by norm_num) hU
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · refine filter_eq_empty_iff.2 fun p hp h ↦ hU (h ▸ (mem_filter.1 hp).2)

/-- The second moment of the full sum. -/
theorem IsKernel.integral_sum_sq_le (h : IsKernel m K φ) {b : ℝ} (hb : 0 ≤ b)
    (hφ : ∀ S, ∫ ω, |φ S ω| ∂law ≤ b) (n : ℕ) :
    ∫ ω, (∑ S ∈ (range n).powerset, φ S ω) ^ 2 ∂law ≤ K * b * 4 ^ (2 * m) * (n + 1) ^ (2 * m) := by
  refine (h.integral_sq_le _ fun S _ ↦ hφ S).trans ?_
  rw [mul_assoc (K * b)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.nonneg hb)
  have h1 := card_pairs_le (B := (range n).powerset)
    (C := (range n).powerset.filter fun U ↦ U.card ≤ 2 * m) (k := 2 * m) fun S hS S' hS' hc ↦ by
      rw [mem_powerset] at hS hS'
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset hS hS', hc⟩
  have h2 := card_small_subsets_le (X := range n) (2 * m)
  rw [card_range] at h2
  exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)

end Petal
