import PetalRound

/-!
# Blocks

The first `M q` loops are cut into `M` blocks of `q` consecutive loops. A set of loops is spread if
it lies in these blocks and has at most one loop in each. The other sets are rare, and
their kernels contribute little to the sum.
-/

namespace Petal

open Finset MeasureTheory

/-- The set `S` has at most one loop in each of the `M` blocks and no other loops. -/
def IsSpread (M q : ℕ) (S : Finset ℕ) : Prop := S ⊆ range (M * q) ∧ Set.InjOn (· / q) S

theorem IsSpread.mono {M q : ℕ} {S T : Finset ℕ} (h : IsSpread M q T) (hST : S ⊆ T) :
    IsSpread M q S := ⟨hST.trans h.1, h.2.mono hST⟩

/-- Small sets with a loop outside the blocks. -/
theorem card_outside_le (n s k : ℕ) :
    ((range n).powerset.filter fun U ↦ U.card ≤ k ∧ ∃ x ∈ U, s ≤ x).card * (n + 1)
      ≤ (n - s) * (n + 1) ^ k := by
  rcases k with _ | k
  · rw [card_eq_zero.2, zero_mul]
    · exact Nat.zero_le _
    · refine filter_eq_empty_iff.2 fun U _ h ↦ ?_
      obtain ⟨x, hx, -⟩ := h.2
      rw [card_eq_zero.1 (Nat.le_zero.1 h.1)] at hx
      exact notMem_empty _ hx
  · have : ((range n).powerset.filter fun U ↦ U.card ≤ k + 1 ∧ ∃ x ∈ U, s ≤ x) ⊆
        (Ico s n ×ˢ (range n).powerset.filter fun U ↦ U.card ≤ k).image
          fun p ↦ insert p.1 p.2 := by
      intro U hU
      rw [mem_filter, mem_powerset] at hU
      obtain ⟨hU, hc, x, hx, hsx⟩ := hU
      refine mem_image.2 ⟨(x, U.erase x), ?_, insert_erase hx⟩
      simp only [mem_product, mem_Ico, mem_filter, mem_powerset, card_erase_of_mem hx]
      exact ⟨⟨hsx, mem_range.1 (hU hx)⟩, (erase_subset _ _).trans hU, by omega⟩
    have h1 := (card_le_card this).trans card_image_le
    have h2 := card_small_subsets_le (X := range n) k
    rw [card_product, Nat.card_Ico] at h1
    rw [card_range] at h2
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))

open Classical in
/-- Small sets with two loops in one block. -/
theorem card_crowded_le (n q k : ℕ) (hq : 0 < q) :
    ((range n).powerset.filter fun U : Finset ℕ ↦ U.card ≤ k ∧ ¬Set.InjOn (· / q) (U : Set ℕ)).card
      * (n + 1) ^ 2 ≤ n * q * (n + 1) ^ k := by
  have two {U : Finset ℕ} (h : ¬Set.InjOn (· / q) (U : Set ℕ)) :
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x / q = y / q := by
    simp only [Set.InjOn, not_forall] at h
    obtain ⟨x, hx, y, hy, h1, h2⟩ := h
    exact ⟨x, hx, y, hy, h2, h1⟩
  rcases lt_or_ge k 2 with hk | hk
  · rw [card_eq_zero.2, zero_mul]
    · exact Nat.zero_le _
    · refine filter_eq_empty_iff.2 fun U _ h ↦ ?_
      obtain ⟨x, hx, y, hy, hxy, -⟩ := two h.2
      have := one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
      omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : ((range n).powerset.filter fun U : Finset ℕ ↦
          U.card ≤ k + 2 ∧ ¬Set.InjOn (· / q) (U : Set ℕ)) ⊆
        ((range n ×ˢ range q) ×ˢ (range n).powerset.filter fun U ↦ U.card ≤ k).image
          fun p ↦ insert p.1.1 (insert (q * (p.1.1 / q) + p.1.2) p.2) := by
      intro U hU
      rw [mem_filter, mem_powerset] at hU
      obtain ⟨hU, hc, hinj⟩ := hU
      obtain ⟨x, hx, y, hy, hxy, h⟩ := two hinj
      have hy' : y ∈ U.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
      refine mem_image.2 ⟨((x, y % q), (U.erase x).erase y), ?_, ?_⟩
      · simp only [mem_product, mem_range, mem_filter, mem_powerset, card_erase_of_mem hy',
          card_erase_of_mem hx]
        exact ⟨⟨mem_range.1 (hU hx), Nat.mod_lt _ hq⟩,
          (erase_subset _ _).trans ((erase_subset _ _).trans hU), by omega⟩
      · simp only [h, Nat.div_add_mod, insert_erase hy', insert_erase hx]
    have h1 := (card_le_card this).trans card_image_le
    have h2 := card_small_subsets_le (X := range n) k
    rw [card_product, card_product, card_range, card_range] at h1
    rw [card_range] at h2
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))

open Classical in
/-- Small sets that are not spread, for blocks of length `n / M`. -/
theorem card_not_spread_le (n k : ℕ) {M : ℕ} (hM : 0 < M) (hn : M ≤ n) :
    (((range n).powerset.filter fun U ↦ U.card ≤ k ∧ ¬IsSpread M (n / M) U).card : ℝ)
      ≤ (M / (n + 1) + 1 / M) * (n + 1) ^ k := by
  set q := n / M with hq
  have hq0 : 0 < q := Nat.div_pos hn hM
  have hqn : M * q ≤ n := Nat.mul_div_le n M
  have hr : n - M * q ≤ M := by
    rw [hq]
    have := Nat.div_add_mod n M
    have := Nat.mod_lt n hM
    omega
  have hsub : ((range n).powerset.filter fun U ↦ U.card ≤ k ∧ ¬IsSpread M q U) ⊆
      ((range n).powerset.filter fun U ↦ U.card ≤ k ∧ ∃ x ∈ U, M * q ≤ x) ∪
      ((range n).powerset.filter fun U : Finset ℕ ↦
        U.card ≤ k ∧ ¬Set.InjOn (· / q) (U : Set ℕ)) := by
    intro U hU
    rw [mem_filter] at hU
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : Set.InjOn (· / q) (U : Set ℕ)
    · refine .inl ⟨hU.1, hU.2.1, ?_⟩
      by_contra! hc
      exact hU.2.2 ⟨fun x hx ↦ mem_range.2 (hc x hx), h⟩
    · exact .inr ⟨hU.1, hU.2.1, h⟩
  have h1 := card_outside_le n (M * q) k
  have h2 := card_crowded_le n q k hq0
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1' : (((range n).powerset.filter fun U ↦ U.card ≤ k ∧ ∃ x ∈ U, M * q ≤ x).card : ℝ)
      ≤ M / (n + 1) * (n + 1) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ hr)
  have h2' : (((range n).powerset.filter fun U : Finset ℕ ↦ U.card ≤ k ∧
      ¬Set.InjOn (· / q) (U : Set ℕ)).card : ℝ) ≤ 1 / M * (n + 1) ^ k := by
    have h4 : (n * q : ℝ) * M ≤ (n + 1) ^ 2 := by
      have : (M * q : ℝ) ≤ n := by exact_mod_cast hqn
      have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    have h5 : (((range n).powerset.filter fun U : Finset ℕ ↦ U.card ≤ k ∧
      ¬Set.InjOn (· / q) (U : Set ℕ)).card : ℝ) * (n + 1) ^ 2 ≤ n * q * (n + 1) ^ k := by
      exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM0]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (n + 1) ^ 2)
    calc _ = (((range n).powerset.filter fun U : Finset ℕ ↦ U.card ≤ k ∧
          ¬Set.InjOn (· / q) (U : Set ℕ)).card : ℝ) * (n + 1) ^ 2 * M := by ring
      _ ≤ n * q * (n + 1) ^ k * M := mul_le_mul_of_nonneg_right h5 hM0.le
      _ = n * q * M * (n + 1) ^ k := by ring
      _ ≤ (n + 1) ^ 2 * (n + 1) ^ k := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  rw [add_mul]
  exact le_trans (by exact_mod_cast h3) (add_le_add h1' h2')

variable {m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

open Classical in
/-- The sum over the spread sets. -/
noncomputable def spreadSum (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (M q : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (range (M * q)).powerset.filter fun S ↦ IsSpread M q S, φ S ω

/-- The sets that are not spread contribute little. -/
theorem IsKernel.integral_sub_spreadSum_sq_le (h : IsKernel m K φ) {M n : ℕ} (hM : 0 < M)
    (hn : M ≤ n) :
    ∫ ω, (∑ S ∈ (range n).powerset, φ S ω - spreadSum φ M (n / M) ω) ^ 2 ∂law
      ≤ K * K * 4 ^ (2 * m) * ((M / (n + 1) + 1 / M) * (n + 1) ^ (2 * m)) := by
  classical
  set q := n / M
  have hqn : M * q ≤ n := Nat.mul_div_le n M
  have e (ω) : ∑ S ∈ (range n).powerset, φ S ω - spreadSum φ M q ω
      = ∑ S ∈ (range n).powerset.filter fun S ↦ ¬IsSpread M q S, φ S ω := by
    rw [← sum_filter_add_sum_filter_not (range n).powerset fun S ↦ IsSpread M q S, spreadSum]
    have : (range n).powerset.filter (fun S ↦ IsSpread M q S)
        = (range (M * q)).powerset.filter fun S ↦ IsSpread M q S := by
      ext S
      simp only [mem_filter, mem_powerset, and_congr_left_iff]
      exact fun hS ↦ ⟨fun _ ↦ hS.1, fun _ ↦ hS.1.trans (range_subset_range.2 hqn)⟩
    rw [this]
    ring
  simp only [e]
  refine (h.integral_sq_le _ fun S _ ↦ h.integral_abs_le S).trans ?_
  rw [mul_assoc (K * K)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg K)
  have h1 := card_pairs_le (B := (range n).powerset.filter fun S ↦ ¬IsSpread M q S)
    (C := (range n).powerset.filter fun U ↦ U.card ≤ 2 * m ∧ ¬IsSpread M q U) (k := 2 * m)
    fun S hS S' hS' hc ↦ by
      rw [mem_filter, mem_powerset] at hS hS'
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset hS.1 hS'.1, hc, fun hU ↦ hS.2 (hU.mono subset_union_left)⟩
  refine le_trans (Nat.cast_le.2 h1) ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (card_not_spread_le n (2 * m) hM hn) (by positivity)

end Petal
