import PetalBlock

/-!
# The sum over spread sets as a polynomial in counts

After rounding, a loop is described by its cell, a pair of numbers in `Fin (L + 1)`. The sum over
the spread sets depends only on the numbers of loops of each block in each cell. In the
centred and normalized counts it is `q ^ m` times a polynomial with bounded coefficients.
-/

namespace Petal

open Finset

variable {L M q m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

/-- The cell of a loop: the rounded heights of its two strands. -/
abbrev Cell (L : ℕ) := Fin (L + 1) × Fin (L + 1)

/-- The cell of the loop `k`. -/
noncomputable def loopCell (L : ℕ) (ω : ℕ → ℝ) (k : ℕ) : Cell L :=
  (⟨cell L (ω (2 * k + 1)), Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨cell L (ω (2 * k + 2)), Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Heights with one loop in each block, in given cells. -/
def config (c : Fin M → Cell L) (a : ℕ) : ℝ :=
  if h : (a - 1) / 2 < M then
    (if a % 2 = 1 then ((c ⟨_, h⟩).1 : ℕ) else ((c ⟨_, h⟩).2 : ℕ)) else 0

/-- The kernel for one loop in each of the blocks `B`, in given cells. -/
def cellKernel (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (B : Finset (Fin M)) (c : Fin M → Cell L) : ℝ :=
  φ (B.image Fin.val) (config c)

/-- The polynomial in the counts that gives the sum over the spread sets. -/
noncomputable def countPoly (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (q : ℕ) (N : Fin M → Cell L → ℝ) : ℝ :=
  ∑ B : Finset (Fin M), (q : ℝ) ^ B.card / (q : ℝ) ^ M * ∑ c, cellKernel φ B c * ∏ b, N b (c b)

/-- The number of loops of the block `b` in the cell `d`. -/
noncomputable def blockCount (L M q : ℕ) (ω : ℕ → ℝ) (b : Fin M) (d : Cell L) : ℝ :=
  (univ.filter fun i : Fin q ↦ loopCell L ω (q * b + i) = d).card

/-- The loop with position `j b` in the block `b`. -/
def pick (j : Fin M → Fin q) (b : ℕ) : ℕ := q * b + if h : b < M then (j ⟨b, h⟩ : ℕ) else 0

theorem pick_strictMono (hq : 0 < q) (j : Fin M → Fin q) : StrictMono (pick j) := fun a b hab ↦ by
  have h1 : (if h : a < M then (j ⟨a, h⟩ : ℕ) else 0) < q := by
    split_ifs
    · exact Fin.is_lt _
    · exact hq
  have h2 : q * (a + 1) ≤ q * b := Nat.mul_le_mul_left _ hab
  unfold pick
  rw [mul_add, mul_one] at h2
  omega

theorem pick_val (j : Fin M → Fin q) (b : Fin M) : pick j b = q * b + j b := by simp [pick]

theorem pick_div (hq : 0 < q) (j : Fin M → Fin q) (b : Fin M) : pick j b / q = b := by
  rw [pick_val, Nat.mul_add_div hq, Nat.div_eq_of_lt (j b).2, add_zero]

/-- The kernel of a spread set in terms of cells. -/
theorem IsKernel.round_pick (h : IsKernel m K φ) (hq : 0 < q) (j : Fin M → Fin q)
    (B : Finset (Fin M)) (ω : ℕ → ℝ) :
    φ ((B.image Fin.val).image (pick j)) (Petal.round L ω)
      = cellKernel φ B fun b ↦ loopCell L ω (q * b + j b) := by
  rw [h.image (pick_strictMono hq j), cellKernel]
  refine h.congr _ _ _ fun a ha ha' ↦ ?_
  obtain ⟨b, -, hb⟩ := mem_image.1 ((mem_strands.1 ha).resolve_left ha').2
  simp only [Function.comp_apply, Petal.round, lift, if_neg ha', config, ← hb,
    pick_val, loopCell, b.2, dite_true, Fin.eta]
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2
  · rw [if_neg (by omega), show (a - 1) % 2 = 1 by omega]
  · rw [if_pos h2, show (a - 1) % 2 = 0 by omega]

/-- The blocks that a set meets. -/
def blocks (M q : ℕ) (S : Finset ℕ) : Finset (Fin M) := univ.filter fun b ↦ ∃ x ∈ S, x / q = b

theorem card_blocks {S : Finset ℕ} (hS : IsSpread M q S) : (blocks M q S).card = S.card := by
  have : (blocks M q S).image Fin.val = S.image (· / q) := by
    ext x
    simp only [blocks, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨y, hy, hb⟩, rfl⟩
      exact ⟨y, hy, hb⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y / q, Nat.div_lt_of_lt_mul (by
        have := mem_range.1 (hS.1 hy); rwa [mul_comm] at this)⟩, ⟨y, hy, rfl⟩, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, this, card_image_of_injOn hS.2]

theorem isSpread_pick (hq : 0 < q) (j : Fin M → Fin q) (B : Finset (Fin M)) :
    IsSpread M q ((B.image Fin.val).image (pick j)) := by
  constructor
  · intro x hx
    simp only [mem_image, exists_exists_and_eq_and] at hx
    obtain ⟨b, -, rfl⟩ := hx
    rw [mem_range, pick_val]
    have h1 : q * (b + 1) ≤ q * M := Nat.mul_le_mul_left _ b.2
    have := (j b).2
    rw [mul_add, mul_one] at h1
    rw [mul_comm M]
    omega
  · intro x hx y hy hxy
    simp only [coe_image, Set.mem_image, exists_exists_and_eq_and] at hx hy
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, rfl⟩ := hy
    simp only [pick_div hq] at hxy
    rw [hxy]

theorem blocks_pick (hq : 0 < q) (j : Fin M → Fin q) (B : Finset (Fin M)) :
    blocks M q ((B.image Fin.val).image (pick j)) = B := by
  ext b
  simp only [blocks, mem_filter, mem_univ, true_and, mem_image, exists_exists_and_eq_and,
    pick_div hq]
  exact ⟨fun ⟨b', h, e⟩ ↦ Fin.ext e ▸ h, fun h ↦ ⟨b, h, rfl⟩⟩

/-- Every spread set that meets the blocks `B` comes from `q ^ (M - |B|)` choices of positions. -/
theorem card_pick_eq (hq : 0 < q) {S : Finset ℕ} (hS : IsSpread M q S) :
    (univ.filter fun j : Fin M → Fin q ↦
      ((blocks M q S).image Fin.val).image (pick j) = S).card * q ^ S.card = q ^ M := by
  let B := blocks M q S
  let t (b : Fin M) : Finset (Fin q) := univ.filter fun i ↦ b ∈ B → q * b + i ∈ S
  have e : (univ.filter fun j : Fin M → Fin q ↦ (B.image Fin.val).image (pick j) = S)
      = Fintype.piFinset t := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · intro h b hb
      rw [← pick_val, ← h]
      exact mem_image_of_mem _ (mem_image_of_mem _ hb)
    · intro h
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [mem_image, exists_exists_and_eq_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        rw [pick_val]
        exact h b hb
      · rw [card_image_of_injective _ (pick_strictMono hq j).injective,
          card_image_of_injective _ Fin.val_injective, card_blocks hS]
  have ht (b : Fin M) : (t b).card = if b ∈ B then 1 else q := by
    split_ifs with hb
    · obtain ⟨x, hx, hxb⟩ := (mem_filter.1 hb).2
      rw [card_eq_one]
      refine ⟨⟨x % q, Nat.mod_lt _ hq⟩, ?_⟩
      ext i
      simp only [t, hb, true_imp_iff, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      constructor
      · intro hi
        have : q * b + i = x := hS.2 hi hx (by
          simp only [Nat.mul_add_div hq, Nat.div_eq_of_lt i.2, add_zero, hxb])
        rw [← this, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      · intro hi
        rw [hi, ← hxb, Nat.div_add_mod]
        exact hx
    · simp [t, hb]
  rw [e, Fintype.card_piFinset, prod_congr rfl fun b _ ↦ ht b, prod_ite, prod_const_one, one_mul,
    prod_const, ← pow_add, ← card_blocks hS]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun b ↦ b ∈ B)
  rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at this
  simp only [B] at this ⊢
  omega

/-- The sum over the spread sets, by blocks and positions. -/
theorem IsKernel.spreadSum_round (h : IsKernel m K φ) (hq : 0 < q) (ω : ℕ → ℝ) :
    spreadSum (fun S ω ↦ φ S (Petal.round L ω)) M q ω
      = countPoly φ q (blockCount L M q ω) := by
  classical
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have counts (B : Finset (Fin M)) :
      ∑ j : Fin M → Fin q, cellKernel φ B (fun b ↦ loopCell L ω (q * b + j b))
        = ∑ c, cellKernel φ B c * ∏ b, blockCount L M q ω b (c b) := by
    rw [← sum_fiberwise univ fun (j : Fin M → Fin q) (b : Fin M) ↦ loopCell L ω (q * b + j b)]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (univ.filter fun j : Fin M → Fin q ↦ (fun b ↦ loopCell L ω (q * b + j b)) = c)
        = Fintype.piFinset fun b : Fin M ↦
          univ.filter fun i : Fin q ↦ loopCell L ω (q * b + i) = c b := by
      ext j
      simp [funext_iff]
    rw [this, Fintype.card_piFinset]
    push_cast
    rfl
  have fibre (B : Finset (Fin M)) :
      (q : ℝ) ^ B.card / (q : ℝ) ^ M *
        ∑ j : Fin M → Fin q, φ ((B.image Fin.val).image (pick j)) (Petal.round L ω)
      = ∑ S ∈ ((range (M * q)).powerset.filter fun S ↦ IsSpread M q S).filter
          fun S ↦ blocks M q S = B, φ S (Petal.round L ω) := by
    rw [← sum_fiberwise_of_maps_to (s := univ)
      (t := ((range (M * q)).powerset.filter fun S ↦ IsSpread M q S).filter
        fun S ↦ blocks M q S = B)
      (g := fun j : Fin M → Fin q ↦ (B.image Fin.val).image (pick j)), mul_sum]
    · refine sum_congr rfl fun S hS ↦ ?_
      rw [mem_filter, mem_filter] at hS
      rw [sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
      have h1 := card_pick_eq hq hS.1.2
      rw [hS.2] at h1
      have h2 : ((univ.filter fun j : Fin M → Fin q ↦
          (B.image Fin.val).image (pick j) = S).card : ℝ) * (q : ℝ) ^ S.card = (q : ℝ) ^ M := by
        exact_mod_cast h1
      rw [← hS.2, card_blocks hS.1.2, hS.2, ← h2]
      have : ((univ.filter fun j : Fin M → Fin q ↦
          (B.image Fin.val).image (pick j) = S).card : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact pow_ne_zero M hq' h2.symm
      field_simp
    · intro j _
      have := isSpread_pick hq j B
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 this.1, this⟩, blocks_pick hq j B⟩
  rw [spreadSum, countPoly, ← sum_fiberwise _ (blocks M q)]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [← fibre, ← counts]
  simp only [h.round_pick hq]

end Petal
