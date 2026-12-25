import PetalCount

/-!
# Centred counts

If a block has `q p + √q G` loops in each cell and `p` does not change when the strands of a loop
are exchanged, then the sum over the spread sets is `q ^ m` times a polynomial in `G` and `1 / √q`.
All larger powers of `q` cancel because of the reversal identity.
-/

namespace Petal

open Finset

variable {L M m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

/-- Exchange the strands of the loops in `U`. -/
def swapCells (U : Finset (Fin M)) (c : Fin M → Cell L) (b : Fin M) : Cell L :=
  if b ∈ U then (c b).swap else c b

theorem swapCells_involutive (U : Finset (Fin M)) :
    Function.Involutive (swapCells (L := L) U) := fun c ↦ by
  funext b
  unfold swapCells
  split_ifs <;> simp

theorem IsKernel.cellKernel_swap (h : IsKernel m K φ) (B U : Finset (Fin M))
    (c : Fin M → Cell L) :
    cellKernel φ B (swapCells U c)
      = φ (B.image Fin.val) (Petal.swap (U.image Fin.val) (config c)) := by
  refine h.congr _ _ _ fun a ha ha' ↦ ?_
  obtain ⟨b, -, hb⟩ := mem_image.1 ((mem_strands.1 ha).resolve_left ha').2
  have hU : (a - 1) / 2 ∈ U.image Fin.val ↔ b ∈ U := by
    rw [← hb]
    exact ⟨fun h ↦ by obtain ⟨b', h', e⟩ := mem_image.1 h; exact Fin.ext e ▸ h',
      mem_image_of_mem _⟩
  have h1 (h2 : a % 2 = 1) : (a + 1 - 1) / 2 = b := by omega
  have h1' (h2 : ¬a % 2 = 1) : (a - 1 - 1) / 2 = b := by omega
  unfold Petal.swap swapCells
  by_cases hbU : b ∈ U
  · rw [if_pos ⟨ha', hU.2 hbU⟩]
    by_cases h2 : a % 2 = 1
    · rw [if_pos h2]
      simp only [config, ← hb, h1 h2, b.2, dite_true, Fin.eta, hbU, if_true, h2,
        show ¬(a + 1) % 2 = 1 by omega, if_false, Prod.fst_swap]
    · rw [if_neg h2]
      simp only [config, ← hb, h1' h2, b.2, dite_true, Fin.eta, hbU, if_true, h2,
        show (a - 1) % 2 = 1 by omega, if_false, Prod.snd_swap]
  · rw [if_neg fun h ↦ hbU (hU.1 h.2)]
    simp only [config, ← hb, b.2, dite_true, Fin.eta, hbU, if_false]

/-- The sum over the cells, with the factors `G` for the blocks in `A` and `p` for the others. -/
noncomputable def mixed (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (p : Cell L → ℝ) (B A : Finset (Fin M))
    (G : Fin M → Cell L → ℝ) : ℝ :=
  ∑ c, cellKernel φ B c * ((∏ b ∈ A, G b (c b)) * ∏ b ∈ univ \ A, p (c b))

/-- The mixed sums vanish if too many blocks carry the symmetric factor `p`. -/
theorem IsKernel.mixed_eq_zero (h : IsKernel m K φ) {p : Cell L → ℝ} (hp : ∀ d, p d.swap = p d)
    {B A : Finset (Fin M)} (hBA : 2 * m < B.card + (B \ A).card) (G : Fin M → Cell L → ℝ) :
    mixed φ p B A G = 0 := by
  let w (c : Fin M → Cell L) : ℝ := (∏ b ∈ A, G b (c b)) * ∏ b ∈ univ \ A, p (c b)
  have hw {U : Finset (Fin M)} (hU : U ⊆ B \ A) (c : Fin M → Cell L) : w (swapCells U c) = w c := by
    simp only [w]
    congr 1
    · refine prod_congr rfl fun b hb ↦ ?_
      rw [swapCells, if_neg fun h ↦ (mem_sdiff.1 (hU h)).2 hb]
    · refine prod_congr rfl fun b _ ↦ ?_
      unfold swapCells
      split_ifs
      · exact hp _
      · rfl
  have e (U) (hU : U ∈ (B \ A).powerset) : mixed φ p B A G
      = ∑ c, φ (B.image Fin.val) (Petal.swap (U.image Fin.val) (config c)) * w c := by
    rw [mixed, ← Equiv.sum_comp (swapCells_involutive (L := L) U).toPerm]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [Function.Involutive.coe_toPerm, h.cellKernel_swap]
    exact congrArg _ (hw (mem_powerset.1 hU) c)
  have key : ∑ U ∈ (B \ A).powerset, mixed φ p B A G = 0 := by
    rw [sum_congr rfl e, sum_comm]
    refine sum_eq_zero fun c _ ↦ ?_
    rw [← sum_mul]
    have hs := h.swap (S := B.image Fin.val) (R := (B \ A).image Fin.val)
      (image_subset_image sdiff_subset) (by
        rwa [card_image_of_injective _ Fin.val_injective,
          card_image_of_injective _ Fin.val_injective]) (config c)
    rw [powerset_image, sum_image fun _ _ _ _ h ↦ image_injective Fin.val_injective h] at hs
    rw [hs, zero_mul]
  rw [sum_const, smul_eq_zero] at key
  exact key.resolve_left (by simp)

/-- The limit polynomial in the normalized counts `G` and in `ε = 1 / √q`. -/
noncomputable def limitPoly (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (m : ℕ) (p : Cell L → ℝ) (ε : ℝ)
    (G : Fin M → Cell L → ℝ) : ℝ :=
  ∑ B : Finset (Fin M), ∑ A : Finset (Fin M),
    if B.card + (B \ A).card ≤ 2 * m then
      ε ^ (A.card + 2 * m - 2 * B.card) * mixed φ p B A G else 0

theorem continuous_limitPoly (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (m : ℕ) (p : Cell L → ℝ) :
    Continuous fun x : (Fin M → Cell L → ℝ) × ℝ ↦ limitPoly φ m p x.2 x.1 := by
  unfold limitPoly mixed
  refine continuous_finsetSum _ fun B _ ↦ continuous_finsetSum _ fun A _ ↦ ?_
  split_ifs
  · fun_prop
  · exact continuous_const

/-- The sum over the spread sets in terms of the normalized counts. -/
theorem IsKernel.countPoly_eq (h : IsKernel m K φ) {p : Cell L → ℝ} (hp : ∀ d, p d.swap = p d)
    {q : ℕ} (hq : 0 < q) (G : Fin M → Cell L → ℝ) :
    countPoly φ q (fun b d ↦ √q * G b d + q * p d)
      = (q : ℝ) ^ m * limitPoly φ m p (√q)⁻¹ G := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hs2 : (q : ℝ) = √(q : ℝ) ^ 2 := (Real.sq_sqrt hq0.le).symm
  rw [countPoly, limitPoly, mul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  have expand (c : Fin M → Cell L) : cellKernel φ B c * ∏ b, (√q * G b (c b) + q * p (c b))
      = ∑ A : Finset (Fin M), √q ^ A.card * (q : ℝ) ^ (univ \ A).card *
        (cellKernel φ B c * ((∏ b ∈ A, G b (c b)) * ∏ b ∈ univ \ A, p (c b))) := by
    rw [prod_add, powerset_univ, mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
    ring
  rw [sum_congr rfl fun c _ ↦ expand c, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← mul_sum, ← mixed]
  split_ifs with hBA
  · have h1 : (univ \ A).card + A.card = M := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    have h2 : 2 * B.card ≤ A.card + 2 * m := by
      have := card_sdiff_add_card_inter B A
      have := card_le_card (inter_subset_right (s₁ := B) (s₂ := A))
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
    rw [he, Nat.add_sub_cancel_left]
    have hqM : (q : ℝ) ^ M = (q : ℝ) ^ (univ \ A).card * (q : ℝ) ^ A.card := by rw [← pow_add, h1]
    have hqB : (q : ℝ) ^ B.card * √q ^ e = √q ^ A.card * (q : ℝ) ^ m := by
      conv_lhs => rw [hs2]
      conv_rhs => rw [hs2]
      rw [Real.sqrt_sq hs.le, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, he]
    have hqA : (q : ℝ) ^ A.card = √q ^ A.card * √q ^ A.card := by
      rw [← mul_pow, Real.mul_self_sqrt hq0.le]
    have key : (q : ℝ) ^ B.card / (q : ℝ) ^ M * (√q ^ A.card * (q : ℝ) ^ (univ \ A).card)
        = (q : ℝ) ^ m * (√q)⁻¹ ^ e := by
      rw [hqM, hqA, inv_pow]
      field_simp
      linear_combination hqB
    linear_combination mixed φ p B A G * key
  · rw [h.mixed_eq_zero hp (not_le.1 hBA), mul_zero, mul_zero, mul_zero]

end Petal
