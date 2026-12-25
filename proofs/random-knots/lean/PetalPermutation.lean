import PetalLimit

/-!
# Uniform permutations and independent heights

A uniformly random petal diagram has the ranks of its strands given by a uniform permutation. Moving
the top strand to the bottom shows that the strand `0` may be taken to be the lowest one, and
then the permutation of the other strands is the order of independent uniform heights.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory

variable {V : ∀ n, Choice (2 * n + 1) → ℝ} {m n : ℕ}

/-- The petal diagram of a permutation. -/
noncomputable def petal (π : Equiv.Perm (Fin (2 * n + 1))) : Choice (2 * n + 1) :=
  ofHeights fun i ↦ ((π i : ℕ) : ℝ)

/-- The petal diagram of the heights `ω`. -/
noncomputable def pattern (n : ℕ) (ω : ℕ → ℝ) : Choice (2 * n + 1) :=
  ofHeights fun i ↦ heights ω i

/-! ### Moving the top strand to the bottom -/

/-- Add `k` to all ranks. The ranks beyond the top come back at the bottom. -/
def raise (k : Fin (2 * n + 1)) : Equiv.Perm (Fin (2 * n + 1)) := Equiv.addRight k

theorem IsFiniteType.petal_rotate_one (hV : IsFiniteType m V) (π : Equiv.Perm (Fin (2 * n + 1))) :
    V n (petal (raise 1 * π)) = V n (petal π) := by
  let i := π.symm (Fin.last _)
  have hi : π i = Fin.last _ := π.apply_symm_apply _
  have hlt (j) (hj : j ≠ i) : (π j : ℕ) < 2 * n :=
    lt_of_le_of_ne (Nat.lt_succ_iff.1 (π j).2) fun h ↦
      hj (π.injective (Fin.ext (by rw [h, hi]; rfl)))
  let h' (j : Fin (2 * n + 1)) : ℝ := if j = i then -1 else ((π j : ℕ) : ℝ)
  have h1 : V n (petal π) = V n (ofHeights h') := by
    refine hV.rotate n _ h' (fun a b hab ↦ π.injective (Fin.ext (Nat.cast_injective hab))) i
      (fun j hj ↦ ?_) (fun j hj ↦ ?_) fun j hj ↦ if_neg hj
    · rw [hi]
      exact_mod_cast hlt j hj
    · simp only [h', if_true, if_neg hj]
      linarith [((π j : ℕ).cast_nonneg : (0 : ℝ) ≤ (π j : ℕ))]
  rw [h1]
  congr 1
  refine ofHeights_congr fun a b ↦ ?_
  have hr (j : Fin (2 * n + 1)) : (((raise 1 * π : Equiv.Perm _) j : Fin (2 * n + 1)) : ℕ)
      = if j = i then 0 else (π j : ℕ) + 1 := by
    rw [Equiv.Perm.mul_apply, raise, Equiv.coe_addRight, Fin.val_add_one]
    refine if_congr ?_ rfl rfl
    rw [← hi, π.injective.eq_iff]
  rw [hr, hr]
  simp only [h']
  by_cases ha : a = i <;> by_cases hb : b = i
  · simp [ha, hb]
  · simp only [ha, hb, if_true, if_false]
    refine iff_of_true (Nat.cast_lt.2 (Nat.succ_pos _)) ?_
    linarith [((π b : ℕ).cast_nonneg : (0 : ℝ) ≤ (π b : ℕ))]
  · simp only [ha, hb, if_true, if_false]
    refine iff_of_false (by push_cast; linarith [((π a : ℕ).cast_nonneg : (0 : ℝ) ≤ (π a : ℕ))]) ?_
    linarith [((π a : ℕ).cast_nonneg : (0 : ℝ) ≤ (π a : ℕ))]
  · simp [ha, hb]

theorem IsFiniteType.petal_rotate (hV : IsFiniteType m V) (k : Fin (2 * n + 1))
    (π : Equiv.Perm (Fin (2 * n + 1))) : V n (petal (raise k * π)) = V n (petal π) := by
  have key (k : ℕ) : V n (petal (raise (Fin.ofNat (2 * n + 1) k) * π)) = V n (petal π) := by
    induction k with
    | zero =>
      congr 2
      ext i
      simp [raise]
    | succ k ih =>
      rw [← ih, ← hV.petal_rotate_one (raise (Fin.ofNat (2 * n + 1) k) * π), ← mul_assoc]
      congr 3
      ext i
      simp [raise, Fin.val_add, add_assoc]
  simpa using key k

/-- It suffices to sum over the permutations that fix `0`. -/
theorem IsFiniteType.sum_petal (hV : IsFiniteType m V) (g : ℝ → ℝ) :
    ∑ π : Equiv.Perm (Fin (2 * n + 1)), g (V n (petal π))
      = (2 * n + 1) * ∑ π : Equiv.Perm (Fin (2 * n + 1)) with π 0 = 0, g (V n (petal π)) := by
  rw [← sum_fiberwise univ fun π : Equiv.Perm (Fin (2 * n + 1)) ↦ π 0]
  have e (k : Fin (2 * n + 1)) : ∑ π : Equiv.Perm (Fin (2 * n + 1)) with π 0 = k, g (V n (petal π))
      = ∑ π : Equiv.Perm (Fin (2 * n + 1)) with π 0 = 0, g (V n (petal π)) := by
    refine sum_equiv (Equiv.mulLeft (raise (-k))) (fun π ↦ ?_) fun π _ ↦ ?_
    · simp [raise, Equiv.Perm.mul_apply, add_neg_eq_zero]
    · rw [Equiv.coe_mulLeft, hV.petal_rotate]
  rw [sum_congr rfl fun k _ ↦ e k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-! ### Independent heights -/

theorem strands_range (n : ℕ) : strands (range n) = range (2 * n + 1) := by
  ext a
  rw [mem_strands, mem_range, mem_range]
  omega

/-- The heights are distinct almost surely. -/
theorem ae_injective : ∀ᵐ ω ∂law, Function.Injective (heights ω) := by
  have h (a b : ℕ) (hab : a ≠ b) : ∀ᵐ ω ∂law, ω a ≠ ω b := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have h1 (L : ℕ) : law.real {ω | ω a = ω b} ≤ 1 / ((L : ℝ) + 1) := by
      have hsub : {ω : ℕ → ℝ | ω a = ω b} ⊆ {ω | cell (L + 1) (ω a) = cell (L + 1) (ω b)} :=
        fun ω hω ↦ congrArg (cell (L + 1)) hω
      exact (measureReal_mono hsub).trans
        ((law_tie_le L.succ_pos hab).trans_eq (by push_cast; rfl))
    have h2 : law.real {ω | ω a = ω b} ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h1
    exact (measureReal_eq_zero_iff).1 (le_antisymm h2 measureReal_nonneg)
  have h' : ∀ᵐ ω ∂law, ∀ a b : ℕ, a ≠ b → ω a ≠ ω b :=
    ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ by
      by_cases hab : a = b
      · exact .of_forall fun _ hne ↦ absurd hab hne
      · filter_upwards [h a b hab] with ω hω _ using hω
  filter_upwards [h'] with ω hω a b hab
  by_contra hne
  unfold heights at hab
  split_ifs at hab with ha hb hb
  · omega
  · linarith [Real.exp_pos (ω b)]
  · linarith [Real.exp_pos (ω a)]
  · exact hω a b hne (Real.exp_injective hab)

/-- The total of the loop sums is the value of the invariant. -/
theorem total_loopSum {ω : ℕ → ℝ} (hω : Function.Injective (heights ω)) :
    total (loopSum V) n ω = V n (pattern n ω) := by
  rw [total, sum_loopSum hω.injOn, value_eq (n := n) (by rw [card_strands, card_range])]
  congr 1
  have : (fun i : Fin (2 * n + 1) ↦ (i : ℕ)) = (strands (range n)).orderEmbOfFin
      (by rw [card_strands, card_range]) :=
    orderEmbOfFin_unique _ (fun i ↦ by rw [strands_range]; exact mem_range.2 i.2)
      fun _ _ h ↦ h
  rw [← this]
  rfl

theorem measurable_pattern (n : ℕ) : Measurable (pattern n) := by
  refine measurable_pi_iff.2 fun p ↦ measurable_to_bool ?_
  convert! measurableSet_lt ((measurable_pi_apply (p.1.2 : ℕ)).comp measurable_heights)
    ((measurable_pi_apply (p.1.1 : ℕ)).comp measurable_heights) using 1
  ext ω
  simp [pattern, ofHeights]

/-- Extend a permutation of the strands by the identity. -/
def extend (σ : Equiv.Perm (Fin (2 * n + 1))) (a : ℕ) : ℕ :=
  if h : a < 2 * n + 1 then σ ⟨a, h⟩ else a

theorem extend_injective (σ : Equiv.Perm (Fin (2 * n + 1))) : Function.Injective (extend σ) := by
  intro a b hab
  unfold extend at hab
  split_ifs at hab with ha hb hb
  · simpa using σ.injective (Fin.ext hab)
  · have := (σ ⟨a, ha⟩).2; omega
  · have := (σ ⟨b, hb⟩).2; omega
  · exact hab

theorem heights_extend {σ : Equiv.Perm (Fin (2 * n + 1))} (hσ : σ 0 = 0) (ω : ℕ → ℝ)
    (i : Fin (2 * n + 1)) : heights (ω ∘ extend σ) i = heights ω (σ i) := by
  have e : extend σ i = σ i := by rw [extend, dif_pos i.2]
  by_cases hi : i = 0
  · subst hi
    simp [heights, hσ]
  · have h1 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    have h2 : (σ i : ℕ) ≠ 0 := fun h ↦ hi (σ.injective (by rw [hσ]; exact Fin.ext h))
    simp [heights, h1, h2, e]

/-- Permuting distinct heights runs through all petal diagrams whose lowest strand is `0`. -/
theorem sum_pattern (F : Choice (2 * n + 1) → ℝ) {ω : ℕ → ℝ} (hω : Function.Injective (heights ω)) :
    ∑ σ : Equiv.Perm (Fin (2 * n + 1)) with σ 0 = 0, F (pattern n (ω ∘ extend σ))
      = ∑ σ : Equiv.Perm (Fin (2 * n + 1)) with σ 0 = 0, F (petal σ) := by
  let h (i : Fin (2 * n + 1)) : ℝ := heights ω i
  have hinj : Function.Injective h := fun a b hab ↦ Fin.ext (hω hab)
  let τ : Equiv.Perm (Fin (2 * n + 1)) := (Tuple.sort h)⁻¹
  have hs : StrictMono (h ∘ Tuple.sort h) :=
    (Tuple.monotone_sort h).strictMono_of_injective (hinj.comp (Tuple.sort h).injective)
  have hτ (i j) : h i < h j ↔ τ i < τ j := by
    rw [← hs.lt_iff_lt]
    simp [τ]
  have hτ0 : τ 0 = 0 := by
    by_contra hne
    let j := τ.symm 0
    have hj : τ j = 0 := τ.apply_symm_apply 0
    have hj0 : j ≠ 0 := fun h ↦ hne (h ▸ hj)
    have h1 : h 0 < h j := by
      have : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp only [h, heights, Fin.val_zero, if_true, this, if_false]
      linarith [Real.exp_pos (ω j)]
    have := (hτ 0 j).1 h1
    rw [hj] at this
    exact absurd this (Fin.not_lt_zero _)
  refine sum_equiv (Equiv.mulLeft τ) (fun σ ↦ ?_) fun σ hσ ↦ ?_
  · simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    exact ⟨fun h ↦ by rw [h, hτ0], fun h ↦ τ.injective (by rw [h, hτ0])⟩
  · congr 1
    rw [pattern, petal]
    refine ofHeights_congr fun a b ↦ ?_
    rw [heights_extend (mem_filter.1 hσ).2, heights_extend (mem_filter.1 hσ).2, Nat.cast_lt]
    exact hτ (σ a) (σ b)

theorem integral_pattern (F : Choice (2 * n + 1) → ℝ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (2 * n + 1)) ↦ σ 0 = 0).card : ℝ)
      * ∫ ω, F (pattern n ω) ∂law
      = ∑ σ : Equiv.Perm (Fin (2 * n + 1)) with σ 0 = 0, F (petal σ) := by
  have hF : Measurable fun ω ↦ F (pattern n ω) :=
    (measurable_of_countable F).comp (measurable_pattern n)
  have hint (f : ℕ → ℕ) : Integrable (fun ω : ℕ → ℝ ↦ F (pattern n (ω ∘ f))) law := by
    refine .of_bound (hF.comp (measurable_comp f)).aestronglyMeasurable (∑ c, |F c|)
      (.of_forall fun ω ↦ ?_)
    exact single_le_sum (f := fun c ↦ |F c|) (fun _ _ ↦ abs_nonneg _) (mem_univ _)
  have e (σ : Equiv.Perm (Fin (2 * n + 1))) :
      ∫ ω, F (pattern n ω) ∂law = ∫ ω, F (pattern n (ω ∘ extend σ)) ∂law := by
    conv_lhs => rw [← law_map_comp (extend_injective σ)]
    rw [integral_map (measurable_comp _).aemeasurable hF.aestronglyMeasurable]
  rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl fun σ _ ↦ e σ,
    ← integral_finsetSum _ fun σ _ ↦ hint _]
  have : ∀ᵐ ω ∂law, ∑ σ : Equiv.Perm (Fin (2 * n + 1)) with σ 0 = 0, F (pattern n (ω ∘ extend σ))
      = ∑ σ : Equiv.Perm (Fin (2 * n + 1)) with σ 0 = 0, F (petal σ) := by
    filter_upwards [ae_injective] with ω hω using sum_pattern F hω
  rw [integral_congr_ae this]
  simp

/-- **Uniform petal diagrams.** The mean over all permutations is the mean over independent
heights. -/
theorem IsFiniteType.mean_petal (hV : IsFiniteType m V) (g : ℝ → ℝ) :
    (∑ π : Equiv.Perm (Fin (2 * n + 1)), g (V n (petal π))) / (2 * n + 1).factorial
      = ∫ ω, g (total (loopSum V) n ω) ∂law := by
  have h1 := hV.sum_petal (n := n) g
  have h2 := hV.sum_petal (n := n) fun _ ↦ 1
  have h3 := integral_pattern (n := n) fun c ↦ g (V n c)
  have h4 : ∫ ω, g (total (loopSum V) n ω) ∂law = ∫ ω, g (V n (pattern n ω)) ∂law :=
    integral_congr_ae (by filter_upwards [ae_injective] with ω hω; rw [total_loopSum hω])
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_perm, Fintype.card_fin] at h2
  have h5 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [h4, div_eq_iff h5, h1, ← h3, h2]
  ring

end Petal
