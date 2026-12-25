import PetalSwap

/-!
# Kernels

For heights `ω` of the strands, `loopSum V S ω` is the alternating sum of the values of `V` over the
collections of loops in `S`. `IsKernel` collects the properties of this function that
the probabilistic part uses.
-/

namespace Petal

open Finset MeasureTheory

/-- The strand `0` is put below all others. -/
noncomputable def heights (ω : ℕ → ℝ) (a : ℕ) : ℝ := if a = 0 then -1 else Real.exp (ω a)

open Classical in
/-- The alternating sum over the collections of loops in `S`. It is zero if two heights agree. -/
noncomputable def loopSum (V : ∀ n, Choice (2 * n + 1) → ℝ) (S : Finset ℕ) (ω : ℕ → ℝ) : ℝ :=
  if Set.InjOn (heights ω) (strands S) then
    mobius (fun T ↦ value V (strands T) (heights ω)) S else 0

/-- The properties of the alternating sums over loops that the limit law needs. -/
structure IsKernel (m : ℕ) (K : ℝ) (φ : Finset ℕ → (ℕ → ℝ) → ℝ) : Prop where
  /-- The sums are measurable. -/
  measurable (S : Finset ℕ) : Measurable (φ S)
  /-- The sum depends only on the heights in `S`. -/
  congr (S : Finset ℕ) (ω ω' : ℕ → ℝ) (h : ∀ a ∈ strands S, a ≠ 0 → ω a = ω' a) : φ S ω = φ S ω'
  /-- The sums are bounded. -/
  bound (S : Finset ℕ) (ω : ℕ → ℝ) : |φ S ω| ≤ K
  /-- Loops can be renamed. -/
  image {f : ℕ → ℕ} (hf : StrictMono f) (S : Finset ℕ) (ω : ℕ → ℝ) :
    φ (S.image f) ω = φ S (ω ∘ lift f)
  /-- Symmetrizing the loops in `R` gives zero if there are many of them. -/
  swap {S R : Finset ℕ} (hRS : R ⊆ S) (hS : 2 * m < S.card + R.card) (ω : ℕ → ℝ) :
    ∑ U ∈ R.powerset, φ S (swap U ω) = 0

/-- A kernel that depends only on the order of the heights. -/
structure IsOrderKernel (m : ℕ) (K : ℝ) (φ : Finset ℕ → (ℕ → ℝ) → ℝ) : Prop
    extends IsKernel m K φ where
  /-- The sum depends only on the order of the heights in `S`. -/
  order (S : Finset ℕ) (ω ω' : ℕ → ℝ) (h : ∀ a ∈ strands S, a ≠ 0 → ∀ b ∈ strands S, b ≠ 0 →
    (ω a < ω b ↔ ω' a < ω' b)) : φ S ω = φ S ω'
  /-- The sum is zero if two heights agree. -/
  tie {S : Finset ℕ} {a b : ℕ} (ha : a ∈ strands S) (ha' : a ≠ 0) (hb : b ∈ strands S)
    (hb' : b ≠ 0) (hab : a ≠ b) (ω : ℕ → ℝ) (h : ω a = ω b) : φ S ω = 0

variable {V : ∀ n, Choice (2 * n + 1) → ℝ} {m : ℕ}

theorem heights_lt_iff {ω : ℕ → ℝ} {a b : ℕ} :
    heights ω a < heights ω b ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ ω a < ω b) := by
  unfold heights
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simpa [ha, hb] using (by linarith [Real.exp_pos (ω b)] : -1 < Real.exp (ω b))
  · simpa [ha, hb] using (by linarith [Real.exp_pos (ω a)] : -1 ≤ Real.exp (ω a))
  · simp [ha, hb]

theorem heights_injOn_iff {ω : ℕ → ℝ} {S : Finset ℕ} : Set.InjOn (heights ω) (strands S) ↔
    ∀ a ∈ strands S, a ≠ 0 → ∀ b ∈ strands S, b ≠ 0 → ω a = ω b → a = b := by
  unfold heights
  constructor
  · intro h a ha ha' b hb hb' hab
    exact h ha hb (by simp [ha', hb', hab])
  · intro h a ha b hb hab
    by_cases ha' : a = 0 <;> by_cases hb' : b = 0
    · omega
    · simp only [ha', hb', if_true, if_false] at hab
      linarith [Real.exp_pos (ω b)]
    · simp only [ha', hb', if_true, if_false] at hab
      linarith [Real.exp_pos (ω a)]
    · simp only [ha', hb', if_false] at hab
      exact h a ha ha' b hb hb' (Real.exp_injective hab)

theorem neg_one_le_heights (ω : ℕ → ℝ) (a : ℕ) : -1 ≤ heights ω a := by
  unfold heights
  split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (ω a)]

theorem swap_heights (U : Finset ℕ) (ω : ℕ → ℝ) : swap U (heights ω) = heights (swap U ω) := by
  funext a
  by_cases ha : a = 0
  · simp [swap, heights, ha]
  by_cases hU : (a - 1) / 2 ∈ U
  · by_cases h2 : a % 2 = 1
    · simp [swap, heights, ha, hU, h2]
    · have : a - 1 ≠ 0 := by omega
      simp only [swap, heights, if_pos (And.intro ha hU), if_neg h2, if_neg ha, if_neg this]
  · simp [swap, heights, ha, hU]

/-- The permutation of the strands that exchanges the two strands of each loop in `U`. -/
def swapStrand (U : Finset ℕ) (a : ℕ) : ℕ :=
  if a ≠ 0 ∧ (a - 1) / 2 ∈ U then (if a % 2 = 1 then a + 1 else a - 1) else a

theorem swapStrand_swapStrand (U : Finset ℕ) (a : ℕ) : swapStrand U (swapStrand U a) = a := by
  have h (b : ℕ) (hb : (b - 1) / 2 = (a - 1) / 2) : (b - 1) / 2 ∈ U ↔ (a - 1) / 2 ∈ U := by rw [hb]
  unfold swapStrand
  by_cases h1 : a ≠ 0 ∧ (a - 1) / 2 ∈ U
  · rw [if_pos h1]
    by_cases h2 : a % 2 = 1
    · rw [if_pos h2, if_pos ⟨by omega, (h _ (by omega)).2 h1.2⟩, if_neg (by omega)]
      omega
    · rw [if_neg h2, if_pos ⟨by omega, (h _ (by omega)).2 h1.2⟩, if_pos (by omega)]
      omega
  · rw [if_neg h1, if_neg h1]

theorem swap_eq_comp (U : Finset ℕ) (h : ℕ → ℝ) : swap U h = h ∘ swapStrand U := by
  funext a
  unfold swap swapStrand
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem swapStrand_mem {U S : Finset ℕ} {a : ℕ} (ha : a ∈ strands S) :
    swapStrand U a ∈ strands S := by
  rw [mem_strands] at ha ⊢
  rcases ha with rfl | ⟨h1, h2⟩
  · simp [swapStrand]
  · refine .inr ⟨?_, ?_⟩
    · unfold swapStrand; split_ifs <;> omega
    · convert h2 using 1
      unfold swapStrand; split_ifs <;> omega

theorem swapStrand_ne_zero {U : Finset ℕ} {a : ℕ} (ha : a ≠ 0) : swapStrand U a ≠ 0 := by
  unfold swapStrand; split_ifs <;> omega

theorem heights_swap_injOn {U S : Finset ℕ} {ω : ℕ → ℝ} :
    Set.InjOn (heights (swap U ω)) (strands S) ↔ Set.InjOn (heights ω) (strands S) := by
  have key {ω : ℕ → ℝ} (h : Set.InjOn (heights ω) (strands S)) :
      Set.InjOn (heights (swap U ω)) (strands S) := by
    rw [← swap_heights, swap_eq_comp]
    exact h.comp (Function.LeftInverse.injective (swapStrand_swapStrand U)).injOn
      fun a ha ↦ swapStrand_mem ha
  refine ⟨fun h ↦ ?_, key⟩
  have := key h
  rwa [swap_eq_comp, swap_eq_comp, Function.comp_assoc,
    show swapStrand U ∘ swapStrand U = id from funext (swapStrand_swapStrand U)] at this

/-- A bound for the invariant on small diagrams. -/
noncomputable def sizeBound (V : ∀ n, Choice (2 * n + 1) → ℝ) (m : ℕ) : ℝ :=
  2 ^ (2 * m) * ∑ n ∈ range (2 * m + 1), ∑ c, |V n c|

theorem abs_value_le {T : Finset ℕ} (hT : T.card ≤ 2 * m) (h : ℕ → ℝ) :
    |value V (strands T) h| ≤ ∑ n ∈ range (2 * m + 1), ∑ c, |V n c| := by
  rw [value_eq (card_strands T)]
  refine (single_le_sum (f := fun c ↦ |V T.card c|) (fun _ _ ↦ abs_nonneg _)
    (mem_univ _)).trans ?_
  exact single_le_sum (f := fun n ↦ ∑ c, |V n c|) (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mem_range.2 (by omega))

theorem measurable_heights : Measurable heights := by
  refine measurable_pi_iff.2 fun a ↦ ?_
  unfold heights
  split_ifs <;> fun_prop

theorem measurable_value (X : Finset ℕ) : Measurable (value V X) := by
  unfold value
  split_ifs with hX
  · have hg : Measurable fun h : ℕ → ℝ ↦ ofHeights (h ∘ X.orderEmbOfFin hX) := by
      refine measurable_pi_iff.2 fun p ↦ ?_
      refine measurable_to_bool ?_
      convert! measurableSet_lt
        (measurable_pi_apply (δ := ℕ) (X := fun _ ↦ ℝ) (X.orderEmbOfFin hX p.1.2))
        (measurable_pi_apply (X.orderEmbOfFin hX p.1.1)) using 1
      ext h
      simp [ofHeights]
    exact (measurable_of_countable (V ((X.card - 1) / 2))).comp hg
  · exact measurable_const

theorem measurableSet_injOn (S : Finset ℕ) :
    MeasurableSet {ω : ℕ → ℝ | Set.InjOn (heights ω) (strands S)} := by
  have : {ω : ℕ → ℝ | Set.InjOn (heights ω) (strands S)} = ⋂ a ∈ strands S, ⋂ b ∈ strands S,
      {ω | heights ω a = heights ω b → a = b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.InjOn, mem_coe]
  rw [this]
  refine measurableSet_biInter _ fun a _ ↦ measurableSet_biInter _ fun b _ ↦ ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, imp_false]
    exact (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_heights)
      ((measurable_pi_apply b).comp measurable_heights)).compl

theorem loopSum_order (V : ∀ n, Choice (2 * n + 1) → ℝ) (S : Finset ℕ) (ω ω' : ℕ → ℝ)
    (h : ∀ a ∈ strands S, a ≠ 0 → ∀ b ∈ strands S, b ≠ 0 → (ω a < ω b ↔ ω' a < ω' b)) :
    loopSum V S ω = loopSum V S ω' := by
  have h1 (a) (ha : a ∈ strands S) (b) (hb : b ∈ strands S) :
      heights ω a < heights ω b ↔ heights ω' a < heights ω' b := by
    rw [heights_lt_iff, heights_lt_iff]
    refine or_congr_right (and_congr_right fun ha' ↦ and_congr_right fun hb' ↦ ?_)
    exact h a ha ha' b hb hb'
  have h2 : Set.InjOn (heights ω) (strands S) ↔ Set.InjOn (heights ω') (strands S) := by
    have key (a) (ha : a ∈ strands S) (b) (hb : b ∈ strands S) :
        heights ω a = heights ω b ↔ heights ω' a = heights ω' b := by
      rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, h1 a ha b hb, h1 b hb a ha]
    exact forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ by rw [key a ha b hb]
  unfold loopSum
  simp only [h2]
  split_ifs
  · refine mobius_congr fun T hT ↦ value_congr fun a ha b hb ↦ ?_
    exact h1 a (strands_mono hT ha) b (strands_mono hT hb)
  · rfl

theorem IsFiniteType.isOrderKernel (hV : IsFiniteType m V) :
    IsOrderKernel m (sizeBound V m) (loopSum V) where
  measurable S := by
    classical
    refine Measurable.ite (measurableSet_injOn S) ?_ measurable_const
    unfold mobius
    exact Finset.measurable_sum _ fun T _ ↦
      ((measurable_value (strands T)).comp measurable_heights).const_mul _
  order := loopSum_order V
  congr S ω ω' h := loopSum_order V S ω ω' fun a ha ha' b hb hb' ↦ by rw [h a ha ha', h b hb hb']
  bound S ω := by
    have h0 : 0 ≤ ∑ n ∈ range (2 * m + 1), ∑ c, |V n c| :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : 0 ≤ sizeBound V m := mul_nonneg (by positivity) h0
    unfold loopSum
    split_ifs with hinj
    · by_cases hS : 2 * m < S.card
      · rw [hV.mobius_value_eq_zero (neg_one_le_heights ω) hinj hS, abs_zero]
        exact h1
      · refine (abs_mobius_le fun T hT ↦ abs_value_le (m := m)
          ((card_le_card hT).trans (not_lt.1 hS)) _).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (not_lt.1 hS)) h0
    · simpa using h1
  image {f} hf S ω := by
    have e : heights ω ∘ lift f = heights (ω ∘ lift f) := by
      funext a
      by_cases ha : a = 0
      · simp [heights, lift, ha]
      · simp [heights, lift, ha]
    have h1 : Set.InjOn (heights ω) (strands (S.image f)) ↔
        Set.InjOn (heights (ω ∘ lift f)) (strands S) := by
      rw [strands_image, coe_image, ← e]
      exact (lift_strictMono hf).injective.injOn.comp_iff.symm
    unfold loopSum
    simp only [h1]
    split_ifs
    · rw [mobius_image _ hf.injective.injOn]
      exact mobius_congr fun T _ ↦ by rw [value_strands_image hf, e]
    · rfl
  swap {S R} hRS hS ω := by
    unfold loopSum
    simp only [heights_swap_injOn]
    split_ifs with hinj
    · simp only [← swap_heights]
      exact hV.sum_mobius_swap (neg_one_le_heights ω) hRS hinj hS
    · simp
  tie {S a b} ha ha' hb hb' hab ω h := by
    unfold loopSum
    rw [if_neg]
    intro hinj
    exact hab (heights_injOn_iff.1 hinj a ha ha' b hb hb' h)

/-- Without coincidences, the alternating sums add up to the value of the invariant. -/
theorem sum_loopSum {ω : ℕ → ℝ} {X : Finset ℕ} (hω : Set.InjOn (heights ω) (strands X)) :
    ∑ S ∈ X.powerset, loopSum V S ω = value V (strands X) (heights ω) := by
  rw [← sum_mobius (fun T ↦ value V (strands T) (heights ω)) X]
  exact sum_congr rfl fun S hS ↦ if_pos (hω.mono (strands_mono (mem_powerset.1 hS)))

end Petal
