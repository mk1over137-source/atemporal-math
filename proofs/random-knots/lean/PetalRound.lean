import PetalSquare

/-!
# Rounding the heights

The heights are rounded to `L + 1` values. A kernel changes only if two of its heights are
rounded to the same value, which has probability at most a constant over `L`.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory

/-- The cell of a height. -/
noncomputable def cell (L : ℕ) (x : ℝ) : ℕ := min ⌊L * x⌋₊ L

theorem cell_mono (L : ℕ) : Monotone (cell L) := fun _ _ h ↦
  min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left h L.cast_nonneg))

theorem measurable_cell (L : ℕ) : Measurable (cell L) := (cell_mono L).measurable

/-- Round all heights. -/
noncomputable def round (L : ℕ) (ω : ℕ → ℝ) (a : ℕ) : ℝ := cell L (ω a)

theorem measurable_round (L : ℕ) : Measurable (round L) :=
  measurable_pi_iff.2 fun a ↦
    (measurable_of_countable _).comp ((measurable_cell L).comp (measurable_pi_apply a))

theorem swap_round (L : ℕ) (U : Finset ℕ) (ω : ℕ → ℝ) :
    swap U (round L ω) = round L (swap U ω) := by
  rw [swap_eq_comp, swap_eq_comp]
  rfl

variable {m : ℕ} {K : ℝ} {φ ψ : Finset ℕ → (ℕ → ℝ) → ℝ}

theorem IsKernel.round (h : IsKernel m K φ) (L : ℕ) :
    IsKernel m K fun S ω ↦ φ S (Petal.round L ω) where
  measurable S := (h.measurable S).comp (measurable_round L)
  congr S ω ω' H := h.congr S _ _ fun a ha ha' ↦ by simp only [Petal.round, H a ha ha']
  bound S ω := h.bound S _
  image hf S ω := h.image hf S _
  swap hRS hS ω := by simpa only [swap_round] using h.swap hRS hS (Petal.round L ω)

theorem IsKernel.sub (h : IsKernel m K φ) (h' : IsKernel m K ψ) :
    IsKernel m (2 * K) fun S ω ↦ φ S ω - ψ S ω where
  measurable S := (h.measurable S).sub (h'.measurable S)
  congr S ω ω' H := by simp only [h.congr S ω ω' H, h'.congr S ω ω' H]
  bound S ω := (abs_sub _ _).trans (by linarith [h.bound S ω, h'.bound S ω])
  image hf S ω := by simp only [h.image hf, h'.image hf]
  swap hRS hS ω := by simp only [sum_sub_distrib, h.swap hRS hS, h'.swap hRS hS, sub_zero]

/-- A kernel vanishes on more than `2 m` loops. -/
theorem IsKernel.eq_zero (h : IsKernel m K φ) {S : Finset ℕ} (hS : 2 * m < S.card) (ω : ℕ → ℝ) :
    φ S ω = 0 := by
  have := h.swap (empty_subset S) (by simpa using hS) ω
  rw [powerset_empty, sum_singleton] at this
  rwa [← h.swap_eq (disjoint_empty_left S)]

/-- Two independent heights are rounded to the same value with probability at most `1 / L`. -/
theorem law_tie_le {L : ℕ} (hL : 0 < L) {a b : ℕ} (hab : a ≠ b) :
    law.real {ω | cell L (ω a) = cell L (ω b)} ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : MeasurableSet {p : ℝ × ℝ | cell L p.1 = cell L p.2} :=
    measurableSet_eq_fun ((measurable_cell L).comp measurable_fst)
      ((measurable_cell L).comp measurable_snd)
  have hm : Measurable fun ω : ℕ → ℝ ↦ (ω a, ω b) := by fun_prop
  have e : law {ω | cell L (ω a) = cell L (ω b)}
      = (unif.prod unif) {p | cell L p.1 = cell L p.2} := by
    rw [← Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ unif) hab, Measure.map_apply hm hs]
    rfl
  have bound (x : ℝ) :
      unif (Prod.mk x ⁻¹' {p | cell L p.1 = cell L p.2}) ≤ ENNReal.ofReal (1 / L) := by
    rw [unif, Measure.restrict_apply (measurable_prodMk_left hs)]
    have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | cell L p.1 = cell L p.2} ∩ Set.Icc 0 1 ⊆
        Set.Icc (cell L x / L : ℝ) ((cell L x + 1) / L) := by
      rintro y ⟨hy, hy0, hy1⟩
      have hy : cell L x = cell L y := hy
      have h1 := Nat.floor_le (mul_nonneg hL'.le hy0)
      have h2 := Nat.lt_floor_add_one ((L : ℝ) * y)
      rw [Set.mem_Icc, div_le_iff₀ hL', le_div_iff₀ hL', hy, mul_comm y]
      constructor
      · exact le_trans (by exact_mod_cast min_le_left _ _) h1
      · unfold cell
        rcases min_cases ⌊(L : ℝ) * y⌋₊ L with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · exact h2.le
        · nlinarith
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have : law {ω | cell L (ω a) = cell L (ω b)} ≤ ENNReal.ofReal (1 / L) := by
    rw [e, Measure.prod_apply hs]
    refine (lintegral_mono bound).trans ?_
    simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

/-- A kernel changes under rounding only if two heights fall into the same cell. -/
theorem IsOrderKernel.round_eq (h : IsOrderKernel m K φ) {L : ℕ} {S : Finset ℕ} {ω : ℕ → ℝ}
    (H : ∀ a ∈ strands S, a ≠ 0 → ∀ b ∈ strands S, b ≠ 0 → a ≠ b → cell L (ω a) ≠ cell L (ω b)) :
    φ S (Petal.round L ω) = φ S ω := by
  refine h.order S _ _ fun a ha ha' b hb hb' ↦ ?_
  unfold Petal.round
  rw [Nat.cast_lt]
  constructor
  · exact fun h ↦ (cell_mono L).reflect_lt h
  · intro hlt
    refine lt_of_le_of_ne (cell_mono L hlt.le) (H a ha ha' b hb hb' ?_)
    rintro rfl
    exact lt_irrefl _ hlt

/-- The error made by rounding. -/
theorem IsOrderKernel.integral_abs_sub_round_le (h : IsOrderKernel m K φ) {L : ℕ} (hL : 0 < L)
    (S : Finset ℕ) :
    ∫ ω, |φ S ω - φ S (Petal.round L ω)| ∂law ≤ 2 * K * (4 * m + 1) ^ 2 / L := by
  have hK := h.nonneg
  have hψ := h.toIsKernel.sub (h.toIsKernel.round L)
  by_cases hS : 2 * m < S.card
  · have h0 (ω) : φ S ω - φ S (Petal.round L ω) = 0 := hψ.eq_zero hS ω
    simp only [h0, abs_zero, integral_zero]
    positivity
  let D := (strands S).offDiag.filter fun p : ℕ × ℕ ↦ p.1 ≠ 0 ∧ p.2 ≠ 0
  let E (p : ℕ × ℕ) : Set (ℕ → ℝ) := {ω | cell L (ω p.1) = cell L (ω p.2)}
  have hE (p : ℕ × ℕ) : MeasurableSet (E p) :=
    measurableSet_eq_fun ((measurable_cell L).comp (measurable_pi_apply _))
      ((measurable_cell L).comp (measurable_pi_apply _))
  have hle (ω) : |φ S ω - φ S (Petal.round L ω)| ≤ ∑ p ∈ D, (E p).indicator (fun _ ↦ 2 * K) ω := by
    have hnn (p : ℕ × ℕ) (_ : p ∈ D) : 0 ≤ (E p).indicator (fun _ ↦ 2 * K) ω :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    by_cases H : ∃ p ∈ D, ω ∈ E p
    · obtain ⟨p, hp, hω⟩ := H
      calc _ ≤ 2 * K := hψ.bound S ω
        _ = (E p).indicator (fun _ ↦ 2 * K) ω := (Set.indicator_of_mem hω fun _ ↦ 2 * K).symm
        _ ≤ _ := single_le_sum (f := fun p ↦ (E p).indicator (fun _ ↦ 2 * K) ω) hnn hp
    · rw [h.round_eq, sub_self, abs_zero]
      · exact sum_nonneg hnn
      · intro a ha ha' b hb hb' hab hc
        exact H ⟨(a, b), mem_filter.2 ⟨mem_offDiag.2 ⟨ha, hb, hab⟩, ha', hb'⟩, hc⟩
  have hint (p : ℕ × ℕ) : Integrable ((E p).indicator fun _ ↦ 2 * K) law :=
    (integrable_const _).indicator (hE p)
  calc ∫ ω, |φ S ω - φ S (Petal.round L ω)| ∂law
      ≤ ∫ ω, ∑ p ∈ D, (E p).indicator (fun _ ↦ 2 * K) ω ∂law :=
        integral_mono (hψ.integrable S).abs (integrable_finsetSum _ fun p _ ↦ hint p) hle
    _ = ∑ p ∈ D, law.real (E p) * (2 * K) := by
        rw [integral_finsetSum _ fun p _ ↦ hint p]
        exact sum_congr rfl fun p _ ↦ by rw [integral_indicator_const _ (hE p), smul_eq_mul]
    _ ≤ D.card • (1 / L * (2 * K)) := by
        refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
        exact mul_le_mul_of_nonneg_right (law_tie_le hL (mem_offDiag.1 (mem_filter.1 hp).1).2.2)
          (by positivity)
    _ ≤ (4 * m + 1) ^ 2 * (1 / L * (2 * K)) := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : D.card ≤ (strands S).card ^ 2 := by
          refine (card_filter_le _ _).trans ?_
          rw [offDiag_card, sq]
          exact Nat.sub_le _ _
        have h2 : (strands S).card ≤ 4 * m + 1 := by rw [card_strands]; omega
        exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
    _ = 2 * K * (4 * m + 1) ^ 2 / L := by ring

end Petal
