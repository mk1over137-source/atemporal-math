import PetalCentre
import PetalClt

/-!
# The limit law of the block sums

For a fixed number `M` of blocks and a fixed rounding, the sum over the spread sets divided by
`n ^ m` converges in law.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {L M q m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

theorem law_map_inj {α : Type*} {e : α → ℕ} (he : Function.Injective e) :
    law.map (fun ω i ↦ ω (e i)) = Measure.infinitePi fun _ : α ↦ unif :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ unif) he

/-- The cell of a pair of heights. -/
noncomputable def pairCell (L : ℕ) (x y : ℝ) : Cell L :=
  (⟨cell L x, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨cell L y, Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem measurable_pairCell (L : ℕ) : Measurable fun x : ℝ × ℝ ↦ pairCell L x.1 x.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_to_countable' fun i ↦ by
      convert! ((measurable_cell L).comp measurable_fst) (measurableSet_singleton (i : ℕ)) using 1
      ext x
      simp [Fin.ext_iff]
  · exact measurable_to_countable' fun i ↦ by
      convert! ((measurable_cell L).comp measurable_snd) (measurableSet_singleton (i : ℕ)) using 1
      ext x
      simp [Fin.ext_iff]

theorem measurable_pairCell_comp {α : Type*} [MeasurableSpace α] (L : ℕ) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ pairCell L (f x) (g x) :=
  (measurable_pairCell L).comp (hf.prodMk hg)

theorem measurable_loopCell (L k : ℕ) : Measurable fun ω ↦ loopCell L ω k :=
  measurable_pairCell_comp L (measurable_pi_apply (2 * k + 1)) (measurable_pi_apply (2 * k + 2))

/-- The strands of the loops `f p.1`. -/
def strandOf {α : Type*} (f : α → ℕ) (p : α × Fin 2) : ℕ := 2 * f p.1 + 1 + p.2

theorem strandOf_injective {α : Type*} {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (strandOf f) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have h : 2 * f a + 1 + (s : ℕ) = 2 * f b + 1 + t := h
  have := s.2
  have := t.2
  have h1 : f a = f b := by omega
  have h2 : (s : ℕ) = t := by omega
  rw [hf h1, Fin.ext h2]

/-! ### The frequencies of the cells -/

/-- The probability of a cell. -/
noncomputable def freq (L : ℕ) (d : Cell L) : ℝ := law.real {ω | loopCell L ω 0 = d}

theorem measurableSet_loopCell (L k : ℕ) (d : Cell L) : MeasurableSet {ω | loopCell L ω k = d} :=
  measurable_loopCell L k (measurableSet_singleton d)

theorem freq_eq (L k : ℕ) (d : Cell L) : law.real {ω | loopCell L ω k = d} = freq L d := by
  have h : Function.Injective fun a ↦ a + 2 * k := add_left_injective _
  conv_rhs => rw [freq, ← law_map_comp h,
    map_measureReal_apply (measurable_comp _) (measurableSet_loopCell L 0 d)]
  have e (ω : ℕ → ℝ) : loopCell L (ω ∘ fun a ↦ a + 2 * k) 0 = loopCell L ω k := by
    change pairCell L (ω (2 * 0 + 1 + 2 * k)) (ω (2 * 0 + 2 + 2 * k))
      = pairCell L (ω (2 * k + 1)) (ω (2 * k + 2))
    congr 2 <;> ring
  simp only [Set.preimage_ofPred_eq, e]

theorem freq_swap (L : ℕ) (d : Cell L) : freq L d.swap = freq L d := by
  have h : Function.Injective (swapStrand {0}) :=
    Function.LeftInverse.injective (swapStrand_swapStrand _)
  conv_rhs => rw [freq, ← law_map_comp h,
    map_measureReal_apply (measurable_comp _) (measurableSet_loopCell L 0 d)]
  have e (ω : ℕ → ℝ) : loopCell L (ω ∘ swapStrand {0}) 0 = (loopCell L ω 0).swap := by
    simp only [loopCell, Function.comp_apply, Prod.swap_prod_mk,
      show swapStrand {0} (2 * 0 + 1) = 2 by rfl, show swapStrand {0} (2 * 0 + 2) = 1 by rfl]
  simp only [freq, Set.preimage_ofPred_eq, e, Prod.swap_eq_iff_eq_swap]

/-! ### Two ways to number the loops -/

/-- The counts of loops, for an arbitrary numbering of the loops. -/
noncomputable def tally (x : (Fin q × Fin M) × Fin 2 → ℝ) (b : Fin M) (d : Cell L) : ℝ :=
  ∑ i : Fin q, if pairCell L (x ((i, b), 0)) (x ((i, b), 1)) = d then 1 else 0

theorem measurable_tally : Measurable (tally (L := L) (M := M) (q := q)) := by
  refine measurable_pi_iff.2 fun b ↦ measurable_pi_iff.2 fun d ↦ ?_
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurable_pairCell_comp L (measurable_pi_apply _) (measurable_pi_apply _)
    (measurableSet_singleton d)

/-- The counts if the loops of the blocks take turns. -/
noncomputable def turnCount (L M q : ℕ) (ω : ℕ → ℝ) (b : Fin M) (d : Cell L) : ℝ :=
  ∑ i ∈ range q, if loopCell L ω (M * i + b) = d then 1 else 0

theorem blockCount_eq (ω : ℕ → ℝ) : blockCount L M q ω
    = tally fun p ↦ ω (strandOf (fun a : Fin q × Fin M ↦ q * a.2 + a.1) p) := by
  funext b d
  rw [blockCount, card_filter]
  push_cast
  rfl

theorem turnCount_eq (ω : ℕ → ℝ) : turnCount L M q ω
    = tally fun p ↦ ω (strandOf (fun a : Fin q × Fin M ↦ M * a.1 + a.2) p) := by
  funext b d
  rw [turnCount, sum_range]
  rfl

theorem turn_injective {M q : ℕ} :
    Function.Injective fun a : Fin q × Fin M ↦ M * (a.1 : ℕ) + a.2 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h : M * (i : ℕ) + b = M * j + c := h
  have hM : 0 < M := b.pos
  have h1 : (i : ℕ) = j := by
    have := congrArg (· / M) h
    simpa [Nat.mul_add_div hM, Nat.div_eq_of_lt b.2, Nat.div_eq_of_lt c.2] using this
  have h2 : (b : ℕ) = c := by rw [h1] at h; omega
  rw [Fin.ext h1, Fin.ext h2]

/-- Both numberings give counts with the same law. -/
theorem map_blockCount : law.map (blockCount L M q) = law.map (turnCount L M q) := by
  have h1 : Function.Injective fun a : Fin q × Fin M ↦ q * (a.2 : ℕ) + a.1 := by
    have := (turn_injective (M := q) (q := M)).comp Prod.swap_injective
    exact this
  have h2 := turn_injective (M := M) (q := q)
  have hm (e : (Fin q × Fin M) × Fin 2 → ℕ) : Measurable fun (ω : ℕ → ℝ) p ↦ ω (e p) := by fun_prop
  rw [show blockCount L M q = tally ∘ _ from funext blockCount_eq,
    show turnCount L M q = tally ∘ _ from funext turnCount_eq,
    ← Measure.map_map measurable_tally (hm _), ← Measure.map_map measurable_tally (hm _),
    law_map_inj (strandOf_injective h1), law_map_inj (strandOf_injective h2)]

theorem measurable_blockCount : Measurable (blockCount L M q) := by
  rw [show blockCount L M q = tally ∘ _ from funext blockCount_eq]
  exact measurable_tally.comp (by fun_prop)

theorem measurable_turnCount : Measurable (turnCount L M q) := by
  rw [show turnCount L M q = tally ∘ _ from funext turnCount_eq]
  exact measurable_tally.comp (by fun_prop)

/-! ### The central limit theorem for the counts -/

/-- The indicators of the cells for the `k`-th loop of every block. -/
noncomputable def turn (L M : ℕ) (k : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin M × Cell L) :=
  WithLp.toLp 2 fun x ↦ if loopCell L ω (M * k + x.1) = x.2 then 1 else 0

/-- The heights of the `k`-th loop of every block. -/
def turnHeights (M : ℕ) (k : ℕ) (ω : ℕ → ℝ) (p : Fin M × Fin 2) : ℝ :=
  ω (strandOf (fun a : Fin M ↦ M * k + a) p)

/-- The indicators as a function of the heights. -/
noncomputable def turnOf (L M : ℕ) (x : Fin M × Fin 2 → ℝ) : EuclideanSpace ℝ (Fin M × Cell L) :=
  WithLp.toLp 2 fun y ↦ if pairCell L (x (y.1, 0)) (x (y.1, 1)) = y.2 then 1 else 0

theorem measurable_turnOf : Measurable (turnOf L M) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun y ↦ ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurable_pairCell_comp L (measurable_pi_apply _) (measurable_pi_apply _)
    (measurableSet_singleton y.2)

theorem measurable_turnHeights (k : ℕ) : Measurable (turnHeights M k) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

theorem map_turnHeights (k : ℕ) :
    law.map (turnHeights M k) = Measure.infinitePi fun _ : Fin M × Fin 2 ↦ unif :=
  law_map_inj (strandOf_injective fun a b h ↦ by
    have h : M * k + (a : ℕ) = M * k + b := h
    exact Fin.ext (by omega))

theorem iIndepFun_turnHeights : iIndepFun (turnHeights M) law := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_turnHeights]
  simp only [map_turnHeights]
  rw [← Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin M × Fin 2) ↦ unif)]
  let e (p : ℕ × (Fin M × Fin 2)) : ℕ := strandOf (fun a : Fin M ↦ M * p.1 + a) p.2
  have he : Function.Injective e := by
    rintro ⟨k, a, s⟩ ⟨l, b, t⟩ h
    have h : 2 * (M * k + a) + 1 + (s : ℕ) = 2 * (M * l + b) + 1 + t := h
    have hs := s.2
    have ht := t.2
    have h2 : (s : ℕ) = t := by omega
    have h3 : M * k + a = M * l + b := by omega
    have hM : 0 < M := a.pos
    have h1 : k = l := by
      have := congrArg (· / M) h3
      simpa [Nat.mul_add_div hM, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2] using this
    have h4 : (a : ℕ) = b := by rw [h1] at h3; omega
    rw [h1, Fin.ext h4, Fin.ext h2]
  rw [← law_map_inj he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem turn_eq (k : ℕ) : turn L M k = turnOf L M ∘ turnHeights M k := rfl

theorem turn_apply (k : ℕ) (ω : ℕ → ℝ) (x : Fin M × Cell L) :
    turn L M k ω x = if loopCell L ω (M * k + x.1) = x.2 then 1 else 0 := rfl

theorem memLp_turn (k : ℕ) : MemLp (turn L M k) 2 law := by
  refine MemLp.of_bound (measurable_turnOf.comp (measurable_turnHeights k)).aestronglyMeasurable
    √(Fintype.card (Fin M × Cell L)) (.of_forall fun ω ↦ ?_)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((sum_le_card_nsmul _ _ 1 fun x _ ↦ ?_).trans_eq (by simp))
  rw [turn_apply]
  split_ifs <;> simp

theorem integral_turn (x : Fin M × Cell L) : (∫ ω, turn L M 0 ω ∂law) x = freq L x.2 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm
    ((memLp_turn (L := L) (M := M) 0).integrable (by norm_num))
  simp only [PiLp.proj_apply, turn_apply] at h
  rw [← h, ← freq_eq L (M * 0 + x.1) x.2,
    ← integral_indicator_one (measurableSet_loopCell L _ _)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [Set.indicator_apply]

/-- The normalized counts. -/
noncomputable def normCount (L M q : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin M × Cell L) :=
  (√q)⁻¹ • (∑ k ∈ range q, turn L M k ω - (q : ℝ) • ∫ ω, turn L M 0 ω ∂law)

theorem turnCount_eq_normCount (hq : 0 < q) (ω : ℕ → ℝ) :
    turnCount L M q ω = fun b d ↦ √q * normCount L M q ω (b, d) + q * freq L d := by
  have hs : √(q : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  funext b d
  simp only [normCount, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
    integral_turn, smul_eq_mul, turn_apply, turnCount]
  field_simp
  ring

/-- The normalized counts converge in law. -/
theorem exists_tendsto_normCount (L M : ℕ) :
    ∃ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin M × Cell L)),
      TendstoInDistribution (normCount L M) atTop id (fun _ ↦ law) (μ₀ : Measure _) := by
  refine exists_tendstoInDistribution (memLp_turn 0) ?_ fun k ↦ ?_
  · exact iIndepFun_turnHeights.comp (fun _ ↦ turnOf L M) fun _ ↦ measurable_turnOf
  · refine IdentDistrib.comp (u := turnOf L M) ⟨(measurable_turnHeights k).aemeasurable,
      (measurable_turnHeights 0).aemeasurable, ?_⟩ measurable_turnOf
    rw [map_turnHeights, map_turnHeights]

end Petal
