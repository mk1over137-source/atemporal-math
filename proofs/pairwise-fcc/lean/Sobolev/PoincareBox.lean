/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.Poincare1D

/-!
# Poincaré inequality on a coordinate box

`Box a b` is the open box `∏ (a i, b i)` in `EuclideanSpace ℝ (Fin d)`.  For `u` of class `C¹` on
the box, `poincare_box_exists`: `∫_Box |u-α|^p ≤ (d L)^p ∫_Box ‖Du‖^p` for some `α`, where `L ≥`
every side length.
The proof follows a broken line through the coordinate directions (pairs `(x,y) ∈ Box × Box`) and
uses the one-dimensional inequality `lintegral_pt_poincare_1d` in each direction.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Set Function Filter Topology
open scoped ENNReal

noncomputable section

namespace Sobolev

section PiCore

variable {d : ℕ}

/-- Hybrid point: coordinates `j < k` are taken from `y`, the others from `x`. -/
def hyb (k : ℕ) (x y : Fin d → ℝ) : Fin d → ℝ := fun j => if (j : ℕ) < k then y j else x j

lemma hyb_zero (x y : Fin d → ℝ) : hyb 0 x y = x := by
  funext j; simp [hyb]

lemma hyb_full (x y : Fin d → ℝ) : hyb d x y = y := by
  funext j; simp [hyb, j.2]

/-- Telescoping along the broken line. -/
lemma enorm_sub_le_sum_hyb (U : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    ‖U x - U y‖ₑ ≤ ∑ k ∈ Finset.range d, ‖U (hyb k x y) - U (hyb (k + 1) x y)‖ₑ := by
  have : ∀ n, ‖U x - U (hyb n x y)‖ₑ ≤
      ∑ k ∈ Finset.range n, ‖U (hyb k x y) - U (hyb (k + 1) x y)‖ₑ := by
    intro n
    induction n with
    | zero => simp [hyb_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc ‖U x - U (hyb (n + 1) x y)‖ₑ
          = ‖(U x - U (hyb n x y)) + (U (hyb n x y) - U (hyb (n + 1) x y))‖ₑ := by congr 1; ring
        _ ≤ _ := (eNorm_add_le _ _).trans (by gcongr)
  simpa [hyb_full] using this d

/-- The coordinate swap `(x, y) ↦ (hyb k x y, hyb k y x)` preserves a product measure. -/
lemma measurePreserving_hybSwap (μ : Fin d → Measure ℝ) [∀ j, SigmaFinite (μ j)] (k : ℕ) :
    MeasurePreserving (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (hyb k z.1 z.2, hyb k z.2 z.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) μ μ
  have hf : ∀ j : Fin d, MeasurePreserving (fun q : ℝ × ℝ => if (j : ℕ) < k then q.swap else q)
      ((μ j).prod (μ j)) ((μ j).prod (μ j)) := by
    intro j
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hpi := measurePreserving_pi (fun j => (μ j).prod (μ j)) (fun j => (μ j).prod (μ j)) hf
  have := (he.comp hpi).comp he.symm
  convert this using 1
  funext z
  simp only [Function.comp_apply]
  ext j
  · simp [hyb, MeasurableEquiv.arrowProdEquivProdArrow]
    split_ifs <;> simp
  · simp [hyb, MeasurableEquiv.arrowProdEquivProdArrow]
    split_ifs <;> simp


/-- Integrating a function along the `k`-th coordinate line and then over the product measure
multiplies the total integral by the mass of the `k`-th factor. -/
lemma lintegral_lintegral_update (μ : Fin d → Measure ℝ) [∀ j, SigmaFinite (μ j)] (k : Fin d)
    {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F (update x k t) ∂(μ k) ∂(Measure.pi μ) =
      μ k univ * ∫⁻ x, F x ∂(Measure.pi μ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := k.pos; omega⟩
  have hmp := (measurePreserving_piFinSuccAbove μ k).symm
  have hG : Measurable fun x : Fin (n + 1) → ℝ => ∫⁻ t, F (update x k t) ∂(μ k) := by
    have : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => F (update q.1 k q.2) :=
      hF.comp (measurable_update' (a := k))
    exact this.lintegral_prod_right'
  rw [← hmp.lintegral_comp hG, ← hmp.lintegral_comp hF]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.update_insertNth]
  have hins : Measurable fun q : ℝ × (Fin n → ℝ) => F (k.insertNth q.1 q.2) :=
    hF.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurable)
  have hK : Measurable fun w : Fin n → ℝ => ∫⁻ t, F (k.insertNth t w) ∂(μ k) :=
    (hins.comp measurable_swap).lintegral_prod_right'
  have h1 := lintegral_prod (μ := μ k) (ν := Measure.pi fun j => μ (k.succAbove j))
    (fun z : ℝ × (Fin n → ℝ) => ∫⁻ t, F (k.insertNth t z.2) ∂μ k)
    (hK.comp measurable_snd).aemeasurable
  rw [h1, lintegral_prod_symm _ hins.aemeasurable]
  simp only [lintegral_const]
  rw [mul_comm]


lemma measurable_hyb (k : ℕ) :
    Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) => hyb k z.1 z.2 := by
  refine Measurable.of_eval fun j => ?_
  unfold hyb
  split_ifs
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

lemma hyb_succ_eq_update (k : Fin d) (x y : Fin d → ℝ) :
    hyb (k.val + 1) x y = update (hyb k.val x y) k (hyb k.val y x k) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [hyb]
  · have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp only [hyb, update_of_ne hj]
    by_cases h1 : (j : ℕ) < k
    · simp [h1, show (j : ℕ) < k + 1 by omega]
    · have : ¬ (j : ℕ) < k + 1 := by omega
      simp [h1, this]

/-- Mass of the `k`-th slab times mass of the others is the total mass. -/
lemma pi_univ_restrict (a b : Fin d → ℝ) :
    (Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) univ =
      ∏ j, ENNReal.ofReal (b j - a j) := by
  rw [Measure.pi_univ]; simp

/-- Core estimate for the pair integral, in coordinates. -/
theorem pair_integral_le (a b : Fin d → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (U : (Fin d → ℝ) → ℝ) (hU : Measurable U)
    (D : Fin d → (Fin d → ℝ) → ℝ≥0∞) (hD : ∀ k, Measurable (D k))
    (hline : ∀ k, ∀ z ∈ Set.pi univ (fun j => Ioo (a j) (b j)),
      ContDiffOn ℝ 1 (fun t => U (update z k t)) (Ioo (a k) (b k)) ∧
      ∀ t ∈ Ioo (a k) (b k), ‖deriv (fun s => U (update z k s)) t‖ₑ ≤ D k (update z k t)) :
    ∫⁻ x, ∫⁻ y, ‖U x - U y‖ₑ ^ p ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j)))
      ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) ≤
    (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d,
      (Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) univ *
        ENNReal.ofReal (b k - a k) ^ p *
        ∫⁻ x, D k x ^ p ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) := by
  set μ : Fin d → Measure ℝ := fun j => volume.restrict (Ioo (a j) (b j)) with hμ
  set ν := Measure.pi μ with hν
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => ⟨by simp [hμ]⟩
  have hp0 : 0 < p := by linarith
  -- per-direction estimate
  have hdir : ∀ k : Fin d,
      ∫⁻ z, ‖U (hyb k.val z.1 z.2) - U (hyb (k.val + 1) z.1 z.2)‖ₑ ^ p ∂(ν.prod ν) ≤
      ν univ * ENNReal.ofReal (b k - a k) ^ p * ∫⁻ x, D k x ^ p ∂ν := by
    intro k
    set Hp : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
      fun w => ‖U w.1 - U (update w.1 k (w.2 k))‖ₑ ^ p with hHp
    have hHm : Measurable Hp := by
      have h1 : Measurable fun w : (Fin d → ℝ) × (Fin d → ℝ) => update w.1 k (w.2 k) :=
        (measurable_update' (a := k)).comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
      exact ((hU.comp measurable_fst).sub (hU.comp h1)).eNorm.pow_const _
    have hswap : ∀ z : (Fin d → ℝ) × (Fin d → ℝ),
        ‖U (hyb k.val z.1 z.2) - U (hyb (k.val + 1) z.1 z.2)‖ₑ ^ p =
          Hp (hyb k.val z.1 z.2, hyb k.val z.2 z.1) := by
      intro z; simp only [hHp]; rw [hyb_succ_eq_update]
    simp_rw [hswap]
    rw [(measurePreserving_hybSwap μ k.val).lintegral_comp hHm, lintegral_prod _ hHm.aemeasurable]
    set c : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase k, μ j univ with hc
    have hin : ∀ x' : Fin d → ℝ, ∫⁻ y', Hp (x', y') ∂ν =
        c * ∫⁻ s, ‖U x' - U (update x' k s)‖ₑ ^ p ∂(μ k) := by
      intro x'
      have hh : Measurable fun s : ℝ => ‖U x' - U (update x' k s)‖ₑ ^ p :=
        ((measurable_const).sub (hU.comp ((measurable_update' (a := k)).comp
          (measurable_const.prodMk measurable_id)))).eNorm.pow_const _
      have : ∫⁻ y', Hp (x', y') ∂ν =
          ∫⁻ y', (fun s : ℝ => ‖U x' - U (update x' k s)‖ₑ ^ p) (y' k) ∂ν :=
        rfl
      rw [this, ← lintegral_map hh (measurable_pi_apply k), Measure.pi_map_eval,
        lintegral_smul_measure, smul_eq_mul]
    refine le_of_eq_of_le (lintegral_congr hin) ?_
    have hF : Measurable fun x => D k x ^ p := (hD k).pow_const _
    have hae : ∀ᵐ x' ∂ν, x' ∈ Set.pi univ (fun j => Ioo (a j) (b j)) := by
      have : ν = (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
          (Set.pi univ fun j => Ioo (a j) (b j)) :=
        (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _).symm
      rw [this]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun j => measurableSet_Ioo)
    calc ∫⁻ x', c * ∫⁻ s, ‖U x' - U (update x' k s)‖ₑ ^ p ∂(μ k) ∂ν
        ≤ ∫⁻ x', c * (ENNReal.ofReal (b k - a k) ^ p *
            ∫⁻ t, D k (update x' k t) ^ p ∂(μ k)) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with x' hx'
          gcongr
          obtain ⟨hC, hbd⟩ := hline k x' hx'
          have hτ : x' k ∈ Ioo (a k) (b k) := hx' k (mem_univ k)
          have := lintegral_pt_poincare_1d hC hp hτ
          rw [update_eq_self] at this
          calc ∫⁻ s, ‖U x' - U (update x' k s)‖ₑ ^ p ∂(μ k)
              ≤ ENNReal.ofReal (b k - a k) ^ p *
                  ∫⁻ t in Ioo (a k) (b k), ‖deriv (fun s => U (update x' k s)) t‖ₑ ^ p := this
            _ ≤ ENNReal.ofReal (b k - a k) ^ p *
                  ∫⁻ t, D k (update x' k t) ^ p ∂(μ k) := by
                refine mul_le_mul_right ?_ _
                change ∫⁻ t in Ioo (a k) (b k), _ ≤ ∫⁻ t in Ioo (a k) (b k), _
                refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
                exact ENNReal.rpow_le_rpow (hbd t ht) hp0.le
      _ = c * ENNReal.ofReal (b k - a k) ^ p *
            ∫⁻ x', ∫⁻ t, D k (update x' k t) ^ p ∂(μ k) ∂ν := by
          have hcfin : c ≠ ∞ := ENNReal.prod_ne_top fun j _ => measure_ne_top (μ j) _
          rw [lintegral_congr fun x' => (mul_assoc c _ _).symm,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top hcfin
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))]
      _ = ν univ * ENNReal.ofReal (b k - a k) ^ p * ∫⁻ x, D k x ^ p ∂ν := by
          rw [lintegral_lintegral_update μ k hF]
          have hν1 : ν univ = c * μ k univ := by
            rw [hν, Measure.pi_univ, hc, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
          rw [hν1]; ring
  have hT : ∀ k : Fin d, Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      ‖U (hyb k.val z.1 z.2) - U (hyb (k.val + 1) z.1 z.2)‖ₑ ^ p := fun k =>
    ((hU.comp (measurable_hyb _)).sub (hU.comp (measurable_hyb _))).eNorm.pow_const _
  have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) => ‖U z.1 - U z.2‖ₑ ^ p :=
    ((hU.comp measurable_fst).sub (hU.comp measurable_snd)).eNorm.pow_const _
  rw [← lintegral_prod _ hmeas.aemeasurable]
  calc ∫⁻ z, ‖U z.1 - U z.2‖ₑ ^ p ∂(ν.prod ν)
      ≤ ∫⁻ z, (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d,
          ‖U (hyb k.val z.1 z.2) - U (hyb (k.val + 1) z.1 z.2)‖ₑ ^ p ∂(ν.prod ν) := by
        refine lintegral_mono fun z => ?_
        calc ‖U z.1 - U z.2‖ₑ ^ p
            ≤ (∑ k ∈ Finset.range d, ‖U (hyb k z.1 z.2) - U (hyb (k + 1) z.1 z.2)‖ₑ) ^ p :=
              ENNReal.rpow_le_rpow (enorm_sub_le_sum_hyb U z.1 z.2) hp0.le
          _ ≤ ((Finset.range d).card : ℝ≥0∞) ^ (p - 1) *
              ∑ k ∈ Finset.range d, ‖U (hyb k z.1 z.2) - U (hyb (k + 1) z.1 z.2)‖ₑ ^ p :=
              ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp
          _ = _ := by
              rw [Finset.card_range, ← Fin.sum_univ_eq_sum_range
                (fun k => ‖U (hyb k z.1 z.2) - U (hyb (k + 1) z.1 z.2)‖ₑ ^ p) d]
    _ = (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d,
          ∫⁻ z, ‖U (hyb k.val z.1 z.2) - U (hyb (k.val + 1) z.1 z.2)‖ₑ ^ p ∂(ν.prod ν) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hT k),
          lintegral_finsetSum _ fun k _ => hT k]
    _ ≤ _ := by gcongr with k _; exact hdir k


/-- Poincaré inequality on a box in coordinates, with a constant given by a point value. -/
theorem exists_const_poincare_pi (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {p : ℝ} (hp : 1 ≤ p)
    (U : (Fin d → ℝ) → ℝ) (hU : Measurable U)
    (D : Fin d → (Fin d → ℝ) → ℝ≥0∞) (hD : ∀ k, Measurable (D k))
    (hline : ∀ k, ∀ z ∈ Set.pi univ (fun j => Ioo (a j) (b j)),
      ContDiffOn ℝ 1 (fun t => U (update z k t)) (Ioo (a k) (b k)) ∧
      ∀ t ∈ Ioo (a k) (b k), ‖deriv (fun s => U (update z k s)) t‖ₑ ≤ D k (update z k t))
    {L : ℝ} (hL : ∀ k, b k - a k ≤ L) :
    ∃ y₀ : Fin d → ℝ,
      ∫⁻ x, ‖U x - U y₀‖ₑ ^ p ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) ≤
        (d : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal L ^ p *
          ∑ k : Fin d,
            ∫⁻ x, D k x ^ p ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) := by
  set μ : Fin d → Measure ℝ := fun j => volume.restrict (Ioo (a j) (b j)) with hμ
  set ν := Measure.pi μ with hν
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => ⟨by simp [hμ]⟩
  have hp0 : 0 < p := by linarith
  have hpair := pair_integral_le a b hp U hU D hD hline
  have hν0 : ν univ ≠ 0 := by
    rw [hν, Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by simp [hμ, hab j]
  have hνfin : ν univ ≠ ∞ := measure_ne_top _ _
  have hmeas : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => ‖U q.1 - U q.2‖ₑ ^ p :=
    ((hU.comp measurable_fst).sub (hU.comp measurable_snd)).eNorm.pow_const _
  have hh : Measurable fun x => ∫⁻ y, ‖U x - U y‖ₑ ^ p ∂ν := hmeas.lintegral_prod_right'
  obtain ⟨y₀, hy₀⟩ := exists_le_laverage (μ := ν) (fun h => hν0 (by simp [h])) hh.aemeasurable
  refine ⟨y₀, ?_⟩
  rw [laverage_eq] at hy₀
  have h1 : ∫⁻ y, ‖U y₀ - U y‖ₑ ^ p ∂ν = ∫⁻ x, ‖U x - U y₀‖ₑ ^ p ∂ν := by
    refine lintegral_congr fun y => ?_
    rw [eNorm_sub_rev]
  rw [← h1]
  refine hy₀.trans (ENNReal.div_le_of_le_mul ?_)
  refine hpair.trans ?_
  calc (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d, ν univ * ENNReal.ofReal (b k - a k) ^ p *
        ∫⁻ x, D k x ^ p ∂ν
      ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d, ν univ * ENNReal.ofReal L ^ p *
        ∫⁻ x, D k x ^ p ∂ν := by
        gcongr with k _
        exact hL k
    _ = _ := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring

end PiCore


section Euclid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The open coordinate box `∏ (a i, b i)` in `ℝ^d`. -/
def Box (a b : E) : Set E := {x | ∀ i, a i < x i ∧ x i < b i}

lemma Box_eq_preimage (a b : E) :
    Box a b =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi univ fun j => Ioo (a j) (b j)) := by
  ext x; simp [Box]

lemma isOpen_Box (a b : E) : IsOpen (Box a b) := by
  rw [Box_eq_preimage]
  exact (isOpen_set_pi finite_univ fun j _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

lemma measurableSet_Box (a b : E) : MeasurableSet (Box a b) := (isOpen_Box a b).measurableSet

/-- Change of variables from the box in `ℝ^d` to the product measure on `Fin d → ℝ`. -/
lemma lintegral_Box_eq (a b : E) (g : E → ℝ≥0∞) :
    ∫⁻ x in Box a b, g x =
      ∫⁻ y, g (WithLp.toLp 2 y) ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h := hmp.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y => g (WithLp.toLp 2 y)) (Set.pi univ fun j => Ioo (a j) (b j))
  rw [← Box_eq_preimage] at h
  have e1 : ∀ x : E, g (WithLp.toLp 2 ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x)) = g x := by
    intro x; simp
  simp_rw [e1] at h
  rw [h,
    ← Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun j => Ioo (a j) (b j)),
    ← volume_pi]


lemma toLp_update (z : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    (WithLp.toLp 2 (update z k t) : E) =
      WithLp.toLp 2 z + (t - z k) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

lemma enorm_fderiv_apply_single_le (f : E →L[ℝ] ℝ) (k : Fin d) :
    ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ ≤ ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using f.le_opNorm (EuclideanSpace.single k (1 : ℝ))

/-- Regularity along the coordinate lines of the box; `D k` bounds the `k`-th partial derivative. -/
lemma box_line_facts {a b : E} {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (Box a b))
    (D : Fin d → E → ℝ≥0∞)
    (hD : ∀ k, ∀ x ∈ Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ≤ D k x)
    (z : Fin d → ℝ) (hz : z ∈ Set.pi univ fun j => Ioo (a j) (b j)) (k : Fin d) :
    ContDiffOn ℝ 1 (fun t => (Box a b).indicator u (WithLp.toLp 2 (update z k t)))
      (Ioo (a k) (b k)) ∧
    ∀ t ∈ Ioo (a k) (b k),
      ‖deriv (fun s => (Box a b).indicator u (WithLp.toLp 2 (update z k s))) t‖ₑ ≤
        (Box a b).indicator (D k) (WithLp.toLp 2 (update z k t)) := by
  classical
  set g : ℝ → E := fun t => WithLp.toLp 2 z + (t - z k) • EuclideanSpace.single k (1 : ℝ) with hg
  have hgc : ContDiff ℝ 1 g := by fun_prop
  have hmem : ∀ t ∈ Ioo (a k) (b k), WithLp.toLp 2 (update z k t) ∈ Box a b := by
    intro t ht j
    by_cases h : j = k
    · subst h; simpa using ht
    · simpa [update_of_ne h] using hz j (mem_univ j)
  have hgmem : ∀ t ∈ Ioo (a k) (b k), g t ∈ Box a b := by
    intro t ht; rw [hg]; simp only; rw [← toLp_update]; exact hmem t ht
  have hfun : ∀ t ∈ Ioo (a k) (b k),
      (Box a b).indicator u (WithLp.toLp 2 (update z k t)) = u (g t) := by
    intro t ht
    rw [indicator_of_mem (hmem t ht), hg]; simp only; rw [← toLp_update]
  have hcd : ContDiffOn ℝ 1 (u ∘ g) (Ioo (a k) (b k)) :=
    hu.comp hgc.contDiffOn (fun t ht => hgmem t ht)
  refine ⟨hcd.congr fun t ht => hfun t ht, fun t ht => ?_⟩
  have hdu : DifferentiableAt ℝ u (g t) :=
    (hu.differentiableOn (by norm_num)).differentiableAt ((isOpen_Box a b).mem_nhds (hgmem t ht))
  have hgd : HasDerivAt g (EuclideanSpace.single k (1 : ℝ)) t := by
    have := (((hasDerivAt_id t).sub_const (z k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (WithLp.toLp 2 z : E)
    exact this.congr_deriv (by simp)
  have hd := hdu.hasFDerivAt.comp_hasDerivAt t hgd
  have heq : (fun s => (Box a b).indicator u (WithLp.toLp 2 (update z k s))) =ᶠ[𝓝 t] u ∘ g :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hfun s hs
  rw [heq.deriv_eq, hd.deriv, indicator_of_mem (hmem t ht)]
  have : WithLp.toLp 2 (update z k t) = g t := by rw [hg]; simp only; rw [toLp_update]
  rw [this]
  exact hD k _ (hgmem t ht)

/-- **Poincaré inequality on a box, partial derivative form.** With
`∂ₖu = fderiv ℝ u x (eₖ)` and `L` bounding all side lengths:
`∫_Box |u - α|^p ≤ d^{p-1} L^p ∑ₖ ∫_Box |∂ₖ u|^p` for some `α ∈ ℝ`. -/
theorem poincare_box_partial_exists {a b : E} (hab : ∀ i, a i < b i) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (Box a b)) {p : ℝ} (hp : 1 ≤ p) {L : ℝ} (hL : ∀ i, b i - a i ≤ L) :
    ∃ α : ℝ, ∫⁻ x in Box a b, ‖u x - α‖ₑ ^ p ≤
      (d : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal L ^ p *
        ∑ k : Fin d, ∫⁻ x in Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hB := measurableSet_Box a b
  set ũ : E → ℝ := (Box a b).indicator u with hũdef
  have hũ : Measurable ũ := by
    have := hu.continuousOn.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hB
    exact this
  set Dn : Fin d → E → ℝ≥0∞ :=
    fun k => (Box a b).indicator (fun x => ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ)
    with hDndef
  have hDn : ∀ k, Measurable (Dn k) := by
    intro k
    have h1 : ContinuousOn (fun x => ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ) (Box a b) :=
      ((hu.continuousOn_fderiv_of_isOpen (isOpen_Box a b) le_rfl).clm_apply
        continuousOn_const).eNorm
    exact h1.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hB
  have hmT : Measurable (fun y : Fin d → ℝ => (WithLp.toLp 2 y : E)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  obtain ⟨y₀, hy₀⟩ := exists_const_poincare_pi (fun j => a j) (fun j => b j) hab hp
    (fun y => ũ (WithLp.toLp 2 y)) (hũ.comp hmT) (fun k y => Dn k (WithLp.toLp 2 y))
    (fun k => (hDn k).comp hmT)
    (fun k z hz => box_line_facts hu (fun k x => ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ)
      (fun k x _ => le_rfl) z hz k) hL
  refine ⟨ũ (WithLp.toLp 2 y₀), ?_⟩
  have e1 : ∫⁻ x in Box a b, ‖u x - ũ (WithLp.toLp 2 y₀)‖ₑ ^ p =
      ∫⁻ y, ‖ũ (WithLp.toLp 2 y) - ũ (WithLp.toLp 2 y₀)‖ₑ ^ p
        ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) := by
    rw [← lintegral_Box_eq a b (fun x => ‖ũ x - ũ (WithLp.toLp 2 y₀)‖ₑ ^ p)]
    refine setLIntegral_congr_fun hB fun x hx => ?_
    simp only [hũdef, indicator_of_mem hx]
  have e2 : ∀ k, ∫⁻ y, Dn k (WithLp.toLp 2 y) ^ p
      ∂(Measure.pi fun j => volume.restrict (Ioo (a j) (b j))) =
      ∫⁻ x in Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p := by
    intro k
    rw [← lintegral_Box_eq a b (fun x => Dn k x ^ p)]
    refine setLIntegral_congr_fun hB fun x hx => ?_
    simp only [hDndef, indicator_of_mem hx]
  rw [e1]
  refine hy₀.trans (le_of_eq ?_)
  simp only [e2]

/-- **Poincaré inequality on a box** (existence of a constant): for `u` of class `C¹` on the box
`Box a b ⊆ ℝ^d` and `L` bounding all side lengths,
`∫_Box |u - α|^p ≤ (d L)^p ∫_Box ‖Du‖^p` for some `α ∈ ℝ`.  The constant `d` depends only on `d`
(not on the aspect ratio). -/
theorem poincare_box_exists {a b : E} (hab : ∀ i, a i < b i) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (Box a b)) {p : ℝ} (hp : 1 ≤ p) {L : ℝ} (hL : ∀ i, b i - a i ≤ L) :
    ∃ α : ℝ, ∫⁻ x in Box a b, ‖u x - α‖ₑ ^ p ≤
      ENNReal.ofReal (d * L) ^ p * ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨α, hα⟩ := poincare_box_partial_exists hab hu hp hL
  refine ⟨α, hα.trans ?_⟩
  have h1 : ∀ k : Fin d, ∫⁻ x in Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p ≤
      ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p := fun k =>
    lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_fderiv_apply_single_le _ k) hp0.le
  have h2 : ∑ k : Fin d, ∫⁻ x in Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p ≤
      (d : ℝ≥0∞) * ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p := by
    calc _ ≤ ∑ k : Fin d, ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p := Finset.sum_le_sum fun k _ => h1 k
      _ = _ := by simp
  have key : (d : ℝ≥0∞) ^ (p - 1) * (d : ℝ≥0∞) = (d : ℝ≥0∞) ^ p := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [ENNReal.zero_rpow_of_pos hp0]
    · have := ENNReal.rpow_add (p - 1) 1 (x := (d : ℝ≥0∞)) (by simpa using hd.ne')
        (ENNReal.natCast_ne_top d)
      rw [ENNReal.rpow_one, sub_add_cancel] at this
      exact this.symm
  have hdL : ENNReal.ofReal ((d : ℝ) * L) = (d : ℝ≥0∞) * ENNReal.ofReal L := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  rw [hdL, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← key]
  calc (d : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal L ^ p *
        ∑ k : Fin d, ∫⁻ x in Box a b, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p
      ≤ (d : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal L ^ p *
          ((d : ℝ≥0∞) * ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p) := by gcongr
    _ = _ := by ring


lemma side_le_norm (a b : E) (i : Fin d) : b i - a i ≤ ‖b - a‖ := by
  have h := PiLp.norm_apply_le (b - a) i
  have h2 : (b - a) i = b i - a i := rfl
  rw [h2, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- Poincaré inequality on a box with the Euclidean diameter `‖b - a‖` of the box. -/
theorem poincare_box_exists_diam {a b : E} (hab : ∀ i, a i < b i) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (Box a b)) {p : ℝ} (hp : 1 ≤ p) :
    ∃ α : ℝ, ∫⁻ x in Box a b, ‖u x - α‖ₑ ^ p ≤
      ENNReal.ofReal (d * ‖b - a‖) ^ p * ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p :=
  poincare_box_exists hab hu hp (side_le_norm a b)

lemma isFiniteMeasure_restrict_Box (a b : E) : IsFiniteMeasure (volume.restrict (Box a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have h := lintegral_Box_eq a b (fun _ => 1)
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [h]
  exact measure_lt_top _ _

/-- Mean-value version of the Poincaré inequality on a box (constant `2^p (dL)^p`). -/
theorem poincare_box_mean {a b : E} (hab : ∀ i, a i < b i) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (Box a b)) {p : ℝ} (hp : 1 ≤ p) {L : ℝ} (hL : ∀ i, b i - a i ≤ L) :
    ∫⁻ x in Box a b, ‖u x - ⨍ y in Box a b, u y‖ₑ ^ p ≤
      2 ^ p * (ENNReal.ofReal (d * L) ^ p * ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ p) := by
  have := isFiniteMeasure_restrict_Box a b
  obtain ⟨α, hα⟩ := poincare_box_exists hab hu hp hL
  exact lintegral_sub_average_le (volume.restrict (Box a b)) hp
    (hu.continuousOn.aestronglyMeasurable (measurableSet_Box a b)) hα

/-- Pointwise comparison: `∑ₖ |f eₖ|^p ≤ d ‖f‖^p`. -/
lemma sum_enorm_single_rpow_le (f : E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) :
    ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p ≤ (d : ℝ≥0∞) * ‖f‖ₑ ^ p := by
  calc _ ≤ ∑ k : Fin d, ‖f‖ₑ ^ p :=
        Finset.sum_le_sum fun k _ => ENNReal.rpow_le_rpow (enorm_fderiv_apply_single_le f k) hp.le
    _ = _ := by simp

/-- Pointwise comparison: `‖f‖^p ≤ d^{p-1} ∑ₖ |f eₖ|^p`. -/
lemma enorm_rpow_le_sum_single {p : ℝ} (hp : 1 ≤ p) (f : E →L[ℝ] ℝ) :
    ‖f‖ₑ ^ p ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p := by
  have h1 : ‖f‖ ≤ ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ := by
    refine f.opNorm_le_bound (Finset.sum_nonneg fun k _ => norm_nonneg _) fun x => ?_
    have hx : x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    calc ‖∑ k : Fin d, f (x k • EuclideanSpace.single k (1 : ℝ))‖
        ≤ ∑ k : Fin d, ‖f (x k • EuclideanSpace.single k (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [map_smul, norm_smul, mul_comm]
          gcongr
          simpa using PiLp.norm_apply_le x k
      _ = _ := by rw [Finset.sum_mul]
  have h2 : ‖f‖ₑ ≤ ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ := by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖f‖ ≤ ENNReal.ofReal (∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖) :=
          ENNReal.ofReal_le_ofReal h1
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
          simp [Real.eNorm_eq_ofReal_abs]
  calc ‖f‖ₑ ^ p ≤ (∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow h2 (by linarith)
    _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (p - 1) *
          ∑ k : Fin d, ‖f (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ p :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp
    _ = _ := by simp

end Euclid

end Sobolev
