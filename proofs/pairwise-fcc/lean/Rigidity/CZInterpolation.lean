-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZWeak

/-!
# Calderón–Zygmund, step 5: interpolation (`1 < p < 2`) on dyadic step functions

Marcinkiewicz in the special form needed here: weak (1,1) (`weak_one_one`) and `L²` boundedness
give `∫ |Pf|₁^p ≤ C(n,p) ∫ |f|₁^p` for dyadic step functions `f` and `1 < p < 2`
(`lintegral_rpow_nrm1_le`).

Proof: layer cake for `|Pf|₁/3`; for each height `s` split `f = f 1_{|f|₁ > s} + f 1_{|f|₁ ≤ s}`
(the first part is again a step function), weak (1,1) on the first and Chebyshev in `L²` on the
second.  Since `f` takes finitely many values `a_m = |c_m|₁` on cubes of volume `V`, all integrals
in `s` reduce to `∫_0^a s^{p-2} ds = a^{p-1}/(p-1)` and `∫_a^∞ s^{p-3} ds = a^{p-2}/(2-p)`
(no Fubini needed).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open Rigidity.Whitney
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

/-! ### One-dimensional integrals -/

lemma lintegral_Ioo_rpow {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    ∫⁻ s in Ioo 0 a, ENNReal.ofReal (s ^ (p - 2)) = ENNReal.ofReal (a ^ (p - 1) / (p - 1)) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Ioo_self, Measure.restrict_empty, lintegral_zero_measure, Real.zero_rpow (by linarith),
      zero_div, ENNReal.ofReal_zero]
  have hint : IntegrableOn (fun s : ℝ => s ^ (p - 2)) (Ioo 0 a) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
      (by linarith : -1 < p - 2)).1).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by linarith))]
  have e : p - 2 + 1 = p - 1 := by ring
  rw [e, Real.zero_rpow (by linarith), sub_zero]

lemma lintegral_Ici_rpow {p a : ℝ} (hp : p < 2) (ha : 0 < a) :
    ∫⁻ s in Ici a, ENNReal.ofReal (s ^ (p - 3)) = ENNReal.ofReal (a ^ (p - 2) / (2 - p)) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici]
  have hint : IntegrableOn (fun s : ℝ => s ^ (p - 3)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (ha.trans hs).le _)]
  congr 1
  rw [integral_Ioi_rpow_of_lt (by linarith) ha]
  have e : p - 3 + 1 = p - 2 := by ring
  rw [e, neg_div, ← div_neg, neg_sub]

/-! ### Integrals of functions of `|f|₁` for step functions -/

section StepIntegrals

variable {k₀ : ℤ} {M : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → Fin n → ℝ}

/-- The value `|c_m|₁` of `|f|₁` on the cube `Q_{k₀,m}`. -/
def stepVal (c : (Fin n → ℤ) → Fin n → ℝ) (m : Fin n → ℤ) : ℝ := ∑ i, |c m i|

lemma stepVal_nonneg (m : Fin n → ℤ) : 0 ≤ stepVal c m :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma nrm1_stepFn_of_mem {m : Fin n → ℤ} {x : E n} (hx : x ∈ dyd k₀ m) :
    nrm1 (stepFn k₀ M c) x = if m ∈ M then stepVal c m else 0 := by
  unfold nrm1 stepVal
  simp only [stepFn_apply_of_mem hx]
  split_ifs <;> simp

lemma comp_nrm1_stepFn {β : Type*} [AddCommMonoid β] (φ : ℝ → β) (hφ : φ 0 = 0) (x : E n) :
    φ (nrm1 (stepFn k₀ M c) x) =
      ∑ m ∈ M, (dyd k₀ m).indicator (fun _ => φ (stepVal c m)) x := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_mem_dyd x k₀
  have hz : ∀ m ∈ M, m ≠ m₀ → (dyd k₀ m).indicator (fun _ => φ (stepVal c m)) x = 0 :=
    fun m _ hm => indicator_of_notMem (fun h => hm (dyd_unique h hm₀)) _
  rw [nrm1_stepFn_of_mem hm₀]
  split_ifs with hM
  · rw [Finset.sum_eq_single_of_mem m₀ hM hz, indicator_of_mem hm₀]
  · rw [hφ, Finset.sum_eq_zero fun m hm => hz m hm fun h => hM (h ▸ hm)]

/-- `∫ φ(|f|₁) = ∑_m φ(a_m) V` for a step function (`φ 0 = 0`). -/
lemma integral_comp_nrm1_stepFn (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    ∫ x, φ (nrm1 (stepFn k₀ M c) x) = ∑ m ∈ M, φ (stepVal c m) * ((2 : ℝ) ^ k₀) ^ n := by
  have hint : ∀ m ∈ M, Integrable ((dyd k₀ m : Set (E n)).indicator fun _ => φ (stepVal c m)) :=
    fun m _ => (integrable_indicator_iff (measurableSet_dyd _ _)).2
      (integrableOn_const (volume_dyd_ne_top _ _))
  simp_rw [comp_nrm1_stepFn φ hφ]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_indicator_const _ (measurableSet_dyd _ _), volume_real_dyd, smul_eq_mul, mul_comm]

/-- `∫⁻ ψ(|f|₁) = ∑_m ψ(a_m) V` for a step function (`ψ 0 = 0`). -/
lemma lintegral_comp_nrm1_stepFn (ψ : ℝ → ℝ≥0∞) (hψ : ψ 0 = 0) :
    ∫⁻ x, ψ (nrm1 (stepFn k₀ M c) x) =
      ∑ m ∈ M, ψ (stepVal c m) * ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ n) := by
  simp_rw [comp_nrm1_stepFn ψ hψ]
  rw [lintegral_finsetSum _ fun m _ => measurable_const.indicator (measurableSet_dyd _ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lintegral_indicator_const (measurableSet_dyd _ _), volume_dyd,
    ENNReal.ofReal_pow (two_zpow_pos k₀).le]

lemma integrable_comp_nrm1_stepFn (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    Integrable fun x => φ (nrm1 (stepFn k₀ M c) x) := by
  simp_rw [comp_nrm1_stepFn φ hφ]
  exact integrable_finsetSum _ fun m _ => (integrable_indicator_iff (measurableSet_dyd _ _)).2
    (integrableOn_const (volume_dyd_ne_top _ _))

end StepIntegrals

/-! ### The level sets of `Pf` -/

section Main

variable {k₀ : ℤ} {M : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → Fin n → ℝ}

/-- For each height `s`: `|{|Pf|₁ > 3s}| ≤ ∑_m V (C_w a_m/s 1_{s<a_m} + n a_m²/s² 1_{a_m≤s})`. -/
theorem volume_three_mul_lt_le [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {s : ℝ} (hs : 0 < s) :
    volume {x | 3 * s < nrm1 (P (stepFn k₀ M c)) x} ≤
      ENNReal.ofReal (∑ m ∈ M, ((2 : ℝ) ^ k₀) ^ n *
        (weakConst n / s * (if s < stepVal c m then stepVal c m else 0) +
          n / s ^ 2 * (if stepVal c m ≤ s then stepVal c m ^ 2 else 0))) := by
  obtain ⟨c', hc'⟩ := stepFn_trunc (k₀ := k₀) (M := M) (c := c) s
  set f := stepFn k₀ M c with hf_def
  set f₁ := stepFn k₀ M c' with hf₁
  set f₂ : Fin n → E n → ℝ := fun i x => f i x - f₁ i x with hf₂
  have hf₁L2 : IsL2 f₁ := fun i => stepFn_memLp 2 i
  have hf₂L2 : IsL2 f₂ := fun i => (stepFn_memLp 2 i).sub (stepFn_memLp 2 i)
  have hfeq : f = f₁ + f₂ := by
    funext i x
    simp [hf₂]
  have hPf : ∀ i, P f i =ᵐ[volume] fun x => P f₁ i x + P f₂ i x := by
    intro i
    rw [hfeq]
    filter_upwards [hP.add f₁ f₂ hf₁L2 hf₂L2 i] with x hx
    rw [hx, Pi.add_apply]
  have hle : ∀ᵐ x, nrm1 (P f) x ≤ nrm1 (P f₁) x + nrm1 (P f₂) x := by
    filter_upwards [ae_all_iff.2 hPf] with x hx
    unfold nrm1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [hx i]; exact abs_add_le _ _
  have hsub : {x | 3 * s < nrm1 (P f) x} ≤ᵐ[volume]
      ({x | 2 * s < nrm1 (P f₁) x} ∪ {x | s < nrm1 (P f₂) x} : Set (E n)) := by
    filter_upwards [hle] with x hx (h : 3 * s < nrm1 (P f) x)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    linarith
  set V : ℝ := ((2 : ℝ) ^ k₀) ^ n with hV
  -- weak part
  have h1 : volume {x | 2 * s < nrm1 (P f₁) x} ≤ ENNReal.ofReal (weakConst n / s *
      ∑ m ∈ M, V * (if s < stepVal c m then stepVal c m else 0)) := by
    refine (weak_one_one hP hs).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 1
    have e : ∀ x, nrm1 f₁ x = (fun a => if s < a then a else 0) (nrm1 f x) := by
      intro x
      by_cases h : s < nrm1 f x
      · simp only [h, ite_true]
        unfold nrm1
        exact Finset.sum_congr rfl fun i _ => by rw [hc' i x]; simp [h]
      · simp only [h, ite_false]
        unfold nrm1
        exact Finset.sum_eq_zero fun i _ => by rw [hc' i x]; simp [h]
    rw [integral_congr_ae (Eventually.of_forall e)]
    refine (integral_comp_nrm1_stepFn (k₀ := k₀) (M := M) (c := c)
      (fun a => if s < a then a else 0) (by simp)).trans ?_
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  -- `L²` part
  have h2 : volume {x | s < nrm1 (P f₂) x} ≤ ENNReal.ofReal (n / s ^ 2 *
      ∑ m ∈ M, V * (if stepVal c m ≤ s then stepVal c m ^ 2 else 0)) := by
    refine (volume_lt_nrm1_le (hP.memLp f₂ hf₂L2) hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpt : ∀ x, ∑ i, f₂ i x ^ 2 ≤
        (fun a => if a ≤ s then a ^ 2 else 0) (nrm1 f x) := by
      intro x
      have hfx : ∀ i, f₂ i x = if s < nrm1 f x then 0 else f i x := by
        intro i
        simp only [hf₂]
        rw [hc' i x]
        split_ifs <;> ring
      by_cases h : s < nrm1 f x
      · simp [hfx, h, not_le.2 h]
      · simp only [hfx, h, ite_false, not_lt.1 h, ite_true]
        simp_rw [← sq_abs (f _ x)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    have hint : Integrable fun x => (fun a => if a ≤ s then a ^ 2 else 0) (nrm1 f x) :=
      integrable_comp_nrm1_stepFn (k₀ := k₀) (M := M) (c := c)
        (fun a => if a ≤ s then a ^ 2 else 0) (by simp [hs.le])
    have hI : ∫ x, ∑ i, f₂ i x ^ 2 ≤
        ∑ m ∈ M, V * (if stepVal c m ≤ s then stepVal c m ^ 2 else 0) := by
      refine (integral_mono (integrable_finsetSum _ fun i _ => (hf₂L2 i).integrable_sq) hint
        hpt).trans (le_of_eq ?_)
      refine (integral_comp_nrm1_stepFn (k₀ := k₀) (M := M) (c := c)
        (fun a => if a ≤ s then a ^ 2 else 0) (by simp [hs.le])).trans ?_
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have := (hP.norm_le f₂ hf₂L2).trans hI
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    gcongr
  -- combine
  calc volume {x | 3 * s < nrm1 (P f) x}
      ≤ volume ({x | 2 * s < nrm1 (P f₁) x} ∪ {x | s < nrm1 (P f₂) x}) := measure_mono_ae hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (by
          have := weakConst_nonneg n
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => mul_nonneg
            (by positivity) (by split_ifs <;> simp [stepVal_nonneg])))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => mul_nonneg
            (by positivity) (by split_ifs <;> positivity)))]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring

/-- The constant of the `L^p` estimate for `1 < p < 2`. -/
def interpConst (n : ℕ) (p : ℝ) : ℝ :=
  3 ^ p * p * (weakConst n / (p - 1) + n / (2 - p))

/-- **`L^p` bound, `1 < p < 2`**, on dyadic step functions:
`∫ |Pf|₁^p ≤ C(n,p) ∫ |f|₁^p`. -/
theorem lintegral_rpow_nrm1_le [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∫⁻ x, ENNReal.ofReal (nrm1 (P (stepFn k₀ M c)) x ^ p) ≤
      ENNReal.ofReal (interpConst n p) * ∫⁻ x, ENNReal.ofReal (nrm1 (stepFn k₀ M c) x ^ p) := by
  set V : ℝ := ((2 : ℝ) ^ k₀) ^ n with hV
  have hV0 : 0 < V := pow_pos (two_zpow_pos k₀) n
  have hC := weakConst_nonneg n
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  set K : ℝ := weakConst n / (p - 1) + n / (2 - p) with hK
  have hK0 : 0 ≤ K := by positivity
  set a : (Fin n → ℤ) → ℝ := stepVal c with ha_def
  have ha0 : ∀ m, 0 ≤ a m := fun m => stepVal_nonneg m
  set F := nrm1 (P (stepFn k₀ M c)) with hF
  have hFm : AEMeasurable F := (aestronglyMeasurable_nrm1 fun i =>
    (hP.memLp _ (fun j => stepFn_memLp 2 j) i).aestronglyMeasurable).aemeasurable
  -- the right-hand side
  have hR : ∫⁻ x, ENNReal.ofReal (nrm1 (stepFn k₀ M c) x ^ p) =
      ENNReal.ofReal (∑ m ∈ M, a m ^ p * V) := by
    rw [lintegral_comp_nrm1_stepFn (fun t => ENNReal.ofReal (t ^ p))
      (by simp [Real.zero_rpow (by linarith : p ≠ 0)]),
      ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (Real.rpow_nonneg (ha0 m) p) hV0.le]
    exact Finset.sum_congr rfl fun m _ =>
      (ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 m) p)).symm
  -- scaling by `3`
  have e1 : ∫⁻ x, ENNReal.ofReal (F x ^ p) =
      ENNReal.ofReal (3 ^ p) * ∫⁻ x, ENNReal.ofReal ((F x / 3) ^ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num)
      (div_nonneg (nrm1_nonneg _ x) (by norm_num)), mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [e1, lintegral_rpow_eq_lintegral_meas_lt_mul volume
    (Eventually.of_forall fun x => div_nonneg (nrm1_nonneg _ x) (by norm_num))
    (hFm.div_const 3) (by linarith : 0 < p)]
  -- pointwise bound in the height `s`
  set u : (Fin n → ℤ) → ℝ → ℝ≥0∞ :=
    fun m => (Iio (a m)).indicator fun s => ENNReal.ofReal (s ^ (p - 2)) with hu
  set v : (Fin n → ℤ) → ℝ → ℝ≥0∞ :=
    fun m => (Ici (a m)).indicator fun s => ENNReal.ofReal (s ^ (p - 3)) with hv
  have hum : ∀ m, Measurable (u m) := fun m =>
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Iio
  have hvm : ∀ m, Measurable (v m) := fun m =>
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ici
  have hpt : ∀ s ∈ Ioi (0 : ℝ), volume {x | s < F x / 3} * ENNReal.ofReal (s ^ (p - 1)) ≤
      ∑ m ∈ M, (ENNReal.ofReal (V * weakConst n * a m) * u m s +
        ENNReal.ofReal (V * n * a m ^ 2) * v m s) := by
    intro s hs
    have hs : 0 < s := hs
    have hset : {x | s < F x / 3} = {x | 3 * s < F x} := by
      ext x
      simp only [mem_ofPred_eq]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm]
    rw [hset]
    have hite1 : ∀ m, 0 ≤ (if s < a m then a m else 0) := fun m => by
      split_ifs
      exacts [ha0 m, le_rfl]
    have hite2 : ∀ m, 0 ≤ (if a m ≤ s then a m ^ 2 else 0) := fun m => by
      split_ifs
      exacts [sq_nonneg _, le_rfl]
    have hterm : ∀ m, 0 ≤ V * (weakConst n / s * (if s < a m then a m else 0) +
        n / s ^ 2 * (if a m ≤ s then a m ^ 2 else 0)) := fun m =>
      mul_nonneg hV0.le (add_nonneg (mul_nonneg (by positivity) (hite1 m))
        (mul_nonneg (by positivity) (hite2 m)))
    refine (mul_le_mul_left (volume_three_mul_lt_le hP hs) _).trans ?_
    rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun m _ => hterm m)]
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun m _ =>
      mul_nonneg (hterm m) (by positivity)]
    refine Finset.sum_le_sum fun m _ => le_of_eq ?_
    have h1 : s ^ (p - 2) = s ^ (p - 1) / s := by
      rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one hs.ne']
    have h2 : s ^ (p - 3) = s ^ (p - 1) / s ^ 2 := by
      rw [show p - 3 = (p - 1) - 2 by ring, Real.rpow_sub hs, Real.rpow_two]
    have hA : 0 ≤ V * weakConst n * a m := by positivity [ha0 m]
    have hB : 0 ≤ V * n * a m ^ 2 := by positivity
    by_cases hsa : s < a m
    · have hsa' : ¬ a m ≤ s := not_le.2 hsa
      simp only [hu, hv, indicator, mem_Iio, mem_Ici, hsa, hsa', ite_true, ite_false, mul_zero,
        add_zero, ← ENNReal.ofReal_mul hA]
      congr 1
      rw [h1]
      field_simp
    · have hsa' : a m ≤ s := not_lt.1 hsa
      simp only [hu, hv, indicator, mem_Iio, mem_Ici, hsa, hsa', ite_true, ite_false, mul_zero,
        zero_add, ← ENNReal.ofReal_mul hB]
      congr 1
      rw [h2]
      field_simp
  -- integrate in `s`
  have hI : ∫⁻ s in Ioi 0, volume {x | s < F x / 3} * ENNReal.ofReal (s ^ (p - 1)) ≤
      ENNReal.ofReal (∑ m ∈ M, V * a m ^ p * K) := by
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans (le_of_eq ?_)
    rw [lintegral_finsetSum (f := fun m s => ENNReal.ofReal (V * weakConst n * a m) * u m s +
        ENNReal.ofReal (V * n * a m ^ 2) * v m s) _
        fun m _ => ((hum m).const_mul _).add ((hvm m).const_mul _),
      ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity [ha0 m]]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lintegral_add_left ((hum m).const_mul _), lintegral_const_mul _ (hum m),
      lintegral_const_mul _ (hvm m)]
    have hU : ∫⁻ s in Ioi 0, u m s = ENNReal.ofReal (a m ^ (p - 1) / (p - 1)) := by
      rw [hu, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, lintegral_Ioo_rpow hp1 (ha0 m)]
    rw [hU]
    rcases (ha0 m).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    · have hW : ∫⁻ s in Ioi 0, v m s = ENNReal.ofReal (a m ^ (p - 2) / (2 - p)) := by
        rw [hv, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.2 (Ici_subset_Ioi.2 hpos),
          lintegral_Ici_rpow hp2 hpos]
      rw [hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have r3 : a m * a m ^ (p - 2) = a m ^ (p - 1) := by
        nth_rewrite 1 [← Real.rpow_one (a m)]
        rw [← Real.rpow_add hpos]; ring_nf
      have r1 : a m * a m ^ (p - 1) = a m ^ p := by
        nth_rewrite 1 [← Real.rpow_one (a m)]
        rw [← Real.rpow_add hpos]; ring_nf
      rw [hK]
      field_simp
      linear_combination ((p - 1) * n * a m) * r3 +
        (weakConst n * (2 - p) + n * (p - 1)) * r1
  calc ENNReal.ofReal (3 ^ p) * (ENNReal.ofReal p *
        ∫⁻ s in Ioi 0, volume {x | s < F x / 3} * ENNReal.ofReal (s ^ (p - 1)))
      ≤ ENNReal.ofReal (3 ^ p) *
          (ENNReal.ofReal p * ENNReal.ofReal (∑ m ∈ M, V * a m ^ p * K)) := by
        gcongr
    _ = ENNReal.ofReal (interpConst n p) * ∫⁻ x, ENNReal.ofReal (nrm1 (stepFn k₀ M c) x ^ p) := by
        rw [hR, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by unfold interpConst; positivity)]
        congr 1
        unfold interpConst
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring

end Main

end CZ
end Rigidity
