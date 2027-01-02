/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The regularized circular density at the boundary

After exchanging two coordinates the factor multiplying the divided
difference lies in the unit interval. This yields a common continuous
majorant for the integral of every continuous test function.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

/-- Squared chord divided by its positive perturbation. -/
def ratio (ε : ℝ) (z w : Circle) : ℝ :=
  dist z w ^ 2 / (dist z w ^ 2 + ε)

theorem continuous_smoothWeight {γ : ℝ} (hγ : 0 < γ) (ε : ℝ) :
    Continuous (smoothWeight (n := n) γ ε) := by
  unfold smoothWeight
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hγ.le)

theorem continuous_ratio {ε : ℝ} (he : 0 < ε) :
    Continuous (fun x : Circle × Circle => ratio ε x.1 x.2) := by
  have h : Continuous (fun x : Circle × Circle => dist x.1 x.2 ^ 2) := by fun_prop
  exact h.div (h.add continuous_const) fun _ => by positivity

theorem smoothWeight_zero (γ : ℝ) (x : Fin n → Circle) :
    smoothWeight γ 0 x = chordProduct x ^ (2 * γ) := by
  simp only [smoothWeight, add_zero, chordProduct]
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Finset.prod_nonneg fun j _ => dist_nonneg)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.finsetProd_rpow _ _ (fun j _ => dist_nonneg)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa using (Real.rpow_natCast_mul (dist_nonneg (x := x i) (y := x j)) 2 γ).symm

private theorem weight_bound {γ ε : ℝ} (hγ : 0 < γ) (he : ε ∈ Set.Ioc (0 : ℝ) 1)
    (x : Fin n → Circle) :
    ‖(smoothWeight γ ε x : ℂ)‖ ≤ smoothWeight γ 1 x := by
  have hn (i j : Fin n) : 0 ≤ dist (x i) (x j) ^ 2 + ε := add_nonneg (sq_nonneg _) he.1.le
  have hp (i j : Fin n) : 0 ≤ (dist (x i) (x j) ^ 2 + ε) ^ γ := Real.rpow_nonneg (hn i j) _
  have hw : 0 ≤ smoothWeight γ ε x :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hp i j
  rw [Complex.norm_real, Real.norm_of_nonneg hw]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => hp i j) fun i _ => ?_
  refine Finset.prod_le_prod₀ (fun j _ => hp i j) fun j _ => ?_
  exact Real.rpow_le_rpow (hn i j) (add_le_add_right he.2 _) hγ.le

private theorem weight_limit {γ : ℝ} (hγ : 0 < γ) (x : Fin n → Circle) :
    Tendsto (fun ε => (smoothWeight γ ε x : ℂ)) (𝓝[>] 0) (𝓝 (smoothWeight γ 0 x : ℂ)) := by
  have h : Continuous (fun ε => smoothWeight γ ε x) := by
    unfold smoothWeight
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr hγ.le
  exact (Complex.continuous_ofReal.comp h).continuousWithinAt

private theorem ratio_limit {γ : ℝ} (hγ : 0 < γ) (x : Fin n → Circle)
    (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun ε => (smoothWeight γ ε x : ℂ) * (ratio ε (x i) (x j) : ℂ))
      (𝓝[>] 0) (𝓝 (smoothWeight γ 0 x : ℂ)) := by
  by_cases hc : x i = x j
  · have hz (k l : Fin n) (hkl : k < l) (h : x k = x l) : smoothWeight γ 0 x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hkl) ?_
      simp [h, Real.zero_rpow hγ.ne']
    have hw := (lt_or_gt_of_ne hij).elim (fun h => hz i j h hc) (fun h => hz j i h hc.symm)
    simp [hw, ratio, hc]
  have hd : dist (x i) (x j) ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hc)
  have hr : Tendsto (fun ε => ratio ε (x i) (x j)) (𝓝[>] 0) (𝓝 1) := by
    have ha : Tendsto (fun ε => dist (x i) (x j) ^ 2 + ε) (𝓝[>] 0) (𝓝 (dist (x i) (x j) ^ 2)) :=
      by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
        (s := Set.Ioi 0)).const_add (dist (x i) (x j) ^ 2)
    rw [← div_self hd]
    exact tendsto_const_nhds.div ha hd
  simpa using (weight_limit hγ x).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)

private theorem limit_integral (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    {γ : ℝ} (hγ : 0 < γ) {f : (Fin n → Circle) → ℂ} (hf : Continuous f)
    (g : ℝ → (Fin n → Circle) → ℂ) (hc : ∀ ε, 0 < ε → Continuous (g ε))
    (hb : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x, ‖g ε x‖ ≤ smoothWeight γ 1 x)
    (hl : ∀ x, Tendsto (fun ε => g ε x) (𝓝[>] 0) (𝓝 (smoothWeight γ 0 x : ℂ))) :
    Tendsto (fun ε => ∫ x, g ε x * f x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, ((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => smoothWeight γ 1 x * ‖f x‖)
    ?_ ?_ (((continuous_smoothWeight hγ 1).mul hf.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he using
      ((hc ε he).mul hf).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb ε he x) (norm_nonneg _)
  · refine ae_of_all _ fun x => ?_
    rw [← smoothWeight_zero]
    exact (hl x).mul_const _

/-- A continuous test against the regularized circular ensemble tends to
the corresponding test against the original density. -/
theorem tendsto_weight (ν : Measure Circle) [IsFiniteMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) {f : (Fin n → Circle) → ℂ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ x, (smoothWeight γ ε x : ℂ) * f x ∂Measure.pi (fun _ => ν))
      (𝓝[>] 0) (𝓝 (∫ x, ((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * f x
        ∂Measure.pi (fun _ => ν))) :=
  limit_integral _ hγ hf (fun ε x => (smoothWeight γ ε x : ℂ))
    (fun ε _ => Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε))
    (fun _ he => weight_bound hγ he) (weight_limit hγ)

/-- The same limit holds after inserting the bounded pair ratio.
This includes finite reference measures with atoms. -/
theorem tendsto_ratio_weight (ν : Measure Circle) [IsFiniteMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) {f : (Fin n → Circle) → ℂ} (hf : Continuous f)
    (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun ε => ∫ x, (smoothWeight γ ε x : ℂ) * (ratio ε (x i) (x j) : ℂ) * f x
      ∂Measure.pi (fun _ => ν)) (𝓝[>] 0)
      (𝓝 (∫ x, ((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * f x ∂Measure.pi (fun _ => ν))) := by
  refine limit_integral _ hγ hf
    (fun ε x => (smoothWeight γ ε x : ℂ) * (ratio ε (x i) (x j) : ℂ))
    ?_ ?_ (fun x => ratio_limit hγ x i j hij)
  · intro ε he
    have hp : Continuous fun x : Fin n → Circle => (x i, x j) := by fun_prop
    have hr : Continuous fun x : Fin n → Circle => ratio ε (x i) (x j) :=
      by simpa only [Function.comp_def] using (continuous_ratio he).comp hp
    exact (Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε)).mul
      (Complex.continuous_ofReal.comp hr)
  intro ε he x
  have hn : 0 < dist (x i) (x j) ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) he.1
  have h0 : 0 ≤ ratio ε (x i) (x j) := div_nonneg (sq_nonneg _) hn.le
  have h1 : ratio ε (x i) (x j) ≤ 1 := (div_le_one hn).mpr (le_add_of_nonneg_right he.1.le)
  rw [norm_mul, Complex.norm_real (ratio ε (x i) (x j)), Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (weight_bound hγ he x)

end Thermal.Angle
