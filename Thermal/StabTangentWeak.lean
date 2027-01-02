/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Chords
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Testing products of signed densities on the circle

It is enough that one factor has vanishing Fourier moments, provided every
factor is bounded in L¹. The other factors need not converge. Uniform
approximation uses the dense span of the characters of a finite torus.
-/

open MeasureTheory Filter Set Topology UnitAddTorus
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability

private def coord : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm

variable {ν : Measure Circle} {n : ℕ} {B : ℝ}

private theorem character_limit {v : ℕ → Circle → ℝ}
    (hz : ∀ j, ∫ z, v j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (v j) k) atTop (𝓝 0)) (k : ℤ) :
    Tendsto (fun j => ∫ z, AddCircle.fourier k (coord z) * (v j z : ℂ) ∂ν) atTop (𝓝 0) := by
  have aux (l : ℕ) :
      Tendsto (fun j => ∫ z, AddCircle.fourier (l : ℤ) (coord z) * (v j z : ℂ) ∂ν)
        atTop (𝓝 0) := by
    have hx (z : Circle) : AddCircle.fourier (l : ℤ) (coord z) = (z : ℂ) ^ l := by
      rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
        ← AddCircle.homeomorphCircle_apply one_ne_zero, coord,
        Homeomorph.apply_symm_apply, Circle.coe_zpow, zpow_natCast]
    simp_rw [hx, mul_comm (_ ^ l)]
    cases l with
    | zero => simp [integral_complex_ofReal, hz]
    | succ l =>
      simp_rw [← circle_moment]
      simpa only [map_zero, smul_zero] using ((hm l).conj.const_smul (l + 1 : ℝ))
  cases k with
  | ofNat l => exact aux l
  | negSucc l =>
    rw [Int.negSucc_eq, ← Nat.cast_succ]
    have he (j : ℕ) (z : Circle) :
        AddCircle.fourier (-↑(l + 1 : ℕ)) (coord z) * (v j z : ℂ) =
          conj (AddCircle.fourier (↑(l + 1 : ℕ)) (coord z) * (v j z : ℂ)) := by
      rw [AddCircle.fourier_neg, map_mul, Complex.conj_ofReal]
    simp_rw [he, integral_conj]
    simpa only [map_zero] using (aux (l + 1)).conj

private theorem character_bound {v : Circle → ℝ} (hv : Integrable v ν)
    (hb : ∫ z, |v z| ∂ν ≤ B) (l : ℤ) :
    ‖∫ z, AddCircle.fourier l (coord z) * (v z : ℂ) ∂ν‖ ≤ B := by
  refine (norm_integral_le_of_norm_le hv.abs (ae_of_all _ fun z => ?_)).trans hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (((AddCircle.fourier l).norm_coe_le_norm (coord z)).trans (AddCircle.fourier_norm l).le)

private theorem prod_limit {a : ℕ → Fin n → ℂ} {i : Fin n}
    (hb : ∀ j l, ‖a j l‖ ≤ B) (ha : Tendsto (fun j => a j i) atTop (𝓝 0)) :
    Tendsto (fun j => ∏ l, a j l) atTop (𝓝 0) := by
  let s := Finset.univ.erase i
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (g := fun j => ‖a j i‖ * B ^ s.card) (fun j => ?_) ?_)
  · rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.prod_const]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hb j l)) (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using ha.norm.mul_const (B ^ s.card)

variable [IsFiniteMeasure ν] {u : ℕ → Fin n → Circle → ℝ}

private theorem product_integrable (hu : ∀ j i, Integrable (u j i) ν)
    (j : ℕ) (g : C(UnitAddTorus (Fin n), ℂ)) :
    Integrable (fun x : Fin n → Circle =>
      g (fun i => coord (x i)) * ∏ i, (u j i (x i) : ℂ)) (Measure.pi fun _ => ν) := by
  have hi := Integrable.fintype_prod
    (f := fun i z => (u j i z : ℂ)) (μ := fun _ => ν) fun i => (hu j i).ofReal
  have hc : Continuous (fun x : Fin n → Circle => g fun i => coord (x i)) :=
    g.continuous.comp (continuous_pi fun i => coord.continuous.comp (continuous_apply i))
  exact hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun _ => g.norm_coe_le_norm _)

private theorem span_limit (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (a : Fin n)
    (hz : ∀ j, ∫ z, u j a z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (u j a) k) atTop (𝓝 0))
    (g : C(UnitAddTorus (Fin n), ℂ)) (hg : g ∈ Submodule.span ℂ (range mFourier)) :
    Tendsto (fun j => ∫ x, g (fun i => coord (x i)) * ∏ i, (u j i (x i) : ℂ)
      ∂Measure.pi (fun _ => ν)) atTop (𝓝 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, rfl⟩ := hg
    have he (j : ℕ) : (∫ x, mFourier k (fun i => coord (x i)) * ∏ i, (u j i (x i) : ℂ)
        ∂Measure.pi (fun _ => ν)) =
        ∏ i, ∫ z, AddCircle.fourier (k i) (coord z) * (u j i z : ℂ) ∂ν := by
      simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
      exact integral_fintype_prod_eq_prod (fun i z =>
        AddCircle.fourier (k i) (coord z) * (u j i z : ℂ))
    simp_rw [he]
    exact prod_limit (fun j i => character_bound (hu j i) (hb j i) (k i))
      (i := a) (character_limit (v := fun j => u j a) hz hm (k a))
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [add_apply, add_mul,
      integral_add (product_integrable hu _ _) (product_integrable hu _ _)]
    simpa only [add_zero] using hf.add hg
  | smul c f _ hf =>
    simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    simpa only [mul_zero] using hf.const_mul c

private theorem uniform_bound (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (j : ℕ) (g : C(UnitAddTorus (Fin n), ℂ)) :
    ‖∫ x, g (fun i => coord (x i)) * ∏ i, (u j i (x i) : ℂ)
      ∂Measure.pi (fun _ => ν)‖ ≤ ‖g‖ * B ^ n := by
  have hi := Integrable.fintype_prod (f := fun i z => |u j i z|) (μ := fun _ => ν)
    fun i => (hu j i).abs
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖g‖) (ae_of_all _ fun x => ?_)).trans ?_
  · simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i z => |u j i z|)]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => integral_nonneg (fun z => abs_nonneg (u j i z)) (μ := ν))
      (fun i _ => hb j i)
    simpa using mul_le_mul_of_nonneg_left h (norm_nonneg g)

private theorem continuous_limit (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (a : Fin n)
    (hz : ∀ j, ∫ z, u j a z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (u j a) k) atTop (𝓝 0))
    (g : C(UnitAddTorus (Fin n), ℂ)) :
    Tendsto (fun j => ∫ x, g (fun i => coord (x i)) * ∏ i, (u j i (x i) : ℂ)
      ∂Measure.pi (fun _ => ν)) atTop (𝓝 0) := by
  have hd : g ∈ (Submodule.span ℂ (range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  have hB : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans (hb 0 a)
  change g ∈ closure (↑(Submodule.span ℂ (range (mFourier (d := Fin n)))) : Set C(UnitAddTorus (Fin n), ℂ)) at hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  obtain ⟨p, hp, hgp⟩ := Metric.mem_closure_iff.mp hd (ε / 2 / (B ^ n + 1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hgp
  filter_upwards [Metric.tendsto_nhds.mp (span_limit hu hb a hz hm p hp) (ε / 2) he] with j hj
  rw [dist_zero_right] at hj ⊢
  have hb' := uniform_bound hu hb j (g - p)
  simp only [sub_apply, sub_mul,
    integral_sub (product_integrable hu _ _) (product_integrable hu _ _)] at hb'
  refine lt_of_le_of_lt (norm_le_norm_sub_add _ (∫ x, p (fun i => coord (x i)) *
    ∏ i, (u j i (x i) : ℂ) ∂Measure.pi (fun _ => ν))) ?_
  linarith only [hb', hj, hgp, norm_nonneg (g - p)]

/-- One weakly null factor suffices in tensor integrals against continuous tests. -/
theorem tensor_limit (ν : Measure Circle) [IsFiniteMeasure ν] (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (a : Fin n)
    (hz : ∀ j, ∫ z, u j a z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (u j a) k) atTop (𝓝 0))
    {h : (Fin n → Circle) → ℝ} (hh : Continuous h) :
    Tendsto (fun j => ∫ x, h x * ∏ i, u j i (x i) ∂Measure.pi (fun _ => ν))
      atTop (𝓝 0) := by
  let g : C(UnitAddTorus (Fin n), ℂ) := ⟨fun x => h (fun i => coord.symm (x i)),
    Complex.continuous_ofReal.comp (hh.comp <|
      continuous_pi fun i => coord.symm.continuous.comp (continuous_apply i))⟩
  have ht := continuous_limit hu hb a hz hm g
  simp only [g, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, integral_complex_ofReal] at ht
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht

/-- One-variable consequence of the tensor test. -/
theorem one_limit (ν : Measure Circle) [IsFiniteMeasure ν] {w : ℕ → Circle → ℝ}
    (hw : ∀ j, Integrable (w j) ν) {B : ℝ} (hb : ∀ j, ∫ z, |w j z| ∂ν ≤ B)
    (hz : ∀ j, ∫ z, w j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (w j) k) atTop (𝓝 0))
    {h : Circle → ℝ} (hh : Continuous h) :
    Tendsto (fun j => ∫ z, w j z * h z ∂ν) atTop (𝓝 0) := by
  have ht := tensor_limit ν (u := fun j (_ : Fin 1) => w j)
    (fun j _ => hw j) (fun j _ => hb j) 0 hz hm
    (h := fun x => h (x 0)) (hh.comp (continuous_apply _))
  refine ht.congr fun j => ?_
  rw [← (measurePreserving_funUnique ν (Fin 1)).integral_comp' (fun z => w j z * h z)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change h (x 0) * ∏ i, w j (x i) = w j (x 0) * h (x 0)
    simp [mul_comm]

/-- Two-variable test in iterated integral notation. -/
theorem mixed_pair_limit (ν : Measure Circle) [IsFiniteMeasure ν] {w : ℕ → Circle → ℝ}
    (hw : ∀ j, Integrable (w j) ν) {B : ℝ} (hb : ∀ j, ∫ z, |w j z| ∂ν ≤ B)
    (hz : ∀ j, ∫ z, w j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (w j) k) atTop (𝓝 0))
    {u : ℕ → Circle → ℝ} (hu : ∀ j, Integrable (u j) ν)
    {C : ℝ} (huB : ∀ j, ∫ z, |u j z| ∂ν ≤ C)
    {h : Circle × Circle → ℝ} (hh : Continuous h) :
    Tendsto (fun j => ∫ x, ∫ y, w j x * u j y * h (x,y) ∂ν ∂ν) atTop (𝓝 0) := by
  let f (j : ℕ) (i : Fin 2) := if i = 0 then w j else u j
  have hf (j i) : Integrable (f j i) ν := by unfold f; split <;> solve | exact hw j | exact hu j
  have hb' (j i) : (∫ z, |f j i z| ∂ν) ≤ max B C := by
    unfold f
    split
    · exact le_max_of_le_left (hb j)
    · exact le_max_of_le_right (huB j)
  have ht := tensor_limit ν hf hb' 0 hz hm
    (h := fun x => h (x 0, x 1))
    (hh.comp ((continuous_apply _).prodMk (continuous_apply _)))
  have hi (j) : Integrable (fun z : Circle × Circle => w j z.1 * u j z.2 * h z)
      (ν.prod ν) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
    exact ((hw j).mul_prod (hu j)).mul_bdd hh.aestronglyMeasurable
      (ae_of_all _ fun z => hC z (mem_univ _))
  refine ht.congr fun j => ?_
  rw [← integral_prod _ (hi j), ← (measurePreserving_finTwoArrow ν).integral_comp']
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change h (x 0, x 1) * ∏ i, f j i (x i) = w j (x 0) * u j (x 1) * h (x 0, x 1)
    simp [Fin.prod_univ_two, f, mul_comm]

end Thermal.Stability
