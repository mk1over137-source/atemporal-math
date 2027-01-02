/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Thermal.DysonMoments

@[expose] public section

/-!
# Compact moment matching for a possible negative power

The approximation argument of Thermal.DysonMoments is applied to bounded
continuous test functions. This identifies the entire weighted distribution
before evaluating at a singular function. Only equality of integrals is
asserted initially. Integrability follows separately from a positive value.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

/-- A compact representation in the range of powers used for the circular moment. -/
def CompactTransform (F : ℝ → ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (B : ℝ), (∀ᵐ x ∂μ, x ∈ Icc 0 B) ∧
    ∀ s : ℝ, -(1 / 2) < s → F s = ∫ x, x ^ s ∂μ

variable {F G : ℝ → ℝ}

theorem CompactTransform.of_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ᵐ x ∂μ, f x ∈ Icc 0 B)
    (h : ∀ s : ℝ, -(1 / 2) < s → F s = ∫ x, f x ^ s ∂μ) : CompactTransform F := by
  refine ⟨μ.map f, inferInstance, B, (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr hb, ?_⟩
  intro s hs
  rw [h s hs]
  exact (integral_map hf.aemeasurable (measurable_id.pow_const s).aestronglyMeasurable).symm

theorem CompactTransform.mul (hF : CompactTransform F) (hG : CompactTransform G) :
    CompactTransform (fun s => F s * G s) := by
  obtain ⟨μ, hμ, B, hB, hF⟩ := hF
  obtain ⟨ν, hν, C, hC, hG⟩ := hG
  have hp : ∀ᵐ z ∂μ.prod ν, z.1 ∈ Icc 0 B ∧ z.2 ∈ Icc 0 C := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc))).mpr
    exact hB.mono fun _ hx => hC.mono fun _ hy => ⟨hx, hy⟩
  refine .of_map (μ.prod ν) (fun z => z.1 * z.2) (measurable_fst.mul measurable_snd)
    (B := B * C) ?_ ?_
  · exact hp.mono fun _ h => ⟨mul_nonneg h.1.1 h.2.1, mul_le_mul h.1.2 h.2.2 h.2.1
      (h.1.1.trans h.1.2)⟩
  intro s hs
  rw [hF s hs, hG s hs, ← integral_prod_mul]
  exact integral_congr_ae (hp.mono fun _ h => (Real.mul_rpow h.1.1 h.2.1).symm)

theorem CompactTransform.prod (f : ℕ → ℝ → ℝ) (hf : ∀ j, CompactTransform (f j)) (n : ℕ) :
    CompactTransform (fun s => ∏ j ∈ Finset.range n, f j s) := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac 1, inferInstance, 1, (ae_dirac_iff measurableSet_Icc).mpr
      ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro s _
    simp
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (hf n)

private theorem compact_test {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : IntegrableOn f (Icc 0 B) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hb] at h

private theorem polynomial_test {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B C : ℝ} (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) (hc : ∀ᵐ x ∂ν, x ∈ Icc 0 C)
    (h : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν) (p : _root_.Polynomial ℝ) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [_root_.Polynomial.eval_add]
    rw [integral_add (compact_test hb p.continuous) (compact_test hb q.continuous),
      integral_add (compact_test hc p.continuous) (compact_test hc q.continuous), hp, hq]
  | monomial k a =>
    simp_rw [_root_.Polynomial.eval_monomial, integral_const_mul, h]

private theorem approx_error {μ : Measure ℝ} [IsFiniteMeasure μ] {B ε : ℝ}
    (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) (f : BoundedContinuousFunction ℝ ℝ)
    (p : _root_.Polynomial ℝ) (hp : ∀ x ∈ Icc 0 B, |p.eval x - f x| < ε) :
    |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ ε * μ.real univ := by
  rw [← integral_sub (compact_test hb p.continuous)
    (compact_test hb f.continuous), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (hb.mono fun x hx => (Real.norm_eq_abs _).le.trans (hp x hx).le)

private theorem compact_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B C : ℝ} (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) (hc : ∀ᵐ x ∂ν, x ∈ Icc 0 C)
    (h : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let ε := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| / (μ.real univ + ν.real univ + 1)
  have hp : 0 < μ.real univ + ν.real univ + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg measureReal_nonneg measureReal_nonneg) one_pos
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hp
  obtain ⟨p, hpoly⟩ := exists_polynomial_near_of_continuousOn 0 (max B C) f
    f.continuous.continuousOn ε he
  have a := approx_error hb f p (fun x hx => hpoly x (Icc_subset_Icc_right (le_max_left B C) hx))
  have b := approx_error hc f p (fun x hx => hpoly x (Icc_subset_Icc_right (le_max_right B C) hx))
  rw [abs_sub_comm] at a
  rw [← polynomial_test hb hc h p] at b
  have hle := (abs_sub_le _ _ _).trans (add_le_add a b)
  have heq : ε * (μ.real univ + ν.real univ + 1) =
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| := div_mul_cancel₀ _ hp.ne'
  linarith only [hle, heq, he]

/-- Match the measures first. The requested power need not be continuous at zero. -/
theorem CompactTransform.ext (hF : CompactTransform F) (hG : CompactTransform G)
    (h : ∀ k : ℕ, F k = G k) {s : ℝ} (hs : -(1 / 2) < s) : F s = G s := by
  obtain ⟨μ, hμ, B, hB, hF⟩ := hF
  obtain ⟨ν, hν, C, hC, hG⟩ := hG
  have hk (k : ℕ) : (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν := by
    have he : -(1 / 2 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have e := h k
    rw [hF k he, hG k he] at e
    simpa only [Real.rpow_natCast] using e
  rw [hF s hs, hG s hs, compact_unique hB hC hk]

end Thermal.Stability.Rate.Leading.Morris
