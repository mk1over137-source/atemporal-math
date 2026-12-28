module

public import FccLineSlice
import Mathlib.MeasureTheory.Integral.Prod

/-! P20. The ball average of an integral along a segment. -/

public section

open Metric MeasureTheory Filter

namespace Fcc

private theorem linePullback {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {M : ℝ} {d : Point → ℝ}
    (hd : Measurable d) (hn : ∀ z, 0 ≤ d z) (hb : ∀ z, d z ≤ M)
    (f : T → Point) (hf : Measurable f) : Integrable (fun p => d (f p)) μ := by
  apply Integrable.of_bound (hd.comp hf).aestronglyMeasurable M
  exact Eventually.of_forall fun p => by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hb _

private theorem lineUpperHalf {a : Point} {t s : ℝ} {d : Point → ℝ}
    (hi : IntegrableOn d (ball a t)) (hn : ∀ z, 0 ≤ d z)
    (hs : 1 / 2 ≤ s) (hu : s ≤ 1) :
    (∫ x in ball a t, ∫ y in ball a t, d ((1 - s) • x + s • y)) ≤
      8 * volume.real (ball a t) * ∫ z in ball a t, d z := by
  calc
    _ ≤ ∫ _ in ball a t, 8 * ∫ z in ball a t, d z := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => hn _)
        (integrableOn_const measure_ball_lt_top.ne)
      exact ae_restrict_of_forall_mem measurableSet_ball fun _ hx => lineSlice hi hn hx hs hu
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring

private theorem lineFixed {a : Point} {t s : ℝ} {d : Point → ℝ}
    (hi : IntegrableOn d (ball a t)) (hn : ∀ z, 0 ≤ d z)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let μ := (volume : Measure Point).restrict (ball a t)
    (∫ p : Point × Point, d ((1 - s) • p.1 + s • p.2) ∂(μ.prod μ)) ≤
      8 * volume.real (ball a t) * ∫ z in ball a t, d z := by
  intro μ
  by_cases hxy : Integrable (fun p : Point × Point => d ((1 - s) • p.1 + s • p.2)) (μ.prod μ)
  · by_cases hmid : 1 / 2 ≤ s
    · rw [integral_prod _ hxy]
      exact lineUpperHalf hi hn hmid hs.2
    · rw [integral_prod_symm _ hxy]
      have hrev := lineUpperHalf hi hn (s := 1 - s) (by linarith) (sub_le_self _ hs.1)
      simpa only [sub_sub_cancel, add_comm] using hrev
  -- This gives the bound for every s. Fubini gives integrable slices for a.e. s.
  · rw [integral_undef hxy]
    exact mul_nonneg (by positivity) (integral_nonneg hn)

/-- The integral of the segment average over both endpoints in a ball
is at most eight times the ball volume times the ball integral. -/
theorem lineAverageBound (a : Point) {t M : ℝ} {d : Point → ℝ}
    (hd : Measurable d) (hn : ∀ z, 0 ≤ d z) (hb : ∀ z, d z ≤ M) :
    let B := ball a t
    let G := fun x y : Point => ∫ s in Set.Icc (0 : ℝ) 1, d ((1 - s) • x + s • y)
    (∀ x ∈ B, IntegrableOn (G x) B) ∧ IntegrableOn (fun x => ∫ y in B, G x y) B ∧
      (∫ x in B, ∫ y in B, G x y) ≤ 8 * volume.real B * ∫ z in B, d z := by
  let μ := (volume : Measure Point).restrict (ball a t)
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let f := fun (p : Point × Point) (s : ℝ) => d ((1 - s) • p.1 + s • p.2)
  have hi : IntegrableOn d (ball a t) := linePullback hd hn hb id measurable_id (μ := μ)
  have h : Integrable (Function.uncurry f) ((μ.prod μ).prod ν) :=
    linePullback hd hn hb (μ := (μ.prod μ).prod ν)
      (fun p : (Point × Point) × ℝ => (1 - p.2) • p.1.1 + p.2 • p.1.2) (by fun_prop)
  refine ⟨?_, h.integral_prod_left.integral_prod_left, ?_⟩
  · intro x _
    have hx : Integrable (fun p : Point × ℝ => f (x, p.1) p.2) (μ.prod ν) :=
      linePullback hd hn hb (μ := μ.prod ν)
        (fun p : Point × ℝ => (1 - p.2) • x + p.2 • p.1) (by fun_prop)
    exact hx.integral_prod_left
  calc
    _ = ∫ p, ∫ s, f p s ∂ν ∂(μ.prod μ) := (integral_prod _ h.integral_prod_left).symm
    _ = ∫ s, ∫ p, f p s ∂(μ.prod μ) ∂ν := integral_integral_swap h
    _ ≤ ∫ _ in Set.Icc (0 : ℝ) 1, 8 * volume.real (ball a t) * ∫ z in ball a t, d z := by
      apply setIntegral_mono_on h.integral_prod_right (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc
      exact fun _ hs => lineFixed hi hn hs
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc]; norm_num

end Fcc
