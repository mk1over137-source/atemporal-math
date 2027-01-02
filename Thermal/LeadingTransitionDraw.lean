/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionLimit

@[expose] public section

/-!
# A marked integral on a fixed product space
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {m n : ℕ} {a : ℂ} {p : Circle} {g d s B : ℝ}
    {f : (Fin (m + 1) → Circle) → ℝ}

/-- Evaluation on the inverse angular cumulative coordinate with its Jacobian. -/
def draw (a : ℂ) (p : Circle) (s g d : ℝ) (f : (Fin (m + 1) → Circle) → ℝ)
    (q : ℝ × (Fin m → Circle)) :=
  (d + phase g d q.1) ^ (2 * g) *
    (spike a g (sample p s g d q.1) * f (prepend (sample p s g d q.1) q.2))

theorem prepend_meas (m : ℕ) :
    Measurable (fun q : Circle × (Fin m → Circle) => prepend q.1 q.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases measurable_fst (fun j => ?_) i
  simp_rw [prepend, Fin.cons_succ]
  exact (measurable_pi_apply j).comp measurable_snd

theorem draw_meas (ha : ‖a‖ < 1) (p : Circle) (s g : ℝ) (hd : 0 < d)
    (hf : Measurable f) : Measurable (draw a p s g d f) := by
  have hh : Measurable (Prod.fst : ℝ × (Fin m → Circle) → ℝ) := measurable_fst
  have hm := (sample_meas p s g hd).comp hh
  have hv := (phase_meas g hd).comp hh
  exact ((measurable_const.add hv).pow_const _).mul
    (((spike_cont ha g).measurable.comp hm).mul
      (hf.comp ((prepend_meas _).comp (hm.prodMk measurable_snd))))

theorem draw_eq (ha : ‖a‖ < 1) (p : Circle) (s g : ℝ) (hd : 0 < d)
    (f : (Fin (m + 1) → Circle) → ℝ) (q : ℝ × (Fin m → Circle)) :
    draw a p s g d f q =
      ((d + phase g d q.1) / den a (sample p s g d q.1)) ^ (2 * g) *
        f (prepend (sample p s g d q.1) q.2) := by
  rw [draw, spike, ← mul_assoc, ← div_eq_mul_inv, Real.div_rpow
    (add_nonneg hd.le (phase_range g hd q.1).1) (den_pos ha _).le]

theorem draw_bound (ha : ‖a‖ < 1) (hr : Cap.radial a p) (he : 1 - ‖a‖ = d)
    (hs : s = 1 ∨ s = -1) (hg : 0 < g) (hu : g < 1) (hd : 0 < d)
    (hf : ∀ z, ‖f z‖ ≤ B) (q : ℝ × (Fin m → Circle)) :
    ‖draw a p s g d f q‖ ≤ 5 ^ 2 * B := by
  have hh := div_nonneg (add_nonneg hd.le (phase_range g hd q.1).1)
    (den_pos ha (sample p s g d q.1)).le
  have hk := (div_le_iff₀ (den_pos ha _)).mpr (sample_den_bound hr he hd hs g q.1)
  rw [draw_eq ha p s g hd, norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hh _)]
  exact mul_le_mul (power_upper hg.le hu.le hh (by norm_num) hk) (hf _) (norm_nonneg _)
    (by norm_num)

theorem spike_bound (ha : ‖a‖ < 1) (g : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖spike a g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (spike_cont ha g).continuousOn
  exact ⟨|C| + 1, by positivity, fun z =>
    (hC z (mem_univ z)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

end Thermal.Stability.Rate.Leading.Transition
