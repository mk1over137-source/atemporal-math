/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PoissonFields

@[expose] public section

/-!
# Joint regularity of Abel fields and their first time derivatives

The same summable bound on every strip s ≥ a > 0 controls the positive
frequency series, its time derivative and the limit at infinity.
-/

open Real Filter Topology Set

noncomputable section

namespace Thermal.Poisson

variable {t : ℕ → ℂ} {s : ℝ}

/-- The contribution of one positive frequency to the m-th Euler derivative. -/
def wave (t : ℕ → ℂ) (m k : ℕ) (s : ℝ) (x : Circle) : ℝ :=
  ((k : ℝ) + 1) ^ m * (abelMode t s k * (x : ℂ) ^ (k + 1)).re

/-- Real part of the m-th Euler derivative. -/
def field (t : ℕ → ℂ) (m : ℕ) (s : ℝ) (x : Circle) : ℝ := ∑' k, wave t m k s x

private theorem wave_eq (t : ℕ → ℂ) (m k : ℕ) (s : ℝ) (x : Circle) :
    wave t m k s x = ((k : ℝ) + 1) ^ m *
      (exp (-((k : ℝ) + 1) * s) * (t k * (x : ℂ) ^ (k + 1)).re) := by
  rw [wave, abelMode, smul_mul_assoc, Complex.real_smul, Complex.re_ofReal_mul]

private theorem wave_bound (t : ℕ → ℂ) (m k : ℕ) {a : ℝ} (hs : a ≤ s) (x : Circle) :
    ‖wave t m k s x‖ ≤ ((k : ℝ) + 1) ^ m * ‖abelMode t a k‖ := by
  rw [wave, norm_mul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  simp only [abelMode, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (by positivity)))) (norm_nonneg _)

private theorem wave_deriv (t : ℕ → ℂ) (m k : ℕ) (s : ℝ) (x : Circle) :
    HasDerivAt (fun r => wave t m k r x) (-wave t (m + 1) k s x) s := by
  simp_rw [wave_eq]
  refine ((((hasDerivAt_id' s).const_mul _).exp.mul_const _).const_mul _).congr_deriv ?_
  rw [pow_succ]
  ring

private theorem wave_cont (t : ℕ → ℂ) (m k : ℕ) :
    Continuous (fun z : ℝ × Circle => wave t m k z.1 z.2) := by
  simp_rw [wave_eq]
  have hz : Continuous (fun z : ℝ × Circle => (z.2 : ℂ)) :=
    continuous_subtypeVal.comp continuous_snd
  exact continuous_const.mul (((continuous_const.mul continuous_fst).rexp).mul
    (Complex.continuous_re.comp (continuous_const.mul (hz.pow _))))

theorem field_cont (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (m : ℕ) {z : ℝ × Circle} (hz : 0 < z.1) :
    ContinuousAt (fun r : ℝ × Circle => field t m r.1 r.2) z := by
  let S : Set (ℝ × Circle) := Prod.fst ⁻¹' Ioi (z.1 / 2)
  have hs : S ∈ 𝓝 z := (continuous_fst : Continuous (Prod.fst : ℝ × Circle → ℝ)).continuousAt
    |>.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hz))
  have hb (k : ℕ) (r : ℝ × Circle) (hr : r ∈ S) :
      ‖wave t m k r.1 r.2‖ ≤ ((k : ℝ) + 1) ^ m * ‖abelMode t (z.1 / 2) k‖ := by
    change z.1 / 2 < r.1 at hr
    exact wave_bound t m k hr.le r.2
  have hc := continuousOn_tsum (s := S) (f := fun (k : ℕ) (r : ℝ × Circle) => wave t m k r.1 r.2)
    (fun k => (wave_cont t m k).continuousOn) (abel_summable ht (half_pos hz) m) hb
  exact hc.continuousAt hs

theorem field_deriv (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (m : ℕ) (x : Circle) :
    HasDerivAt (fun r => field t m r x) (-field t (m + 1) s x) s := by
  have hmem : s ∈ Ioi (s / 2) := half_lt_self hs
  unfold field
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k r => wave t m k r x) (g' := fun k r => -wave t (m + 1) k r x)
    (abel_summable ht (half_pos hs) (m + 1)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun k r _ => wave_deriv t m k r x) ?_ hmem
    ((abel_summable ht hs m).of_norm_bounded fun k => wave_bound t m k le_rfl x) hmem
  intro k r hr
  rw [norm_neg]
  exact wave_bound t _ k (le_of_lt hr) x

theorem field_limit (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (m : ℕ) (x : Circle) : Tendsto (fun s => field t m s x) atTop (𝓝 0) := by
  rw [← show (∑' _ : ℕ, (0 : ℝ)) = 0 from tsum_zero]
  refine tendsto_tsum_of_dominated_convergence (f := fun s k => wave t m k s x)
    (abel_summable ht zero_lt_one m) (fun k => ?_) ?_
  · have hr : Tendsto (fun z : ℝ => -((k : ℝ) + 1) * z) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
    simp_rw [wave_eq]
    simpa [Function.comp_def] using (((Real.tendsto_exp_atBot.comp hr).mul_const
      (t k * (x : ℂ) ^ (k + 1)).re).const_mul (((k : ℝ) + 1) ^ m))
  · filter_upwards [eventually_ge_atTop 1] with s hs
    exact fun k => wave_bound t m k hs x

theorem field_bound (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (m : ℕ) (hs : 1 ≤ s) (x : Circle) :
    field t m s x ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ m * ‖abelMode t 1 k‖ := by
  have hb := abel_summable ht zero_lt_one m
  have h (k) := wave_bound t m k hs x
  exact (hb.of_norm_bounded h).tsum_le_tsum (fun k => (le_abs_self _).trans (h k)) hb

theorem V_eq (t : ℕ → ℂ) (hs : 0 < s) (x : Circle) : V t s x = field t 0 s x := by
  simp [V, hs, field, wave]

theorem p_eq (n : ℕ) (t : ℕ → ℂ) (hs : 0 < s) (x : Circle) :
    p n t s x = 1 + 2 / (n : ℝ) * field t 1 s x := by
  simp only [p, ite_eq_left hs, field, wave, pow_one, radial_eq, mul_assoc,
    Complex.real_smul, Complex.re_ofReal_mul]

theorem V'_eq (t : ℕ → ℂ) (s : ℝ) (x : Circle) : V' t s x = -field t 1 s x := by
  simp only [V', field, wave, pow_one, radial_eq, mul_assoc,
    Complex.real_smul, Complex.re_ofReal_mul]

theorem p'_eq (n : ℕ) (t : ℕ → ℂ) (s : ℝ) (x : Circle) :
    p' n t s x = -(2 / (n : ℝ) * field t 2 s x) := by
  simp only [p', field, wave, sq, radial_eq, mul_assoc, Complex.real_smul,
    Complex.re_ofReal_mul]

variable (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
include ht

theorem V_deriv (hs : 0 < s) (x : Circle) :
    HasDerivAt (fun r => V t r x) (V' t s x) s := by
  rw [V'_eq]
  refine (field_deriv ht hs 0 x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr using V_eq t hr x

theorem p_deriv (n : ℕ) (hs : 0 < s) (x : Circle) :
    HasDerivAt (fun r => p n t r x) (p' n t s x) s := by
  rw [p'_eq, ← mul_neg]
  refine (((field_deriv ht hs 1 x).const_mul _).const_add 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr using p_eq n t hr x

theorem V_cont {z : ℝ × Circle} (hz : 0 < z.1) :
    ContinuousAt (fun r : ℝ × Circle => V t r.1 r.2) z := by
  refine (field_cont ht 0 hz).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)] with r hr
  exact V_eq t hr r.2

theorem p_cont (n : ℕ) {z : ℝ × Circle} (hz : 0 < z.1) :
    ContinuousAt (fun r : ℝ × Circle => p n t r.1 r.2) z := by
  refine ((continuousAt_const (y := (1 : ℝ))).add
    ((continuousAt_const (y := 2 / (n : ℝ))).mul (field_cont ht 1 hz))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)] with r hr
  exact p_eq n t hr r.2

theorem V_continuous (s : ℝ) : Continuous (V t s) := by
  by_cases h : 0 < s
  · exact continuous_iff_continuousAt.mpr fun x =>
      (V_cont ht (z := (s, x)) h).comp (continuousAt_const.prodMk continuousAt_id)
  simp [show V t s = fun _ => 0 by funext; simp [V, h]]
  exact continuous_const

theorem p_continuous (n : ℕ) (s : ℝ) : Continuous (p n t s) := by
  by_cases h : 0 < s
  · exact continuous_iff_continuousAt.mpr fun x =>
      (p_cont ht n (z := (s, x)) h).comp (continuousAt_const.prodMk continuousAt_id)
  simp [show p n t s = fun _ => 1 by funext; simp [p, h]]
  exact continuous_const

end Thermal.Poisson
