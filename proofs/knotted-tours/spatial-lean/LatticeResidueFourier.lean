/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeGradient
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.ValMinAbs

/-! # Exact inversion for the probability of an integer congruence class

The signed least representatives put all character evaluations inside
the closed frequency period, including the endpoint for even moduli. -/

open MeasureTheory Filter Topology Finset
open scoped Real
namespace LatticeLimit
noncomputable section

variable {q : ℕ} [NeZero q]

/-- Frequency in the period of length T for the index j modulo q. -/
def residueFreq (T : ℝ) (j : ZMod q) : ℝ := j.valMinAbs * (T / q)

theorem residueFreq_le {T : ℝ} (hT : 0 ≤ T) (j : ZMod q) : |residueFreq T j| ≤ T / 2 := by
  have h : |(j.valMinAbs : ℝ)| * 2 ≤ q := by
    have hh : |j.valMinAbs| * 2 ≤ (q : ℤ) := by
      rw [←abs_of_pos (by decide : (0 : ℤ) < 2),←abs_mul,abs_le]
      exact ⟨j.valMinAbs_mem_Ioc.1.le,j.valMinAbs_mem_Ioc.2⟩
    exact_mod_cast hh
  unfold residueFreq
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ T / q),← mul_div_assoc,
    div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hT]

theorem residue_char (μ : ProbabilityMeasure ℤ) {T : ℝ} (hT : T ≠ 0) (j : ZMod q) :
    charFun (scaled μ T) (2 * π * residueFreq T j) =
      ∫ k : ℤ, ZMod.stdAddChar (j * (k : ZMod q)) ∂(μ : Measure ℤ) := by
  rw [scaled,charFun_apply_real,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with k
  rw [show j * (k : ZMod q) = ↑(j.valMinAbs * k : ℤ) by rw [Int.cast_mul,ZMod.coe_valMinAbs],
    ZMod.stdAddChar_coe]
  unfold residueFreq
  push_cast
  congr 1
  field_simp

private theorem residue_sum (u k : ℤ) :
    (∑ j : ZMod q, ZMod.stdAddChar (j * ((k : ZMod q) - (u : ZMod q)))) =
      ({k : ℤ | u ≡ k [ZMOD (q : ℤ)]} : Set ℤ).indicator (fun _ => (q : ℂ)) k := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  simp only [sub_eq_zero,Set.indicator,Set.mem_ofPred_eq,←ZMod.intCast_eq_intCast_iff]
  split
  · next h => simp [h]
  · next h => simp [Ne.symm h]

/-- Positive Fourier sign at the frequencies, negative sign at the
specified residue. -/
theorem residue_inversion (μ : ProbabilityMeasure ℤ) {T : ℝ} (hT : T ≠ 0) (u : ℤ) :
    (∑ j : ZMod q, ZMod.stdAddChar (j * -(u : ZMod q)) *
      charFun (scaled μ T) (2 * π * residueFreq T j)) =
      (q : ℂ) * (μ : Measure ℤ).real {k | u ≡ k [ZMOD (q : ℤ)]} := by
  let g (j : ZMod q) (k : ℤ) := ZMod.stdAddChar (j * ((k : ZMod q) - (u : ZMod q)))
  have hi (j : ZMod q) : Integrable (g j) (μ : Measure ℤ) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with k
    exact (Circle.norm_coe _).le
  have he (j : ZMod q) :
      ZMod.stdAddChar (j * -(u : ZMod q)) * charFun (scaled μ T) (2 * π * residueFreq T j) =
        ∫ k, g j k ∂(μ : Measure ℤ) := by
    rw [residue_char _ hT,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    rw [←AddChar.map_add_eq_mul,←mul_add,add_comm,←sub_eq_add_neg]
  rw [sum_congr rfl (fun j _ => he j),←integral_finsetSum _ (fun j _ => hi j)]
  simp only [g,residue_sum,integral_indicator_const _ (Set.to_countable _).measurableSet,
    Complex.real_smul,mul_comm]

/-- The relative error is controlled uniformly in the residue by the
nonzero frequencies. -/
theorem residue_error (μ : ProbabilityMeasure ℤ) (T : ℝ) (u : ℤ) :
    |(q : ℝ) * (μ : Measure ℤ).real {k | u ≡ k [ZMOD (q : ℤ)]} - 1| ≤
      ∑ j ∈ (univ : Finset (ZMod q)).erase 0,
        ‖charFun (scaled μ T) (2 * π * residueFreq T j)‖ := by
  let s := if T = 0 then 1 else T
  have hs : s ≠ 0 := by unfold s; split <;> simp_all
  have hm (j : ZMod q) :
      ‖charFun (scaled μ s) (2 * π * residueFreq s j)‖ ≤
        ‖charFun (scaled μ T) (2 * π * residueFreq T j)‖ := by
    by_cases ht : T = 0
    · subst T
      apply (norm_charFun_le_one _).trans
      simp [residueFreq,charFun_zero]
    · simp [s,ht]
  refine le_trans ?_ (sum_le_sum fun j _ => hm j)
  let f (j : ZMod q) := ZMod.stdAddChar (j * -(u : ZMod q)) *
    charFun (scaled μ s) (2 * π * residueFreq s j)
  have h := norm_sum_le ((univ : Finset (ZMod q)).erase 0) f
  have hz : f 0 = 1 := by simp [f,residueFreq,charFun_zero]
  rw [sum_erase_eq_sub (mem_univ _),hz] at h
  unfold f at h
  rw [residue_inversion μ hs u] at h
  simpa only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_one,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,
    ZMod.stdAddChar_apply,Circle.norm_coe,one_mul] using h
end
end LatticeLimit
