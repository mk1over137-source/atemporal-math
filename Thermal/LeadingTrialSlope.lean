/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMoving
public import Thermal.LeadingPositive

@[expose] public section

/-!
# A regular multiplier for the difference of exponentials
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {g : ℝ}

private theorem gamma_continuous_arg {f : ℝ → ℝ} (h : ContinuousAt f g) (hp : 0 < f g) :
    ContinuousAt (fun u => Gamma (f u)) g :=
  (hasDerivAt_Gamma_of_pos hp).continuousAt.comp h

/-- Continuity below the transition. -/
theorem cap_coefficient_continuous (hn : 2 ≤ n) (hg : 0 ≤ g) (hg' : g < 1 / 2) :
    ContinuousAt (fun u => missing n u + extra n u) g := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 1 := by linarith only [hn']
  have hm' : 0 ≤ (n : ℝ) - 1 - 1 := by linarith only [hn']
  have h : 0 < cos (π * g) := by
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith [pi_pos]) (mul_nonneg pi_pos.le hg)
    · linarith only [mul_lt_mul_of_pos_left hg' pi_pos]
  unfold missing extra
  dsimp only
  apply ContinuousAt.add
  · apply ContinuousAt.mul
    · exact (ContinuousAt.rpow continuousAt_const (by fun_prop)
        (Or.inl hm.ne')).div_const _
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (gamma_continuous_arg (by fun_prop) (by positivity)).mul
        (gamma_continuous_arg (by fun_prop) (by linarith only [hg']))
    · exact ((gamma_continuous_arg (by fun_prop) (by positivity)).mul
        (gamma_continuous_arg (by fun_prop) (by linarith only [hg']))).mul
        (gamma_continuous_arg (by fun_prop) (by positivity))
    exact (mul_pos (mul_pos (Gamma_pos_of_pos (by positivity))
      (Gamma_pos_of_pos (by linarith only [hg']))) (Gamma_pos_of_pos (by positivity))).ne'
  have hh : ContinuousAt (fun u : ℝ => 2 * cos (π * u)) g := by fun_prop
  exact (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hm.ne')).div
    hh (mul_pos two_pos h).ne'

/-- Continuity above the transition, independent of the count. -/
theorem belt_continuous (n : ℕ) (hg : 1 / 2 < g) : ContinuousAt (belt n) g := by
  have h : 0 < 2 * g := by linarith only [hg]
  have hz : 0 < 1 - 1 / (2 * g) := by
    rw [sub_pos, div_lt_iff₀ h]
    linarith only [hg]
  have hc : ContinuousAt (fun u : ℝ => 1 - 1 / (2 * u)) g :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h.ne')
  have hd := mul_pos two_pos hz
  unfold belt
  have ha : ContinuousAt (fun u : ℝ => 2 * (1 - u) * √((n : ℝ) - 1) / π) g := by fun_prop
  exact ha.mul (((gamma_continuous_arg hc hz).pow 2).div
    (gamma_continuous_arg (continuousAt_const.mul hc) hd) (Gamma_pos_of_pos hd).ne')

/-- Coefficient with the first power of the temperature displacement cancelled,
on the log-width scale rather than the half-width scale. -/
def matchedSlope (n : ℕ) (g : ℝ) : ℝ :=
  if g < 1 / 2 then (1 / 2 - g) * (missing n g + extra n g)
  else if g = 1 / 2 then √((n : ℝ) - 1) / π
  else (g - 1 / 2) * belt n g

theorem matchedSlope_pos (hn : 2 ≤ n) (hg : 0 ≤ g) (hg' : g < 1) :
    0 < matchedSlope n g := by
  unfold matchedSlope
  split_ifs with h he
  · exact mul_pos (sub_pos.mpr h) (add_pos (missing_pos hn hg h) (extra_pos hn hg h))
  · have ht : (1 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (sqrt_pos_of_pos (sub_pos.mpr ht)) pi_pos
  have ht := lt_of_le_of_ne (not_lt.mp h) (Ne.symm he)
  exact mul_pos (sub_pos.mpr ht) (belt_pos hn ht hg')

/-- The two one-sided residues agree at the transition, including sequences
that repeatedly attain the critical temperature. -/
theorem matchedSlope_continuous (hn : 2 ≤ n) (hg : 0 ≤ g) :
    ContinuousAt (matchedSlope n) g := by
  rcases lt_trichotomy g (1 / 2) with hl | rfl | hr
  · have h : ContinuousAt (fun u => (1 / 2 - u) * (missing n u + extra n u)) g :=
      (continuousAt_const.sub continuousAt_id).mul (cap_coefficient_continuous hn hg hl)
    refine h.congr ?_
    filter_upwards [gt_mem_nhds hl] with u hu
    exact (ite_eq_left hu).symm
  · rw [continuousAt_iff_punctured_nhds]
    have h := ((missing_add_extra_residue n).if' (p := fun u => u < 1 / 2)
      (belt_residue n)).div_const 2
    rw [show 2 * √((n : ℝ) - 1) / π / 2 = matchedSlope n (1 / 2) by
      simp only [matchedSlope, lt_self_iff_false, ite_true, ite_false]; ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    change u ≠ 1 / 2 at hu
    dsimp only [matchedSlope]
    rw [ite_eq_right hu]
    split <;> ring
  have h : ContinuousAt (fun u => (u - 1 / 2) * belt n u) g :=
    (continuousAt_id.sub continuousAt_const).mul (belt_continuous n hr)
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hr] with u hu
  simp only [matchedSlope, ite_eq_right hu.not_gt, ite_eq_right hu.ne']

end Thermal.Stability.Rate.Leading
