/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyPrice

@[expose] public section

/-!
# Polynomial moments of the mass and entropy errors
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m n : ℕ} {g c L C : ℝ} {γ x p : ℕ → ℝ}
  {w : ℕ → Window m}

/-- Every fixed power of logarithmic width can be absorbed, including at
the critical temperature. -/
theorem profile_poly_decay (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) (s : ℕ) :
    Tendsto (fun j => profile n (γ j) (x j) * x j ^ s) atTop (𝓝 0) := by
  obtain ⟨a, ha, hu⟩ := exists_between (lt_min hg one_half_pos)
  have hc := (matchedSlope_continuous hn hg.le).tendsto.comp hγ
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s + 1 : ℕ) : ℝ) a ha).comp hx
  have h := hc.mul hl
  rw [mul_zero] at h
  have he := hγ.eventually_const_lt (hu.trans_le (min_le_left _ _))
  have hh := hγ.eventually_lt_const hg'
  have ht := hx.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [he, hh, ht] with j hj hk hm
    exact mul_nonneg (profile_pos hn (ha.trans hj).le hk hm).le (pow_nonneg hm.le s)
  filter_upwards [he, hh, ht] with j hj hk hm
  have hl' := le_min hj.le (hu.le.trans (min_le_right _ _))
  have h₁ := matchedSlope_pos hn (ha.trans hj).le hk
  have h₂ := (profile_exponential_bounds hn (ha.trans hj).le hk (x j)).2
  refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hm.le s)).trans ?_
  dsimp only [Function.comp_apply]
  rw [rpow_natCast, pow_succ]
  have hx' := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hl') hm.le)
  have ho := mul_le_mul_of_nonneg_left hx'
    (mul_nonneg h₁.le (mul_nonneg (pow_nonneg hm.le s) hm.le))
  linarith only [ho]

private theorem binary_cost {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    binEntropy p ≤ 2 * √p := by
  have h := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (sqrt_nonneg p)) (sqrt_nonneg p)
  rw [mul_sub, mul_self_sqrt hp, ← mul_assoc, mul_self_sqrt hp, log_sqrt hp] at h
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  linarith only [h, self_sub_one_le_mul_log (sub_nonneg.mpr hq), hp]

theorem binary_cost_decay (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, p j ≤ 1)
    (h : Tendsto (fun j => p j * x j ^ 4) atTop (𝓝 0)) :
    Tendsto (fun j => binEntropy (p j) * x j ^ 2) atTop (𝓝 0) := by
  have hs := h.sqrt.const_mul 2
  rw [sqrt_zero, mul_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg
    (binEntropy_nonneg (hp j) (hq j)) (sq_nonneg _)) ?_ hs
  refine Eventually.of_forall fun j => ?_
  rw [sqrt_mul (hp j), show x j ^ 4 = (x j ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (binary_cost (hp j) (hq j)) (sq_nonneg _)

theorem selected_error_decay (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x)
    (k : ℕ) :
    Tendsto (fun j => (w j).p * (w j).x ^ k) atTop (𝓝 0) ∧
      Tendsto (fun j => (w j).H * (w j).x ^ k) atTop (𝓝 0) := by
  have h := (profile_poly_decay (show 2 ≤ m + 1 by omega) hg hg' hγ hx k).const_mul C
  rw [mul_zero] at h
  have he (j) := pow_nonneg (s j).hx k
  have hz (j) := mul_nonneg (s j).hp (he j)
  have hv (j) := mul_nonneg (s j).hh (he j)
  constructor
  · refine squeeze_zero' (Eventually.of_forall hz) ?_ h
    filter_upwards [small] with j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (s j).hh).trans hj) (he j)
  refine squeeze_zero' (Eventually.of_forall hv) ?_ h
  filter_upwards [small] with j hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (s j).hp).trans hj) (he j)

private theorem width_square_decay :
    Tendsto (fun x => width x * x ^ 2) atTop (𝓝 0) := by
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ one_half_pos).congr
  intro x
  rw [rpow_two, mul_comm, width, show -(1 / 2 : ℝ) * x = -x / 2 by ring]

private theorem keptCost_decay (ν : Measure Circle) (m : ℕ)
    (hp : Tendsto (fun j => p j * x j ^ 2) atTop (𝓝 0))
    (hq : Tendsto (fun j => p j * x j ^ 3) atTop (𝓝 0)) :
    Tendsto (fun j => p j * x j ^ 2 * keptPotentialCost ν m (x j)) atTop (𝓝 0) := by
  have hl := ((hq.add (hp.mul_const (log 32768))).const_mul (m + 1 : ℝ)).add
    (hp.mul_const (fitCost ν m))
  simp only [zero_mul, add_zero, mul_zero] at hl
  refine hl.congr fun j => ?_
  rw [keptPotentialCost]
  ring

private theorem exceptionPrice_decay (m : ℕ) (L : ℝ) (hg : 0 < g)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hp : Tendsto (fun j => p j * x j ^ 2) atTop (𝓝 0))
    (hb : Tendsto (fun j => binEntropy (p j) * x j ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => exceptionPrice m (γ j) L (x j) (p j) * x j ^ 2) atTop (𝓝 0) := by
  have ht := (threshold_continuousAt (m + 1) hg.le).tendsto.comp hγ
  have hu := ((hp.mul ht).add (((width_square_decay.comp hx).add hp).const_mul L)).add hb
  simp only [zero_mul, add_zero, mul_zero] at hu
  refine hu.congr fun j => ?_
  dsimp only [Function.comp_apply]
  rw [exceptionPrice]
  ring

theorem fullPrice_decay (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x)
    (B : ℝ) :
    Tendsto (fun j => fullPrice ν m (γ j) B L (w j).x (w j).p (w j).H * (w j).x ^ 2)
      atTop (𝓝 0) := by
  have hd := selected_error_decay hm hg hg' hγ hx s small
  obtain ⟨hp, hh⟩ := hd 2
  have hq := (hd 3).1
  have hb := binary_cost_decay (fun j => (s j).hp)
    (fun j => (s j).hq.trans (by norm_num)) (hd 4).1
  have h₁ := (exceptionPrice_decay m L hg hγ hx hp hb).const_mul 2
  have h₂ := (hγ.mul (keptCost_decay ν m hp hq)).const_mul (3 * ((m + 1 : ℕ) : ℝ))
  have h₃ := (hq.add (hp.mul_const (log 16384 + 2 * log 2))).const_mul ((m + 1 : ℕ) : ℝ)
  have ht := (hh.add ((h₁.add ((hp.mul_const B).add h₂)).div hγ hg.ne')).add h₃
  simp only [mul_zero, add_zero, zero_mul, zero_div] at ht
  refine ht.congr fun j => ?_
  rw [fullPrice, Pi.div_apply]
  ring

end Thermal.Stability.Rate.Leading
