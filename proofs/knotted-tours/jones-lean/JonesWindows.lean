/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this formalization for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure probability for successive window selections

Each stage has a sequence of sets of outcomes still seeking a successful pair.
Only the cardinality loss at each trial and coverage of the failure event are
assumed. The scalar estimates include the two floors in the trial count.
-/

open Finset Real

namespace JonesBounds

/-- A finite formulation of the trial hypothesis of the window lemma.
The stage sets may overlap. Outcomes never reaching a stage can be omitted. -/
def WindowHistory {Ω : Type*} (n m R : ℕ) (bad : Ω → Prop) : Prop :=
  ∃ H : Fin (m * R) → ℕ → Finset Ω,
    (∀ i t, t < n / (8 * m * R) / 2 →
      (#(H i (t + 1)) : ℝ) ≤
        (1 - 1 / (12 * (2 * (m : ℝ) + R) + 24) ^ 8) * #(H i t)) ∧
    ∀ ω, bad ω → ∃ i, ω ∈ H i (n / (8 * m * R) / 2)

/-- Sum the stagewise geometric bounds, with no independence hypothesis. -/
theorem window_probability {Ω : Type*} [Fintype Ω] {n m R : ℕ} {bad : Ω → Prop}
    [DecidablePred bad] (hist : WindowHistory n m R bad) :
    (#{ω | bad ω} : ℝ) / Fintype.card Ω ≤ (m : ℝ) * R *
      exp (-((n / (8 * m * R) / 2 : ℕ) : ℝ) / (12 * (2 * (m : ℝ) + R) + 24) ^ 8) := by
  classical
  obtain ⟨H, hs, hc⟩ := hist
  let T := n / (8 * m * R) / 2
  let D := (12 * (2 * (m : ℝ) + R) + 24) ^ 8
  have hstage (i : Fin (m * R)) :
      (#(H i T) : ℝ) ≤ exp (-(T : ℝ) / D) * Fintype.card Ω := by
    have h : (#(H i T) : ℝ) ≤ exp (-(1 / D)) ^ T * #(H i 0) := by
      apply le_geom (u := fun t => (#(H i t) : ℝ)) (exp_pos _).le
      intro t ht
      apply (hs i t ht).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [sub_eq_neg_add]
      exact add_one_le_exp _
    rw [← exp_natCast_mul, show (T : ℝ) * -(1 / D) = -(T : ℝ) / D by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_univ (H i 0)) (exp_pos _).le)
  have hsub : ({ω | bad ω} : Finset Ω) ⊆ univ.biUnion (fun i => H i T) := by
    intro ω hω
    obtain ⟨i, hi⟩ := hc ω (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  by_cases hΩ : Fintype.card Ω = 0
  · rw [hΩ, Nat.cast_zero, div_zero]
    positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card Ω)]
  have hu : (#{ω | bad ω} : ℝ) ≤ ∑ i, (#(H i T) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hu.trans ((sum_le_sum (fun i _ => hstage i)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc]

/-- A lower bound on the number of trials using the fortieth root `x` of `n`. -/
theorem window_trials {n m R : ℕ} {x : ℝ} (hx : 2000 ≤ x) (hn : (n : ℝ) = x ^ 40)
    (hmR : 0 < m * R) (hk : (m : ℝ) * R ≤ x ^ 3) :
    2 * x ^ 35 ≤ ((n / (8 * m * R) / 2 : ℕ) : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hpow : 16 * x ^ 3 * (2 * x ^ 35 + 1) ≤ x ^ 40 := by
    calc
      _ ≤ 16 * x ^ 3 * (3 * x ^ 35) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [one_le_pow₀ hx1 (n := 35)]
      _ = x ^ 38 * 48 := by ring
      _ ≤ x ^ 38 * x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (show (48 : ℝ) ≤ x by linarith).trans (le_self_pow₀ hx1 (by decide))
      _ = x ^ 40 := by ring
  rw [Nat.div_div_eq_div_mul]
  let T := n / (8 * m * R * 2)
  have hcount : (n : ℝ) < (8 * m * R * 2 : ℝ) * (T + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n (show 0 < 8 * m * R * 2 by
      rw [mul_assoc 8]; positivity)
  have hden : (8 * m * R * 2 : ℝ) ≤ 16 * x ^ 3 := by
    rw [show (8 * m * R * 2 : ℝ) = 16 * (m * R : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  rw [hn] at hcount
  have h := hpow.trans (hcount.le.trans
    (mul_le_mul_of_nonneg_right hden (by positivity)))
  exact le_of_add_le_add_right (le_of_mul_le_mul_left h (by positivity))

/-- The eighth power in the one-trial bound costs at most `x^21`. -/
theorem window_cost {m R : ℕ} {x : ℝ} (hx : 2000 ≤ x)
    (hm : (m : ℝ) ≤ x) (hR : (R : ℝ) ≤ x ^ 2) :
    (12 * (2 * (m : ℝ) + R) + 24) ^ 8 ≤ x ^ 21 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h : x ≤ x ^ 2 := le_self_pow₀ hx1 (by decide)
  calc
    _ ≤ (60 * x ^ 2) ^ 8 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = 60 ^ 8 * (x ^ 2) ^ 8 := mul_pow _ _ _
    _ ≤ x ^ 5 * (x ^ 2) ^ 8 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (60 : ℝ) ^ 8 ≤ 2000 ^ 5 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hx _)
    _ = x ^ 21 := by ring

/-- The exponential trial bound absorbs the full number of stages. -/
theorem window_decay {n m R : ℕ} {x : ℝ} (hx : 2000 ≤ x) (hn : (n : ℝ) = x ^ 40)
    (hm : (m : ℝ) ≤ x) (hR : (R : ℝ) ≤ x ^ 2) :
    (m : ℝ) * R *
      exp (-((n / (8 * m * R) / 2 : ℕ) : ℝ) / (12 * (2 * (m : ℝ) + R) + 24) ^ 8) ≤
        exp (-(x ^ 14)) / 2 := by
  by_cases hzero : m * R = 0
  · rw [← Nat.cast_mul, hzero, Nat.cast_zero, zero_mul]
    positivity
  let D := (12 * (2 * (m : ℝ) + R) + 24) ^ 8
  let T := n / (8 * m * R) / 2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hk : (m : ℝ) * R ≤ x ^ 3 := by rw [show x ^ 3 = x * x ^ 2 by ring]; gcongr
  have htrial : 2 * x ^ 14 ≤ (T : ℝ) / D := by
    rw [le_div_iff₀ (show 0 < D by unfold D; positivity)]
    refine (mul_le_mul_of_nonneg_left (window_cost hx hm hR) (by positivity)).trans ?_
    rw [show 2 * x ^ 14 * x ^ 21 = 2 * x ^ 35 by ring]
    exact window_trials hx hn (Nat.pos_of_ne_zero hzero) hk
  have hcount : 2 * ((m : ℝ) * R) ≤ exp (x ^ 14) := by
    calc
      _ ≤ x * x ^ 3 := mul_le_mul (by linarith) hk (by positivity) hx0.le
      _ = x ^ 4 := by ring
      _ ≤ x ^ 14 := pow_le_pow_right₀ hx1 (by decide)
      _ ≤ _ := by linarith [add_one_le_exp (x ^ 14)]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hcount (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, neg_div]
  change x ^ 14 + -((T : ℝ) / D) ≤ _
  linarith

/-- The probability of aborting a window selection, under the finite history
hypothesis. The trial estimate holds up to exponent `14 / 40`, which covers
the exponent `1 / 3` in the manuscript. -/
theorem window_estimate {Ω : Type*} [Fintype Ω] {n m R : ℕ} {bad : Ω → Prop}
    [DecidablePred bad] (hist : WindowHistory n m R bad) (hn : 80000 ≤ log n)
    (hm' : (m : ℝ) ≤ log n / 20000) (hR : R = ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    {a : ℝ} (ha : a ≤ 14 / 40) :
    (#{ω | bad ω} : ℝ) / Fintype.card Ω ≤ exp (-((n : ℝ) ^ a)) / 2 := by
  have hn0 : n ≠ 0 := by intro h; rw [h, Nat.cast_zero, log_zero] at hn; norm_num at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  let x := (n : ℝ) ^ (1 / 40 : ℝ)
  have hxlog : log n * (1 / 40) + 1 ≤ x := by
    unfold x
    rw [rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
    exact add_one_le_exp _
  have hx : 2000 ≤ x := by linarith
  have h40 : (n : ℝ) = x ^ 40 := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have h2 : (n : ℝ) ^ (1 / 20 : ℝ) = x ^ 2 := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hr : (R : ℝ) ≤ x ^ 2 := by rw [hR, h2]; exact Nat.floor_le (sq_nonneg _)
  refine (window_probability hist).trans
    ((window_decay hx h40 (by linarith) hr).trans ?_)
  have he : (n : ℝ) ^ a ≤ x ^ 14 := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    exact rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg he)) (by norm_num)

/-- The selection error budget used by the order-`m` Fourier estimate. -/
theorem window_bound {Ω : Type*} [Fintype Ω] {n m R : ℕ} {bad : Ω → Prop}
    [DecidablePred bad] (hist : WindowHistory n m R bad) (hn : 80000 ≤ log n)
    (hm' : (m : ℝ) ≤ log n / 20000) (hR : R = ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊) :
    (#{ω | bad ω} : ℝ) / Fintype.card Ω ≤ exp (-((n : ℝ) ^ (1 / 40 : ℝ))) / 2 :=
  window_estimate hist hn hm' hR (by norm_num)
end JonesBounds
