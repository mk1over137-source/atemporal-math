/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite atom bounds

The estimates belong to the earlier form of the finite proposition of the
manuscript, with the constants 1/16, 1032696/5 and 1/840. The later bounds with
β and 8899/n are not proved in Lean.

Compare successive success counts on an arbitrary finite uniform sample
space to the binomial distribution. Conditioning on the current number
of successes is enough. No independence of the success indicators is
required. The hidden-choice estimates below are applied separately at
each exposed outcome.
-/

open Finset ProbabilityTheory MeasureTheory

noncomputable section

namespace FiniteAtoms

variable {m : ℕ} {p : unitInterval}

/-- Probability of success guaranteed by the eight-vertex count. -/
def rate : unitInterval := ⟨10/63, by constructor <;> norm_num⟩

/-- A test function after one independent Bernoulli increment. -/
def step (p : unitInterval) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  p.val * f (k+1) + (1 - p.val) * f k

private lemma step_mono {f : ℕ → ℝ} (hf : Monotone f) : Monotone (step p f) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (hf (Nat.succ_le_succ h)) p.property.1)
    (mul_le_mul_of_nonneg_left (hf h) (sub_nonneg.mpr p.property.2))

private def weight (p : unitInterval) (m k : ℕ) : ℝ :=
  m.choose k * p.val ^ k * (1 - p.val) ^ (m-k)

private lemma next_weight (k : ℕ) (hk : k ≤ m) :
    weight p (m+1) (k+1) = weight p m k * p.val + weight p m (k+1) * (1-p.val) := by
  simp only [weight, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  rcases eq_or_lt_of_le hk with rfl | h
  · simp [pow_succ]
  · rw [show m-k = m-(k+1)+1 by omega, pow_succ, pow_succ]
    ring

private lemma bin_expansion (p : unitInterval) (m : ℕ) (f : ℕ → ℝ) :
    (∫ k, f k ∂binomial m p) = ∑ k ∈ range (m+1), weight p m k * f k := by
  have h : Iic m = range (m+1) := by ext; simp
  rw [integral_binomial, h]
  rfl

/-- Integrate the last Bernoulli increment first. -/
theorem bin_step (p : unitInterval) (m : ℕ) (f : ℕ → ℝ) :
    (∫ k, f k ∂binomial (m+1) p) = ∫ k, step p f k ∂binomial m p := by
  rw [bin_expansion, bin_expansion, sum_range_succ']
  let u (k : ℕ) := weight p m k * ((1-p.val) * f k)
  have hu : ∑ k ∈ range (m+1), u k =
      (∑ k ∈ range (m+1), u (k+1)) + u 0 := by
    rw [← sum_range_succ', sum_range_succ u (m+1)]
    simp [u,weight]
  simp only [step, mul_add, sum_add_distrib]
  change _ = _ + ∑ k ∈ range (m+1), u k
  rw [hu, ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [next_weight k (Nat.le_of_lt_succ (mem_range.mp hk))]
    unfold u
    ring
  · simp [weight, u, pow_succ]
    ring

variable {Ω : Type*} [Fintype Ω]

/-- Finite conditional success hypothesis. In each fibre of the current
count, at least a fraction p of the outcomes increase the count. -/
structure Trials (Z : ℕ → Ω → ℕ) (m : ℕ) (p : unitInterval) : Prop where
  initial : ∀ ω, Z 0 ω = 0
  increasing : ∀ t < m, ∀ ω, Z t ω ≤ Z (t+1) ω
  success : ∀ t < m, ∀ k : ℕ,
    let S := univ.filter fun ω => Z t ω = k
    p.val * #S ≤ (#{ω ∈ S | k < Z (t+1) ω} : ℝ)

omit [Fintype Ω] in
private lemma fibre_step {S : Finset Ω} {k : ℕ} {z : Ω → ℕ}
    (hn : ∀ ω ∈ S, k ≤ z ω) (hs : p.val * #S ≤ (#{ω ∈ S | k < z ω} : ℝ))
    {f : ℕ → ℝ} (hf : Monotone f) :
    #S * step p f k ≤ ∑ ω ∈ S, f (z ω) := by
  have he : (#{ω ∈ S | k < z ω} : ℝ) * (f (k+1) - f k) =
      ∑ ω ∈ S, if k < z ω then f (k+1) - f k else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ = #S * f k + p.val * #S * (f (k+1) - f k) := by unfold step; ring
    _ ≤ #S * f k + (#{ω ∈ S | k < z ω} : ℝ) * (f (k+1) - f k) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs
        (sub_nonneg.mpr (hf (Nat.le_succ _))))
    _ = ∑ ω ∈ S, (f k + if k < z ω then f (k+1) - f k else 0) := by
      rw [he, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun ω hω => ?_
      split
      next h => simpa using hf (Nat.succ_le_of_lt h)
      next => simpa using hf (hn ω hω)

private lemma sum_step {Z : ℕ → Ω → ℕ} (hZ : Trials Z m p) {t : ℕ} (ht : t < m)
    {f : ℕ → ℝ} (hf : Monotone f) :
    ∑ ω, step p f (Z t ω) ≤ ∑ ω, f (Z (t+1) ω) := by
  have hm : ∀ ω ∈ (univ : Finset Ω), Z t ω ∈ univ.image (Z t) :=
    fun _ hw => mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun ω => f (Z (t+1) ω))]
  apply sum_le_sum
  intro k _
  let S := univ.filter fun ω => Z t ω = k
  calc
    _ = ∑ _ω ∈ S, step p f k :=
      sum_congr rfl fun ω h => congrArg (step p f) (mem_filter.mp h).2
    _ = #S * step p f k := by simp
    _ ≤ _ := fibre_step (fun ω h => (mem_filter.mp h).2 ▸ hZ.increasing t ht ω)
      (hZ.success t ht k) hf

/-- Domination of a binomial variable for every increasing test function. -/
theorem domination {Z : ℕ → Ω → ℕ} (hZ : Trials Z m p)
    {f : ℕ → ℝ} (hf : Monotone f) :
    Fintype.card Ω * (∫ k, f k ∂binomial m p) ≤ ∑ ω, f (Z m ω) := by
  induction m generalizing f with
  | zero => simp [binomial_zero, hZ.initial]
  | succ m ih =>
    have h : Trials Z m p := ⟨hZ.initial, fun t ht => hZ.increasing t (by omega),
      fun t ht => hZ.success t (by omega)⟩
    rw [bin_step]
    exact (ih h (step_mono hf)).trans (sum_step hZ (Nat.lt_succ_self m) hf)

/-- The binomial probability of seeing at least two successes. -/
def tail (m : ℕ) : ℝ := (binomial m rate).real {k | 2 ≤ k}

private def geTwo (k : ℕ) : ℝ := if 2 ≤ k then 1 else 0

private lemma geTwo_mono : Monotone geTwo := by
  intro i j hij
  unfold geTwo
  split_ifs <;> norm_num
  omega

private lemma tail_eq (m : ℕ) : tail m = ∫ k, geTwo k ∂binomial m rate := by
  rw [tail, ← integral_indicator_one (s := {k : ℕ | 2 ≤ k}) (by measurability)]
  simp [Set.indicator, geTwo]

theorem tail_mono : Monotone tail := by
  apply monotone_nat_of_le_succ
  intro m
  rw [tail_eq, tail_eq, bin_step]
  apply integral_mono (integrable_binomial _) (integrable_binomial _)
  intro k
  have h := mul_nonneg rate.property.1 (sub_nonneg.mpr (geTwo_mono (Nat.le_succ k)))
  unfold step
  linarith

theorem tail_two : tail 2 / 16 = 25/15876 := by
  rw [tail_eq, bin_expansion]
  norm_num [sum_range_succ, weight, geTwo, rate, Nat.choose]

theorem success_tail {Z : ℕ → Ω → ℕ} (hZ : Trials Z m rate) :
    Fintype.card Ω * tail m ≤ (#{ω | 2 ≤ Z m ω} : ℝ) := by
  rw [tail_eq]
  convert domination hZ geTwo_mono using 1
  simp [geTwo]

/-- Reciprocal test function for the second atom estimate. -/
def recip (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma recip_shift (p : unitInterval) (m k : ℕ) :
    ((m : ℝ)+1) * p.val * (weight p m k * recip k) = weight p (m+1) (k+1) := by
  have hc : ((m : ℝ)+1) * m.choose k = (m+1).choose (k+1) * ((k : ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  simp only [weight, recip, Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination p.val ^ k * p.val * (1-p.val)^(m-k) * hc

theorem bin_recip (p : unitInterval) (m : ℕ) :
    ((m : ℝ)+1) * p.val * (∫ k, recip k ∂binomial m p) = 1 - (1-p.val)^(m+1) := by
  have h := bin_expansion p (m+1) (fun _ => 1)
  rw [sum_range_succ'] at h
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h
  rw [bin_expansion, mul_sum]
  simp_rw [recip_shift]
  have hw : weight p (m+1) 0 = (1-p.val)^(m+1) := by simp [weight]
  rw [hw] at h
  linarith

theorem success_recip {Z : ℕ → Ω → ℕ} (hZ : Trials Z m p) :
    ((m : ℝ)+1) * p.val * (∑ ω, recip (Z m ω)) ≤ Fintype.card Ω := by
  have hf : Monotone (fun k => -recip k) := by
    intro i j h
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) (1 : ℝ)))
  have h := domination hZ hf
  rw [integral_neg, mul_neg, sum_neg_distrib, neg_le_neg_iff] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) p.property.1)).trans ?_
  rw [mul_left_comm, bin_recip]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _
    (pow_nonneg (sub_nonneg.mpr p.property.2) _))

/-- The four hidden bits of an interlacing pair of good trials. -/
abbrev Cube := Bool × Bool × Bool × Bool

private def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The unnormalized mixed fourth difference. -/
def fourth (F : Cube → ℝ) : ℝ :=
  ∑ c, sign c.1 * sign c.2.1 * sign c.2.2.1 * sign c.2.2.2 * F c

private lemma fourth_const (u : ℝ) : fourth (fun _ => u) = 0 := by
  simp [fourth, Fintype.sum_prod_type, sign]

variable {Θ : Type*} [Fintype Θ] {r : ℕ}

/-- Number of occurrences of a specified real value. -/
def hits (F : Θ → ℝ) (u : ℝ) : ℝ := (#{θ | F θ = u} : ℝ)

/-- Point probability under the uniform distribution. -/
def mass (F : Θ → ℝ) (u : ℝ) : ℝ := hits F u / Fintype.card Θ

private lemma hits_nonneg (F : Θ → ℝ) (u : ℝ) : 0 ≤ hits F u := by
  unfold hits
  positivity

private lemma mass_le_one [Nonempty Θ] (F : Θ → ℝ) (u : ℝ) : mass F u ≤ 1 := by
  rw [mass, div_le_iff₀ (by positivity), one_mul, hits]
  exact_mod_cast card_le_univ _

/-- A nonzero mixed difference rules out one or more choices at every target. -/
theorem hits_fourth {F : Cube → ℝ} (hF : fourth F ≠ 0) (u : ℝ) : hits F u ≤ 15 := by
  have h : ({c | F c = u} : Finset Cube) ⊂ (univ : Finset Cube) := by
    refine ⟨subset_univ _, fun h => hF ?_⟩
    have e : F = fun _ => u := funext fun c => (mem_filter.mp (h (mem_univ c))).2
    rw [e, fourth_const]
  have hh := card_lt_card h
  rw [card_univ, show Fintype.card Cube = 16 by simp [Cube]] at hh
  unfold hits
  exact_mod_cast (show #{c | F c = u} ≤ 15 by omega)

/-- An explicit partition of the hidden choices into uniform 16-point fibres.
A separate partition is allowed for each pair of trials. -/
abbrev Chart (Θ : Type*) [Fintype Θ] := Θ ≃ Fin (Fintype.card Θ / 16) × Cube

/-- Hidden-variable restriction with all choices outside this block fixed. -/
def slice (F : Θ → ℝ) (e : Chart Θ) (b : Fin (Fintype.card Θ / 16)) (c : Cube) : ℝ :=
  F (e.symm (b,c))

/-- Nonvanishing is required at every fixing of the other hidden bits. -/
def Mixed (F : Θ → ℝ) (e : Fin r → Chart Θ) : Prop :=
  ∀ i b, fourth (slice F (e i) b) ≠ 0

private lemma hits_slice (F : Θ → ℝ) (e : Chart Θ) (u : ℝ) :
    (∑ b, hits (slice F e b) u) = hits F u := by
  have h := e.symm.sum_comp (fun θ => if F θ = u then (1 : ℝ) else 0)
  rw [Fintype.sum_prod_type] at h
  simpa! [hits, slice] using h

theorem mass_mixed [Nonempty Θ] {F : Θ → ℝ} {e : Fin r → Chart Θ} (hf : Mixed F e)
    (hr : 0 < r) (u : ℝ) : 16 * mass F u ≤ 15 := by
  let i : Fin r := ⟨0,hr⟩
  have h := sum_le_sum (s := univ) (fun b _ => hits_fourth (hf i b) u)
  rw [hits_slice, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hc : 16 * ((Fintype.card Θ / 16 : ℕ) : ℝ) ≤ Fintype.card Θ := by
    exact_mod_cast Nat.mul_div_le (Fintype.card Θ) 16
  rw [mass, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Unnormalized conditional variance of the two-valued phase.
On a fibre with k hits the variance is k(16-k)/64. -/
def variation (F : Θ → ℝ) (e : Chart Θ) (u : ℝ) : ℝ :=
  ∑ b, hits (slice F e b) u * (16 - hits (slice F e b) u)

/-- The upper estimate on the sum of block variances needed from the projection argument
in the appendix. This is a hypothesis, stated without any point-probability conclusion. -/
def Projection (F : Θ → ℝ) (e : Fin r → Chart Θ) : Prop :=
  ∀ u : ℝ, (∑ i, variation F (e i) u)^2 ≤ 2048 * r * (Fintype.card Θ : ℝ)^2

private lemma total_variation_lower {F : Θ → ℝ} {e : Fin r → Chart Θ}
    (hf : Mixed F e) (u : ℝ) : r * hits F u ≤ ∑ i, variation F (e i) u := by
  have h (i : Fin r) : hits F u ≤ variation F (e i) u := by
    rw [← hits_slice F (e i) u, variation]
    apply sum_le_sum
    intro b _
    exact le_mul_of_one_le_right (hits_nonneg _ _) (by linarith [hits_fourth (hf i b) u])
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem mass_projection [Nonempty Θ] {F : Θ → ℝ} {e : Fin r → Chart Θ}
    (hf : Mixed F e) (hp : Projection F e) (u : ℝ) : r * (mass F u)^2 ≤ 2048 := by
  rcases r.eq_zero_or_pos with h|h
  · simp [h]
  have hh := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg r) (hits_nonneg F u))
    ((mul_nonneg (Nat.cast_nonneg r) (hits_nonneg F u)).trans
      (total_variation_lower hf u))).mpr (total_variation_lower hf u)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r by positivity)
  rw [mass, div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [hh.trans (hp u)]

theorem mass_sq [Nonempty Θ] {F : Θ → ℝ} {L : ℕ} {e : Fin (L/2) → Chart Θ}
    (hf : Mixed F e) (hp : Projection F e) (u : ℝ) : (mass F u)^2 ≤ 4098 * recip L := by
  have h1 : (mass F u)^2 ≤ 1 := by
    have h0 : 0 ≤ mass F u := div_nonneg (hits_nonneg F u) (by positivity)
    simpa using (sq_le_sq₀ h0 zero_le_one).mpr (mass_le_one F u)
  have hL : (L : ℝ) + 1 ≤ 2 * (((L/2 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show L + 1 ≤ 2*(L/2+1) by omega)
  rw [recip, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hL (sq_nonneg (mass F u))).trans
  linarith [mass_projection hf hp u]

/-- Iterate a finite uniform experiment by first exposing the Ω-coordinate. -/
theorem mass_pair (A : Ω → Θ → ℝ) (u : ℝ) :
    mass (Function.uncurry A) u = (∑ ω, mass (A ω) u) / Fintype.card Ω := by
  have hh : hits (Function.uncurry A) u = ∑ ω, hits (A ω) u := by
    unfold hits
    rw [← sum_boole, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro ω _
    exact sum_boole (fun θ => A ω θ = u) univ
  simp only [mass, hh, ← sum_div, Fintype.card_prod, Nat.cast_mul]
  ring

variable [Nonempty Ω] [Nonempty Θ]

private lemma single_loss {L : ℕ} {F : Θ → ℝ} {e : Fin (L/2) → Chart Θ}
    (hf : Mixed F e) (u : ℝ) : (if 2 ≤ L then 1 else 0) ≤ 16 * (1 - mass F u) := by
  split
  next => linarith [mass_mixed hf (by omega) u]
  next => linarith [mass_le_one F u]

/-- First estimate of the earlier finite proposition. Only the fourth differences and history
hypotheses are needed here, independently of the appendix's variance estimate. -/
theorem atom_tail {Z : ℕ → Ω → ℕ} (hZ : Trials Z m rate) {A : Ω → Θ → ℝ}
    {e : ∀ ω, Fin (Z m ω/2) → Chart Θ} (hf : ∀ ω, Mixed (A ω) (e ω)) (u : ℝ) :
    tail m / 16 ≤ 1 - mass (Function.uncurry A) u := by
  have h := sum_le_sum (s := univ) (fun ω _ => single_loss (hf ω) u)
  rw [sum_boole, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [mass_pair, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [success_tail hZ]

/-- In particular a finite atom occupies a fraction strictly below 1 - 1/840. -/
theorem atom_sixteen {n : ℕ} (hn : 16 ≤ n) {Z : ℕ → Ω → ℕ}
    (hZ : Trials Z (n/8) rate) {A : Ω → Θ → ℝ}
    {e : ∀ ω, Fin (Z (n/8) ω/2) → Chart Θ} (hf : ∀ ω, Mixed (A ω) (e ω)) (u : ℝ) :
    1/840 < 1 - mass (Function.uncurry A) u := by
  apply lt_of_lt_of_le _ (atom_tail hZ hf u)
  linarith [tail_two, tail_mono (show 2 ≤ n/8 by omega)]

/-- Jensen's inequality for the exposed outcomes and the reciprocal moment bound. -/
theorem atom_recip {Z : ℕ → Ω → ℕ} (hZ : Trials Z m p) {A : Ω → Θ → ℝ}
    {e : ∀ ω, Fin (Z m ω/2) → Chart Θ} (hf : ∀ ω, Mixed (A ω) (e ω))
    (hp : ∀ ω, Projection (A ω) (e ω)) (u : ℝ) :
    ((m : ℝ)+1) * p.val * mass (Function.uncurry A) u ^2 ≤ 4098 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun ω => mass (A ω) u)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have h' := sum_le_sum (s := univ) fun ω _ => mass_sq (hf ω) (hp ω) u
  rw [← mul_sum] at h'
  rw [mass_pair, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h' (by positivity)))
    (mul_nonneg (by positivity) p.property.1)).trans ?_
  have he := mul_le_mul_of_nonneg_left (success_recip hZ)
    (show (0 : ℝ) ≤ 4098 * Fintype.card Ω by positivity)
  linarith only [he]

/-- Second estimate of the earlier finite proposition, conditional on the block
variance estimate from the sign-polynomial argument. -/
theorem atom_sq {n : ℕ} (hn : 0 < n) {Z : ℕ → Ω → ℕ}
    (hZ : Trials Z (n/8) rate) {A : Ω → Θ → ℝ}
    {e : ∀ ω, Fin (Z (n/8) ω/2) → Chart Θ} (hf : ∀ ω, Mixed (A ω) (e ω))
    (hp : ∀ ω, Projection (A ω) (e ω)) (u : ℝ) :
    mass (Function.uncurry A) u ^2 < 1032696 / (5 * n) := by
  have hh := atom_recip hZ hf hp u
  have hm : (n : ℝ) < 8 * (((n/8 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show n < 8*(n/8+1) by omega)
  rw [lt_div_iff₀ (by positivity)]
  by_cases h : mass (Function.uncurry A) u = 0
  · rw [h]
    norm_num
  rw [show rate.val = 10/63 from rfl] at hh
  linarith [mul_lt_mul_of_pos_right hm (sq_pos_of_ne_zero h)]

end FiniteAtoms
