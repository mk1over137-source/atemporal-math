/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From short frequency control to a bound on a joint residue

We expand the squared modulus of a rectangular sum of characters. The diagonal
costs the reciprocal of the number of frequencies. Every other difference lies
in the specified short range. This is the product Fejér argument in Section 15.
-/

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace JonesFejer

/-- The character with integer frequency vector `a` on the data vector `x`. -/
def phase {D : ℕ} (q : ℕ) (a x : Fin D → ℤ) : ℂ :=
  Complex.exp (↑((2 * π / (q : ℝ)) * ↑(∑ i, a i * x i)) * Complex.I)

/-- Changing the reference vector only rotates a character. -/
theorem phase_sub_right {D : ℕ} (q : ℕ) (a x b : Fin D → ℤ) :
    phase q a (x - b) = phase q a x * conj (phase q a b) := by
  simp only [phase, Pi.sub_apply, mul_sub, sum_sub_distrib, Int.cast_sub, Complex.ofReal_sub,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  ring

/-- A product in the square of a character sum has the difference frequency. -/
theorem phase_sub_left {D : ℕ} (q : ℕ) (a b x : Fin D → ℤ) :
    phase q (a - b) x = phase q a x * conj (phase q b x) := by
  simp only [phase, Pi.sub_apply, sub_mul, sum_sub_distrib, Int.cast_sub, mul_sub,
    Complex.ofReal_sub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  ring

/-- On the target congruence event every character in the shifted sum equals one. -/
theorem phase_congr_one {D q : ℕ} (a x b : Fin D → ℤ)
    (h : ∀ i, x i ≡ b i [ZMOD (q : ℤ)]) :
    phase q a (x - b) = 1 := by
  by_cases hq : q = 0
  · simp [phase, hq]
  have hd : (q : ℤ) ∣ ∑ i, a i * (x - b) i := by
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h i).symm) _
  obtain ⟨m, hm⟩ := hd
  unfold phase
  rw [hm, ← Complex.exp_int_mul_two_pi_mul_I m]
  congr 1
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp

/-- Write the energy of the sum in terms of correlations between its columns. -/
theorem energy_eq {Ω U : Type*} [Fintype Ω] [Fintype U] (z : Ω → U → ℂ) :
    ∑ ω, ‖∑ i, z ω i‖ ^ 2 =
      ∑ i, ∑ j, (∑ ω, z ω i * conj (z ω j)).re := by
  have hr (ω : Ω) : ‖∑ i, z ω i‖ ^ 2 = ((∑ i, z ω i) * conj (∑ j, z ω j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp only [hr, map_sum, sum_mul]
  simp only [mul_sum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- The diagonal uses the column norm bound and all remaining pairs use the bias bound. -/
theorem energy_le {Ω U : Type*} [Fintype Ω] [Fintype U] (z : Ω → U → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiag : ∀ ω i, ‖z ω i‖ ≤ 1)
    (hoff : ∀ i j, i ≠ j → ‖∑ ω, z ω i * conj (z ω j)‖ ≤ Fintype.card Ω * ε) :
    ∑ ω, ‖∑ i, z ω i‖ ^ 2 ≤
      Fintype.card U * ((Fintype.card Ω : ℝ) + Fintype.card U * (Fintype.card Ω * ε)) := by
  classical
  have hp (i j : U) : (∑ ω, z ω i * conj (z ω j)).re ≤
      (if j = i then (Fintype.card Ω : ℝ) else 0) + Fintype.card Ω * ε := by
    refine (Complex.re_le_norm _).trans ?_
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      have hb (ω : Ω) : ‖z ω i * conj (z ω i)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        simpa using mul_le_mul (hdiag ω i) (hdiag ω i) (norm_nonneg _) zero_le_one
      simpa using sum_le_sum (s := univ) fun ω _ => hb ω
    · simpa [Ne.symm hij] using hoff i j hij
  rw [energy_eq]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j).trans ?_
  simp [sum_add_distrib, mul_add]

/-- Frequencies agreeing on a target event bound its probability via their pairwise bias. -/
theorem fejer_le {Ω U : Type*} [Fintype Ω] [Fintype U] [Nonempty U]
    (P : Ω → Prop) [DecidablePred P] (z : Ω → U → ℂ)
    (hp : ∀ ω, P ω → ∀ i, z ω i = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ ω i, ‖z ω i‖ ≤ 1)
    (hoff : ∀ i j, i ≠ j → ‖∑ ω, z ω i * conj (z ω j)‖ ≤ Fintype.card Ω * ε) :
    (#{ω | P ω} : ℝ) / Fintype.card Ω ≤ (Fintype.card U : ℝ)⁻¹ + ε := by
  rcases isEmpty_or_nonempty Ω with h | h
  · rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    positivity
  have hω : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hu : 0 < (Fintype.card U : ℝ) := by positivity
  have hlo : (#{ω | P ω} : ℝ) * (Fintype.card U : ℝ)^2 ≤ ∑ ω, ‖∑ i, z ω i‖ ^ 2 := by
    rw [← sum_boole, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    by_cases h : P ω
    · simp [h, hp ω h]
    · simp [h]
  have hbound := hlo.trans (energy_le z hε hdiag hoff)
  rw [div_le_iff₀ hω, ← mul_le_mul_iff_left₀ (pow_pos hu 2)]
  exact hbound.trans (le_of_eq (by field_simp))

/-- Short integer characters control the simultaneous congruence event.
This corresponds to the first inequality in the joint Jones bound in Section 15. -/
theorem joint_le {Ω : Type*} [Fintype Ω] {D H : ℕ}
    (X : Ω → Fin D → ℤ) (q : ℕ) (hH : 0 < H) (b : Fin D → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbias : ∀ a : Fin D → ℤ, a ≠ 0 → (∀ i, |a i| < (H : ℤ)) →
      ‖∑ ω, phase q a (X ω)‖ ≤ Fintype.card Ω * ε) :
    (#{ω | ∀ i, X ω i ≡ b i [ZMOD (q : ℤ)]} : ℝ) / Fintype.card Ω ≤
      ((H : ℝ) ^ D)⁻¹ + ε := by
  let : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  let A := fun (u : Fin D → Fin H) (i : Fin D) => ((u i).val : ℤ)
  let z := fun ω u => phase q (A u) (X ω - b)
  have hc : (Fintype.card (Fin D → Fin H) : ℝ) = (H : ℝ) ^ D := by
    simp
  rw [← hc]
  refine fejer_le _ z (fun ω h u => phase_congr_one _ _ _ h) hε ?_ ?_
  · intro ω u
    exact (Complex.norm_exp_ofReal_mul_I _).le
  intro u v huv
  have hne : A u - A v ≠ 0 := by
    intro h
    apply huv
    funext i
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp h) i)
  have hlt (i : Fin D) : |(A u - A v) i| < (H : ℤ) := by
    simp only [A, Pi.sub_apply, abs_lt]
    omega
  simp only [z, ← phase_sub_left]
  simp only [phase_sub_right, ← sum_mul, norm_mul, Complex.norm_conj]
  rw [show ‖phase q (A u - A v) b‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  exact hbias _ hne hlt

/-- A numerical version of the final logarithmic estimate. The separate bounds on
dimension, width and Fourier error must already hold at this value of `n`. -/
theorem log_sq_rate {n : ℝ} {D H : ℕ} {ε : ℝ} (hn : 0 < n)
    (hlog : 5000 ≤ Real.log n) (hD : Real.log n / 40000 ≤ (D : ℝ))
    (hH : n ^ (1 / 250 : ℝ) ≤ (H : ℝ)) (hε : ε ≤ Real.exp (-(n ^ (1 / 40 : ℝ)))) :
    ((H : ℝ) ^ D)⁻¹ + ε ≤ Real.exp (-(Real.log n ^ 2 / 20000000)) := by
  have hHpos := (Real.rpow_pos_of_pos hn (1 / 250 : ℝ)).trans_le hH
  have hlogH := Real.log_le_log (Real.rpow_pos_of_pos hn (1 / 250 : ℝ)) hH
  rw [Real.log_rpow hn] at hlogH
  let t := Real.log n ^ 2 / 20000000
  have ht : 1 ≤ t := by
    dsimp [t]
    nlinarith [sq_nonneg (Real.log n - 5000)]
  have hrec : ((H : ℝ) ^ D)⁻¹ ≤ Real.exp (-(t + t)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_inv, Real.log_pow]
    have hmul := mul_le_mul hD hlogH (by linarith) (by positivity)
    dsimp [t]
    linarith
  have herr : ε ≤ Real.exp (-(t + t)) := by
    refine hε.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [Real.rpow_def_of_pos hn, show Real.log n * (1 / 40 : ℝ) =
      Real.log n / 80 + Real.log n / 80 by ring, Real.exp_add]
    have h := Real.add_one_le_exp (Real.log n / 80)
    have hh : Real.log n / 80 ≤ Real.exp (Real.log n / 80) := by linarith
    have hs := mul_le_mul hh hh (by linarith) (Real.exp_pos _).le
    dsimp [t]
    nlinarith [sq_nonneg (Real.log n)]
  refine (add_le_add hrec herr).trans ?_
  rw [neg_add, Real.exp_add, ← two_mul, ← mul_assoc]
  have h2 : 2 * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h2

/-- The coordinates with indices from 2 through the paper's cutoff give this dimension. -/
theorem dimension_ge {n : ℝ} (hlog : 80000 ≤ Real.log n) :
    Real.log n / 40000 ≤ ((⌊Real.log n / 20000⌋₊ - 1 : ℕ) : ℝ) := by
  have hm := Nat.lt_floor_add_one (Real.log n / 20000)
  have hm' : 1 ≤ ⌊Real.log n / 20000⌋₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ ⌊Real.log n / 20000⌋₊ by linarith)
  rw [Nat.cast_sub hm', Nat.cast_one]
  linarith

/-- The two losses from rounding down the modulus and the width cost at most a
factor of four, which the exponent slack absorbs. The outer division is in ℕ. -/
theorem width_ge {n : ℝ} (hn : 0 < n) (hlog : 80000 ≤ Real.log n) :
    n ^ (1 / 250 : ℝ) ≤
      ((2 ^ ⌊Real.log n / Real.log 2 / 200⌋₊ /
        2 ^ (24 * ⌊Real.log n / 20000⌋₊ + 1) : ℕ) : ℝ) := by
  let k := ⌊Real.log n / Real.log 2 / 200⌋₊
  let M := ⌊Real.log n / 20000⌋₊
  let q := 2 ^ k
  let d := 2 ^ (24 * M + 1)
  have hm : (M : ℝ) ≤ Real.log n / 20000 := Nat.floor_le (by linarith)
  have hk : Real.log n < 200 * ((k : ℝ) + 1) * Real.log 2 := by
    apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    dsimp [k]
    linarith only [Nat.lt_floor_add_one (Real.log n / Real.log 2 / 200)]
  have hd : 0 < d := by
    unfold d
    positivity
  have hpow : 2 * n ^ (1 / 250 : ℝ) * d ≤ (q : ℝ) := by
    dsimp [d, q]
    push_cast
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hn, Real.log_pow, Real.log_pow]
    push_cast
    have ht : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
    have hm' := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 24 * M + 3)
    linarith
  have hdiv : (q : ℝ) < ((q / d : ℕ) + 1 : ℝ) * d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (q / d))
  have hlt := (mul_lt_mul_iff_left₀ (by positivity : 0 < (d : ℝ))).mp (hpow.trans_lt hdiv)
  have ht := Real.one_le_rpow ((Real.log_nonneg_iff hn).mp (by linarith))
    (by norm_num : 0 ≤ (1 / 250 : ℝ))
  change n ^ (1 / 250 : ℝ) ≤ ((q / d : ℕ) : ℝ)
  linarith

end JonesFejer
