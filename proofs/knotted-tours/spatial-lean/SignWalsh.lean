/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib

/-!
# Walsh analysis on subsets

The sample points and the characters are both indexed by subsets of ι.
Toggling coordinates is symmetric difference. All sums use counting measure.
-/

open Finset
open scoped symmDiff
noncomputable section
namespace SignWalsh

variable {ι : Type*} [DecidableEq ι]

theorem card_toggle (S T : Finset ι) : #(S ∆ T) + 2 * #(S ∩ T) = #S + #T := by
  have h : Disjoint (S \ T) (T \ S) := by
    simp [Finset.disjoint_left]
    grind
  rw [Finset.symmDiff_def, card_union_of_disjoint h]
  have h' := card_sdiff_add_card_inter T S
  rw [inter_comm] at h'
  have := card_sdiff_add_card_inter S T
  omega

/-- Real Walsh character. -/
def chi (S x : Finset ι) : ℝ := (-1 : ℝ) ^ #(S ∩ x)

theorem chi_comm (S x : Finset ι) : chi S x = chi x S := by simp [chi, inter_comm]

theorem chi_mul (S T x : Finset ι) : chi (S ∆ T) x = chi S x * chi T x := by
  have h : (S ∆ T) ∩ x = (S ∩ x) ∆ (T ∩ x) := by
    ext i
    simp only [mem_inter, mem_symmDiff]
    tauto
  unfold chi
  rw [h, ← pow_add, ← card_toggle, pow_add, pow_mul]
  norm_num

theorem chi_shift (S x y : Finset ι) : chi S (x ∆ y) = chi S x * chi S y := by
  rw [chi_comm, chi_mul, chi_comm x, chi_comm y]

theorem chi_single (S : Finset ι) (i : ι) : chi S {i} = if i ∈ S then -1 else 1 := by
  by_cases h : i ∈ S
  · simp [chi, h]
  · have : S ∩ {i} = ∅ := by ext; simp; grind
    simp [chi, this, h]

theorem chi_sq (S x : Finset ι) : chi S x ^ 2 = 1 := by
  rw [sq, ← chi_mul]
  simp [chi]

variable [Fintype ι]

theorem sum_shift (S : Finset ι) (f : Finset ι → ℝ) :
    ∑ x, f (x ∆ S) = ∑ x, f x := Equiv.sum_comp (symmDiff_left_involutive S).toPerm f

theorem chi_sum (S : Finset ι) :
    ∑ x, chi S x = if S = ∅ then (Fintype.card (Finset ι) : ℝ) else 0 := by
  split
  next h => simp [h,chi]
  next h =>
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp h
    have e := sum_shift {i} (chi S)
    simp only [chi_shift, chi_single, ite_eq_left hi, mul_neg_one, sum_neg_distrib] at e
    linarith

theorem chi_orth (S T : Finset ι) :
    ∑ x, chi S x * chi T x = if S = T then (Fintype.card (Finset ι) : ℝ) else 0 := by
  simp_rw [← chi_mul]
  simp [chi_sum]

/-- Normalized Walsh coefficients. -/
def coeff (f : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ x, f x * chi S x) / Fintype.card (Finset ι)

theorem inversion (f : Finset ι → ℝ) (x : Finset ι) : ∑ S, coeff f S * chi S x = f x := by
  simp only [coeff, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  have hs (y : Finset ι) : ∑ S, chi S y * chi S x =
      if y = x then (Fintype.card (Finset ι) : ℝ) else 0 := by
    simp_rw [chi_comm _ y, chi_comm _ x, chi_orth]
  simp_rw [hs]
  simp [mul_ite]

theorem plancherel (f g : Finset ι → ℝ) :
    ∑ x, f x * g x = (Fintype.card (Finset ι) : ℝ) * ∑ S, coeff f S * coeff g S := by
  have h (S : Finset ι) : (∑ x, g x * chi S x) =
      coeff g S * (Fintype.card (Finset ι) : ℝ) := by
    rw [coeff, div_mul_cancel₀ _ (by positivity)]
  conv_lhs => enter [2,x,1]; rw [← inversion f x]
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro S _
  simp_rw [mul_assoc, mul_comm (chi S _), ← mul_sum]
  rw [h]
  ring

theorem parseval (f : Finset ι → ℝ) :
    ∑ x, f x ^ 2 = (Fintype.card (Finset ι) : ℝ) * ∑ S, coeff f S ^ 2 := by
  simp only [sq, plancherel f f]

theorem coeff_delta (f : Finset ι → ℝ) (T S : Finset ι) :
    coeff (fun x => f x - f (x ∆ T)) S = coeff f S * (1 - chi S T) := by
  have h : ∑ x, f (x ∆ T) * chi S x = (∑ x, f x * chi S x) * chi S T := by
    rw [← sum_shift T (fun x => f (x ∆ T) * chi S x)]
    simp_rw [symmDiff_symmDiff_cancel_right,chi_shift,← mul_assoc,sum_mul]
  simp only [coeff, sub_mul, sum_sub_distrib, h]
  ring

theorem energy (f : Finset ι → ℝ) (T : Finset ι) :
    ∑ x, (f x - f (x ∆ T))^2 =
      (Fintype.card (Finset ι) : ℝ) * ∑ S, (coeff f S)^2 * (2 * (1 - chi S T)) := by
  rw [parseval (fun x => f x - f (x ∆ T))]
  congr 1
  apply sum_congr rfl
  intro S _
  rw [coeff_delta, mul_pow]
  have h := chi_sq S T
  congr 1
  nlinarith

/-- The weight change under toggling S is a sum of independent signs. -/
def walk (S x : Finset ι) : ℝ := ∑ i ∈ S, chi {i} x

omit [Fintype ι] in
theorem walk_eq (S x : Finset ι) : walk S x = (#(x ∆ S) : ℝ) - #x := by
  have h (i : ι) : chi {i} x = 1 - 2 * (if i ∈ x then 1 else (0 : ℝ)) := by
    rw [chi_comm, chi_single]
    split <;> norm_num
  have hh : S.filter (fun i => i ∈ x) = S ∩ x := by ext; simp
  simp only [walk, h, sum_sub_distrib, ← mul_sum, sum_boole, hh, sum_const, nsmul_eq_mul, mul_one]
  have hc := card_toggle x S
  rw [inter_comm] at hc
  have hr : (#(x ∆ S) : ℝ) + 2 * #(S ∩ x) = #x + #S := by exact_mod_cast hc
  linarith

theorem walk_sq (S : Finset ι) :
    ∑ x, (walk S x)^2 = Fintype.card (Finset ι) * (#S : ℝ) := by
  simp only [walk, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply Eq.trans _ (show ∑ _i ∈ S, (Fintype.card (Finset ι) : ℝ) =
      Fintype.card (Finset ι) * (#S : ℝ) by simp [mul_comm])
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  simp [chi_orth, hi]

private lemma even_coeff (f : Finset ι → ℝ)
    (he : ∀ x, f (x ∆ univ) = f x) (i : ι) : coeff f {i} = 0 := by
  have h := coeff_delta f univ {i}
  rw [chi_comm, chi_single] at h
  simp [he, show coeff (fun _ : Finset ι => 0) {i} = 0 by simp [coeff]] at h
  linarith

private lemma energy_bound (f : Finset ι → ℝ) (he : ∀ x, f (x ∆ univ) = f x) :
    8 * (∑ x, f x ^ 2) ≤
      8 * Fintype.card (Finset ι) * coeff f ∅ ^ 2 +
      ∑ i : ι, ∑ x, (f x - f (x ∆ {i}))^2 := by
  have h (S : Finset ι) :
      ∑ i : ι, (2 * (1 - chi S {i})) = 4 * (#S : ℝ) := by
    have hh (i : ι) : 2 * (1 - chi S {i}) =
        4 * (if i ∈ S then (1 : ℝ) else 0) := by rw [chi_single]; split <;> norm_num
    simp_rw [hh, ← mul_sum]
    simp
  simp_rw [energy]
  rw [← mul_sum, sum_comm (s := univ) (t := (univ : Finset (Finset ι)))]
  simp_rw [← mul_sum _ _ (coeff f _ ^ 2), h]
  rw [parseval, mul_assoc, mul_left_comm, mul_left_comm 8, ← mul_add, mul_sum _ _ (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : 8 * coeff f ∅ ^ 2 = ∑ S, if S = ∅ then 8 * coeff f S ^ 2 else 0 := by simp
  rw [hh, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases h0 : S = ∅
  · simp [h0]
  by_cases h1 : #S = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    simp [even_coeff f he]
  have h2 : (2 : ℝ) ≤ #S := by
    have hc := card_pos.mpr (ne_empty_iff_nonempty.mp h0)
    exact_mod_cast (show 2 ≤ #S by omega)
  simp [h0]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (coeff f S))]

private lemma walk_even (S x : Finset ι) : |walk S (x ∆ univ)| = |walk S x| := by
  have h (i : ι) : chi {i} (x ∆ univ) = -chi {i} x := by
    rw [chi_shift, chi_comm _ univ, chi_single]
    simp
  simp [walk,h]

omit [Fintype ι] in
private lemma walk_gradient (S x : Finset ι) (i : ι) :
    (|walk S x| - |walk S (x ∆ {i})|)^2 ≤ if i ∈ S then 4 else 0 := by
  have h (j : ι) : chi {j} x - chi {j} (x ∆ {i}) =
      if j = i then 2 * chi {j} x else 0 := by
    rw [chi_shift,chi_single]
    by_cases hj : j = i
    · simp [hj]; ring
    · simp [hj,Ne.symm hj]
  have hh : walk S x - walk S (x ∆ {i}) =
      if i ∈ S then 2 * chi {i} x else 0 := by
    simp only [walk, ← sum_sub_distrib,h,sum_ite_eq']
  apply (sq_le_sq.mpr (abs_abs_sub_abs_le _ _)).trans
  rw [hh]
  split <;> norm_num [mul_pow,chi_sq]

/-- A scalar first-moment Rademacher estimate via the even-function spectral gap.
See Latała–Oleszkiewicz and the comparison in Tau Ceti PR 61362. -/
theorem walk_abs (S : Finset ι) :
    Fintype.card (Finset ι) * Real.sqrt ((#S : ℝ)/2) ≤ ∑ x, |walk S x| := by
  have h := energy_bound (fun x => |walk S x|) (walk_even S)
  simp only [sq_abs, walk_sq] at h
  have hg := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun x _ => walk_gradient S x i
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hg
  have e : ∑ i : ι, (if i ∈ S then (4 : ℝ) else 0) = #S * (4 : ℝ) := by
    rw [← sum_filter]
    simp
  rw [e] at hg
  have hn : (0 : ℝ) < Fintype.card (Finset ι) := by positivity
  have hc : (#S : ℝ)/2 ≤ coeff (fun x => |walk S x|) ∅ ^ 2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith
  rw [mul_comm, ← le_div_iff₀ hn]
  have hm : coeff (fun x => |walk S x|) ∅ = (∑ x, |walk S x|) / Fintype.card (Finset ι) := by
    simp [coeff,chi]
  rw [hm] at hc
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,hc⟩)

/-- Number of upward level crossings when translating all points by S. -/
def crossings (S : Finset ι) : ℝ := ∑ x : Finset ι, ((#(x ∆ S) - #x : ℕ) : ℝ)

theorem crossings_lower (S : Finset ι) :
    Fintype.card (Finset ι) * Real.sqrt ((#S : ℝ)/2) ≤ 2 * crossings S := by
  have he (x : Finset ι) : |walk S x| = ((#(x ∆ S) - #x : ℕ) : ℝ)
      + ((#x - #(x ∆ S) : ℕ) : ℝ) := by
    rw [walk_eq]
    rcases le_total #x #(x ∆ S) with h|h
    · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero,
        abs_of_nonneg (by exact sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add,
        abs_of_nonpos (by exact sub_nonpos.mpr (Nat.cast_le.mpr h)),neg_sub]
  have hh := sum_shift S (fun x => ((#(x ∆ S) - #x : ℕ) : ℝ))
  simp only [symmDiff_symmDiff_cancel_right] at hh
  apply (walk_abs S).trans
  simp_rw [he]
  rw [sum_add_distrib,hh,← two_mul,crossings]

end SignWalsh
