/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAltLayer
import PetalCount
import PetalStages
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The comparison of words and stage sum with a small exponent

The loss of one layer is 2 raised to the mean number of bad blocks, which is at most
min (6, 24 d / (2r+1)). This gives the exponent 6 log 2 / log (3/2) < 10.26. It is smaller
than the exponent 8 log 2 / log 1.64 of the paper.
-/

namespace StretchAlt

open Finset PetalInsert PetalUpper PetalCyclic PetalRepair Real

/-- Mean number of bad blocks allowed for one layer. -/
noncomputable def mu (r d : ℕ) : ℝ := min 6 (24 * d / (2*r+1))

private theorem tangent (μ : ℝ) (b : ℕ) :
    (2 : ℝ)^(-μ) * (1 - (b - μ) * log 2) * 2^b ≤ 1 := by
  have h := add_one_le_exp ((μ - b) * log 2)
  have e : exp ((μ - b) * log 2) = 2^μ / 2^b := by
    rw [mul_comm, exp_mul, exp_log two_pos, rpow_sub two_pos, rpow_natCast]
  rw [e, le_div_iff₀ (by positivity)] at h
  calc
    _ = (2 : ℝ)^(-μ) * (((μ - b) * log 2 + 1) * 2^b) := by ring
    _ ≤ (2 : ℝ)^(-μ) * 2^μ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by rw [← rpow_add two_pos]; simp

/-- One more layer costs a factor 2 ^ mu r d. -/
theorem layer_sharp (r d : ℕ) :
    (2^d * d.factorial * ∑ k ∈ range (r+1), count r k * D (2*r+1) d k : ℤ) ≤
      (2 : ℝ)^(mu r d) * count (r+d) d := by
  obtain ⟨U, hU, total, mean⟩ := layer_configs r d
  have upper := count_clean U fun C hC => (hU C hC).1
  have mean' : ∑ C ∈ U, ∑ σ : Equiv.Perm (Fin d), #(badBlocks C σ) ≤ d.factorial * 6 * #U := by
    calc
      _ ≤ ∑ _C ∈ U, d.factorial * 6 := sum_le_sum fun C _ => total_bad _ _
      _ = _ := by simp [mul_comm]
  set μ := mu r d with hμ
  set B : ℕ := ∑ C ∈ U, ∑ σ : Equiv.Perm (Fin d), #(badBlocks C σ) with hB
  have hBμ : (B : ℝ) ≤ μ * (d.factorial * #U) := by
    have h₁ : (B : ℝ) ≤ 6 * (d.factorial * #U) := by
      have : (B : ℝ) ≤ d.factorial * 6 * #U := by exact_mod_cast mean'
      linarith
    have h₂ : (B : ℝ) ≤ 24 * d / (2*r+1) * (d.factorial * #U) := by
      have : ((2*r+1) * B : ℝ) ≤ 24 * d * d.factorial * #U := by exact_mod_cast mean
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    rcases min_choice (6 : ℝ) (24 * d / (2*r+1)) with h | h
    · rw [hμ, mu, h]; exact h₁
    · rw [hμ, mu, h]; exact h₂
  have point : ∀ C ∈ U, ∀ σ : Equiv.Perm (Fin d),
      (2 : ℝ)^d * ((2 : ℝ)^(-μ) * (1 - (#(badBlocks C σ) - μ) * log 2)) ≤ #(cleanSet C σ) := by
    intro C hC σ
    have h : (2 : ℝ)^d ≤ #(cleanSet C σ) * 2^#(badBlocks C σ) := by
      exact_mod_cast clean_card C (hU C hC).2 σ
    have ht := tangent μ #(badBlocks C σ)
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2^#(badBlocks C σ) by positivity)
    calc
      _ = (2 : ℝ)^d *
          ((2 : ℝ)^(-μ) * (1 - (#(badBlocks C σ) - μ) * log 2) * 2^#(badBlocks C σ)) := by ring
      _ ≤ (2 : ℝ)^d * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by rwa [mul_one]
  have sum : (2 : ℝ)^d * ((2 : ℝ)^(-μ) * (d.factorial * #U)) ≤ count (r+d) d := by
    calc
      _ ≤ (2 : ℝ)^d *
          ((2 : ℝ)^(-μ) * (d.factorial * #U - (B - μ * (d.factorial * #U)) * log 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        have : (B - μ * (d.factorial * #U)) * log 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg (by norm_num))
        linarith
      _ = ∑ C ∈ U, ∑ σ : Equiv.Perm (Fin d),
          (2 : ℝ)^d * ((2 : ℝ)^(-μ) * (1 - (#(badBlocks C σ) - μ) * log 2)) := by
        have hs : ∑ C ∈ U, ∑ σ : Equiv.Perm (Fin d), (1 - (#(badBlocks C σ) - μ) * log 2) =
            d.factorial * #U - (B - μ * (d.factorial * #U)) * log 2 := by
          simp only [sub_mul, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul, mul_one, hB, Nat.cast_sum]
          ring
        rw [← hs]
        simp only [mul_sum]
      _ ≤ ∑ C ∈ U, ∑ σ : Equiv.Perm (Fin d), (#(cleanSet C σ) : ℝ) :=
        sum_le_sum fun C hC => sum_le_sum fun σ _ => point C hC σ
      _ ≤ _ := by exact_mod_cast upper
  have cast : ((2^d * d.factorial * ∑ k ∈ range (r+1), count r k * D (2*r+1) d k : ℤ) : ℝ) =
      2^d * (d.factorial * #U) := by
    rw [← total]
    push_cast
    ring
  rw [cast]
  calc
    _ = (2 : ℝ)^μ * ((2 : ℝ)^d * ((2 : ℝ)^(-μ) * (d.factorial * #U))) := by
      have : (2 : ℝ)^μ * (2 : ℝ)^(-μ) = 1 := by rw [← rpow_add two_pos]; simp
      linear_combination -((2 : ℝ)^d * (d.factorial * #U)) * this
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)

/-- The loss of one layer against the growth of a power of 2n+1. -/
theorem loss_sharp {β : ℝ} (hβ : 6 * log 2 ≤ β * log (3/2)) {y : ℝ} (hy : 0 ≤ y) :
    (2 : ℝ)^(min 6 (12*y)) ≤ (1 + y)^β := by
  have hl : 0 < log (3/2 : ℝ) := log_pos (by norm_num)
  have hβ₀ : 0 ≤ β := by
    by_contra h
    have : β * log (3/2) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) hl
    have : 0 < log 2 := log_pos (by norm_num)
    linarith
  have base : (2 : ℝ)^(6 : ℝ) ≤ (3/2 : ℝ)^β := by
    rw [rpow_def_of_pos two_pos, rpow_def_of_pos (by norm_num)]
    exact exp_le_exp.mpr (by linarith)
  rcases le_total (1/2) y with h | h
  · calc
      _ ≤ (2 : ℝ)^(6 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _)
      _ ≤ (3/2 : ℝ)^β := base
      _ ≤ _ := rpow_le_rpow (by norm_num) (by linarith) hβ₀
  · have hb := rpow_one_add_le_one_add_mul_self (s := (1/2 : ℝ)) (by norm_num)
      (show 0 ≤ 2*y by linarith) (show 2*y ≤ 1 by linarith)
    calc
      _ ≤ (2 : ℝ)^(12*y) := rpow_le_rpow_of_exponent_le (by norm_num) (min_le_right _ _)
      _ = ((2 : ℝ)^(6 : ℝ))^(2*y) := by rw [← rpow_mul two_pos.le]; ring_nf
      _ ≤ ((3/2 : ℝ)^β)^(2*y) := rpow_le_rpow (by positivity) base (by linarith)
      _ = ((1 + 1/2 : ℝ)^(2*y))^β := by
        rw [← rpow_mul (by norm_num), ← rpow_mul (by norm_num), mul_comm β]
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) (hb.trans_eq (by ring)) hβ₀

theorem A_le_sharp {β : ℝ} (hβ : 6 * log 2 ≤ β * log (3/2)) (n d : ℕ) (h : d ≤ n) :
    (A n d : ℝ) ≤ (2*n+1 : ℝ)^β * count n d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [A_zero]
      split
      · subst n
        have : (1 : ℝ) ≤ count 0 0 := by exact_mod_cast count_zero_pos
        simpa using this
      · push_cast
        positivity
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hM : (0 : ℝ) < 2*r+1 := by positivity
    have grow : (2*r+1 : ℝ) * (1 + 2*d/(2*r+1)) = 2*((r+d : ℕ) : ℝ) + 1 := by
      push_cast
      field_simp
      ring
    have hr : (∑ k ∈ range (r+1), A r k * D (2*r+1) d k : ℤ) ≤
        (2*r+1 : ℝ)^β * (∑ k ∈ range (r+1), count r k * D (2*r+1) d k : ℤ) := by
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih r (by omega) k hk)
        (by exact_mod_cast D_nonneg hk d)
    have hl := layer_sharp r d
    have hy := loss_sharp hβ (y := 2*d/(2*r+1)) (by positivity)
    have e : mu r d = min 6 (12 * (2*(d:ℝ)/(2*r+1))) := by
      unfold mu
      congr 1
      ring
    rw [A_layer]
    calc
      _ = (2^d * d.factorial : ℝ) * (∑ k ∈ range (r+1), A r k * D (2*r+1) d k : ℤ) := by
        push_cast; ring
      _ ≤ (2^d * d.factorial : ℝ) * ((2*r+1 : ℝ)^β *
          (∑ k ∈ range (r+1), count r k * D (2*r+1) d k : ℤ)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (2*r+1 : ℝ)^β *
          (2^d * d.factorial * ∑ k ∈ range (r+1), count r k * D (2*r+1) d k : ℤ) := by
        push_cast; ring
      _ ≤ (2*r+1 : ℝ)^β * ((1 + 2*d/(2*r+1))^β * count (r+d) d) := by
        refine mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)
        rw [e]
        exact mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← mul_rpow hM.le (by positivity), grow]

/-- Words with different numbers of available pairs are different. -/
theorem sum_count_le (n : ℕ) : ∑ d ∈ range (n+1), count n d ≤ L n := by
  classical
  have disj : ((range (n+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (layerWords n) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun w h h' => hne
      (size_unique (mem_layerWords.mp h).2.1 (mem_layerWords.mp h').2.1)
  rw [L, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ∑ d ∈ range (n+1), #(layerWords n d) ≤ _
  rw [← card_biUnion disj]
  refine card_le_card fun w hw => ?_
  obtain ⟨d, -, hw⟩ := mem_biUnion.mp hw
  exact mem_filter.mpr ⟨mem_univ _, (mem_layerWords.mp hw).1⟩

/-- The comparison for every admissible exponent. -/
theorem words_beta {β : ℝ} (hβ : 6 * log 2 ≤ β * log (3/2)) (n : ℕ) :
    (2*n+1 : ℝ)^(-β) * stageCount 0 1 n ≤ L n := by
  have hp : (0 : ℝ) < 2*n+1 := by positivity
  rw [rpow_neg hp.le, inv_mul_le_iff₀ (by positivity)]
  calc
    _ = ((∑ d ∈ range (n+1), A n d : ℤ) : ℝ) := by rw [A_sum]; simp
    _ ≤ ∑ d ∈ range (n+1), (2*n+1 : ℝ)^β * count n d := by
      push_cast
      exact sum_le_sum fun d hd => A_le_sharp hβ n d (Nat.le_of_lt_succ (mem_range.mp hd))
    _ = (2*n+1 : ℝ)^β * (∑ d ∈ range (n+1), count n d : ℕ) := by rw [← mul_sum]; push_cast; rfl
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast sum_count_le n

/-- The comparison with the exponent 6 log 2 / log (3/2) = 10.257.... -/
theorem words_sharp (n : ℕ) :
    (2*n+1 : ℝ)^(-(6 * log 2 / log (3/2))) * stageCount 0 1 n ≤ L n :=
  words_beta (by rw [div_mul_cancel₀ _ (log_pos (by norm_num)).ne']) n

/-- The exponent of the paper is admissible. -/
theorem beta_paper : 6 * log 2 ≤ 8 * log 2 / log 1.64 * log (3/2) := by
  have h₁ : 0 < log (1.64 : ℝ) := log_pos (by norm_num)
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ h₁]
  have h : 6 * log (1.64 : ℝ) ≤ 8 * log (3/2) := by
    have := log_le_log (show (0 : ℝ) < 1.64^6 by positivity)
      (show (1.64 : ℝ)^6 ≤ (3/2)^8 by norm_num)
    rw [log_pow, log_pow] at this
    exact_mod_cast this
  nlinarith

/-- The comparison of the three counts, with β = 8 log 2 / log 1.64 as in the paper: the numbers of
linear words, of cyclic words and the stage sum agree up to a power of N = 2n+1. The sum over stages `stageCount 0 1 n` equals the number A_n(1) of matched words of the
paper by a lemma that is proved on paper only. -/
theorem counts_agree (n : ℕ) :
    let β : ℝ := 8 * log 2 / log 1.64
    let N : ℝ := 2*n+1
    (N^(-β) * stageCount 0 1 n ≤ L n ∧ (L n : ℝ) ≤ stageCount 0 1 n) ∧
      N^(1-β) * stageCount 0 1 n ≤ F (2*n+1) ∧ (F (2*n+1) : ℝ) ≤ N^2 * stageCount 0 1 n := by
  intro β N
  have hN : 0 < N := by positivity
  have h₁ : N^(-β) * stageCount 0 1 n ≤ L n := words_beta beta_paper n
  have h₂ : L n ≤ stageCount 0 1 n := timed_le n
  obtain ⟨h₃, h₄⟩ := cut_bounds n
  have h₃' : (2*n+1 : ℝ) * L n ≤ F (2*n+1) := by exact_mod_cast h₃
  have h₄' : (F (2*n+1) : ℝ) ≤ (2*n+1 : ℝ)^2 * L n := by exact_mod_cast h₄
  have h₂' : (L n : ℝ) ≤ stageCount 0 1 n := by exact_mod_cast h₂
  refine ⟨⟨h₁, h₂'⟩, ?_, h₄'.trans (mul_le_mul_of_nonneg_left h₂' (by positivity))⟩
  calc
    _ = N * (N^(-β) * stageCount 0 1 n) := by
      rw [sub_eq_add_neg, rpow_add hN, rpow_one, mul_assoc]
    _ ≤ N * L n := mul_le_mul_of_nonneg_left h₁ hN.le
    _ ≤ _ := h₃'

end StretchAlt
