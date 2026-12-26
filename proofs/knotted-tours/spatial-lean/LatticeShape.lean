/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeGradient

/-! # From an adjacent atom estimate to bounds on the square of each mass -/
open MeasureTheory
namespace LatticeLimit
noncomputable section
variable {μ : ProbabilityMeasure ℤ} {T L : ℝ}

/-- Normalized adjacent difference bound at scale T. -/
def Gradient (μ : ProbabilityMeasure ℤ) (T L : ℝ) : Prop :=
  ∀ i, T^2 * |atom μ (i+1) - atom μ i| ≤ L

theorem Decay.to_gradient {a c C : ℝ} (hd : Decay μ T a c C) (hT : 0 < T)
    (ha : 0 < a) (hc : 0 < c) : Gradient μ T (cost a c C 1) :=
  fun i => by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < T^2)).mp (hd.gradient hT ha hc i)

private theorem steps (g : Gradient μ T L) (k : ℤ) (m : ℕ) :
    T^2 * |atom μ (k+m) - atom μ k| ≤ (m:ℝ) * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le _ (atom μ (k+m)) _) (sq_nonneg T))
    rw [mul_add, add_comm]
    exact add_le_add ih (g _)

private theorem forward (g : Gradient μ T L) (i k : ℤ) (h : k ≤ i) :
    T^2 * |atom μ i - atom μ k| ≤ |(i:ℝ)-k| * L := by
  have s := steps g k (i-k).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), show k + (i-k) = i by omega] at s
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (k:ℝ) ≤ i)),
    ← Int.cast_sub, ← Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_natCast]
  exact s

theorem Gradient.bound (g : Gradient μ T L) (i k : ℤ) :
    T^2 * |atom μ i - atom μ k| ≤ |(i:ℝ)-k| * L := by
  rcases le_total k i with h | h
  · exact forward g _ _ h
  rw [abs_sub_comm, abs_sub_comm (i:ℝ)]
  exact forward g _ _ h

theorem finset_mass (μ : ProbabilityMeasure ℤ) (s : Finset ℤ) :
    (μ : Measure ℤ).real (s : Set ℤ) = ∑ i ∈ s, atom μ i := by
  exact (sum_measureReal_preimage_singleton (μ := (μ : Measure ℤ)) s
    (f := id) (fun i _ => MeasurableSet.singleton i)).symm

private theorem outward (k m : ℤ) (hm : 0 ≤ m) :
    ∃ s : Finset ℤ, (s.card : ℝ) = m + (1:ℝ) ∧
      ∀ i ∈ s, |(k:ℝ)| ≤ |(i:ℝ)| ∧ |(i:ℝ)-k| ≤ (m:ℝ) := by
  have aux : ∀ a : ℤ, ((Finset.Icc a (a+m)).card : ℝ) = m + (1:ℝ) := by
    intro a
    rw [Int.card_Icc]
    exact_mod_cast (show ((a+m+1-a).toNat : ℤ) = m+1 by omega)
  by_cases h : 0 ≤ k
  · refine ⟨Finset.Icc k (k+m), aux k, fun i hi => ?_⟩
    rw [Finset.mem_Icc] at hi
    exact_mod_cast (show |k| ≤ |i| ∧ |i-k| ≤ m by
      rw [abs_of_nonneg h, abs_of_nonneg (by omega : 0 ≤ i), abs_le]; omega)
  refine ⟨Finset.Icc (k-m) (k-m+m), aux _, fun i hi => ?_⟩
  rw [Finset.mem_Icc] at hi
  exact_mod_cast (show |k| ≤ |i| ∧ |i-k| ≤ m by
    rw [abs_of_nonpos (by omega : k ≤ 0), abs_of_nonpos (by omega : i ≤ 0), abs_le]; omega)

theorem Gradient.atom_square (g : Gradient μ T L) (hL : 0 < L) (k : ℤ) :
    (T * atom μ k)^2 ≤
      4 * L * (μ : Measure ℤ).real {i | |(k:ℝ)| ≤ |(i:ℝ)|} := by
  let a := atom μ k
  have ha : 0 ≤ a := measureReal_nonneg
  let r := T^2 * a / (2*L)
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨s, hs, hi⟩ := outward k ⌊r⌋ (Int.floor_nonneg.mpr hr)
  have hsize : T^2 * a ≤ (s.card:ℝ) * (2*L) :=
    (div_le_iff₀ (by positivity)).mp (hs.symm ▸ (Int.lt_floor_add_one r).le)
  have hmass : (s.card:ℝ) * (a/2) ≤ (μ : Measure ℤ).real (s : Set ℤ) := by
    rw [finset_mass, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro i h
    have hb : |(i:ℝ)-k| ≤ r := (hi i h).2.trans (Int.floor_le r)
    have hd := (g.bound i k).trans (mul_le_mul_of_nonneg_right hb hL.le)
    have he : r * L = T^2 * a/2 := by unfold r; field_simp
    rw [he] at hd
    by_cases hT : T = 0
    · have hm : r = 0 := by simp [r,hT]
      rw [hm, abs_nonpos_iff, sub_eq_zero] at hb
      have hik : i = k := by exact_mod_cast hb
      rw [hik]
      exact half_le_self ha
    have hf := le_of_mul_le_mul_left
      (hd.trans_eq (show T^2 * a / 2 = T^2 * (a/2) by ring)) (sq_pos_of_ne_zero hT)
    change a/2 ≤ atom μ i
    change |atom μ i - a| ≤ a/2 at hf
    linarith [(abs_le.mp hf).1]
  have hb := hmass.trans (measureReal_mono (μ := (μ : Measure ℤ))
    (s₂ := {i : ℤ | |(k:ℝ)| ≤ |(i:ℝ)|}) (fun i h => (hi i h).1))
  change (T*a)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hsize ha, mul_le_mul_of_nonneg_left hb hL.le]

end
end LatticeLimit
