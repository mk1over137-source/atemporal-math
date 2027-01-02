/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

@[expose] public section

/-!
# Realizing a unital linear functional on elementary symmetric polynomials
-/

noncomputable section

namespace Thermal.Angle

open Polynomial

private theorem enumerate_roots {n : ℕ} (m : Multiset ℂ) (h : m.card = n) :
    ∃ a : Fin n → ℂ, Finset.univ.val.map a = m := by
  rw [← Multiset.length_toList] at h
  subst n
  exact ⟨m.toList.get, by rw [Finset.val_univ_fin, Multiset.map_coe, List.map_get_finRange,
    Multiset.coe_toList]⟩

private theorem prescribed_roots {n : ℕ} (e : ℕ → ℂ) (he : e 0 = 1) :
    ∃ a : Fin n → ℂ, ∀ k ≤ n, (Finset.univ.val.map a).esymm k = e k := by
  let b := fun j => (-1 : ℂ) ^ (n - j) * e (n - j)
  let p := ∑ j ∈ Finset.range (n + 1), C (b j) * X ^ j
  have hc (k : ℕ) (hk : k ≤ n) : p.coeff k = b k := by
    unfold p
    rw [finsetSum_coeff]
    simp [Nat.lt_succ_of_le hk]
  have ht : p.coeff n = 1 := by simp [hc n le_rfl, b, he]
  have hd : p.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (ht.trans_ne one_ne_zero)
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hlead : p.leadingCoeff = 1 := by rw [leadingCoeff, hd, ht]
  have hcard := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  obtain ⟨a, ha⟩ := enumerate_roots p.roots (hcard.trans hd)
  refine ⟨a, fun k hk => ?_⟩
  rw [ha]
  have hv := coeff_eq_esymm_roots_of_card hcard
    (show n - k ≤ p.natDegree by rw [hd]; exact Nat.sub_le n k)
  rw [hc _ (Nat.sub_le _ _), hlead, one_mul, hd] at hv
  dsimp only [b] at hv
  rw [Nat.sub_sub_self hk] at hv
  exact mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hv.symm

open MvPolynomial

variable {n : ℕ}

/-- Vieta reconstruction with arbitrary complex elementary symmetric data.
The representing tuple retains the multiplicity of every root. -/
theorem match_elementary (L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ) (h1 : L 1 = 1) :
    ∃ a : Fin n → ℂ, ∀ k, L (esymm (Fin n) ℂ k) = aeval a (esymm (Fin n) ℂ k) := by
  obtain ⟨a, ha⟩ := prescribed_roots (n := n) (fun k => L (esymm (Fin n) ℂ k))
    (by rw [esymm_zero, h1])
  refine ⟨a, fun k => ?_⟩
  by_cases hk : k ≤ n
  · rw [aeval_esymm_eq_multiset_esymm]
    exact (ha k hk).symm
  have hz : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hk)
  simp [esymm, hz]

private theorem newton_term (L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ) (k : ℕ) :
    L ((-1) ^ (k+1) * (k : MvPolynomial (Fin n) ℂ) * esymm (Fin n) ℂ k) =
      (-1) ^ (k+1) * (k : ℂ) * L (esymm (Fin n) ℂ k) := by
  have h : (-1) ^ (k+1) * (k : MvPolynomial (Fin n) ℂ) =
      algebraMap ℂ _ ((-1) ^ (k+1) * (k : ℂ)) := by simp
  rw [h, ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem newton_mixed (L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ)
    {c : ℕ → ℂ} (hc : ∀ k : ℕ, ∀ q, L (psum (Fin n) ℂ (k+1) * q) = c k * L q)
    (i k : ℕ) :
    L ((-1)^i * esymm (Fin n) ℂ i * psum (Fin n) ℂ (k+1)) =
      c k * ((-1)^i * L (esymm (Fin n) ℂ i)) := by
  have h : (-1 : MvPolynomial (Fin n) ℂ)^i =
      algebraMap ℂ _ ((-1 : ℂ)^i) := by simp
  rw [mul_comm, hc, h, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Newton's identities force the functional on every power sum to be point evaluation. -/
theorem power_roots_linear (L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ) (h1 : L 1 = 1)
    {c : ℕ → ℂ} (hc : ∀ k : ℕ, ∀ q, L (psum (Fin n) ℂ (k+1) * q) = c k * L q) :
    ∃ a : Fin n → ℂ, ∀ k, c k = ∑ i, (a i) ^ (k + 1) := by
  obtain ⟨a, ha⟩ := match_elementary L h1
  have hpsum (k : ℕ) : MvPolynomial.aeval a (psum (Fin n) ℂ k) = ∑ i, (a i)^k := by
    simp [psum]
  have he (i k : ℕ) :
      MvPolynomial.aeval a ((-1)^i * esymm (Fin n) ℂ i * psum (Fin n) ℂ (k+1)) =
        (∑ j, (a j)^(k+1)) * ((-1)^i * L (esymm (Fin n) ℂ i)) := by
    rw [ha, map_mul, hpsum, map_mul, map_pow, map_neg, map_one, mul_comm]
  refine ⟨a, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp : L (psum (Fin n) ℂ (k+1)) = c k := by
      simpa [h1] using hc k 1
    rw [← hp, ← hpsum, psum_eq_mul_esymm_sub_sum _ _ _ (Nat.succ_pos k), map_sub,
      map_sub, newton_term, ha, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      map_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    obtain ⟨hij, hi⟩ := Finset.mem_filter.mp hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [Set.mem_Ioo] at hi
    simp only at hij
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (newton_mixed L hc i l).trans ((ih l (by omega)) ▸ (he i l).symm)

end Thermal.Angle
