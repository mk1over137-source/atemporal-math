/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBound

/-!
# Equiangular tight frames attain the bound

For equally likely pure states given by an equiangular tight frame the least error equals
`u / (1 + u)`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [Fintype ι] [LinearOrder ι] in
omit [DecidableEq d] in
lemma posSemidef_of_proj {P : Matrix d d 𝕜} (hP : Pᴴ = P) (hPP : P * P = P) : P.PosSemidef := by
  have := posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at this

omit [Fintype ι] [LinearOrder ι] in
lemma isTest_of_proj {P : Matrix d d 𝕜} (hP : Pᴴ = P) (hPP : P * P = P) : IsTest P := by
  refine ⟨posSemidef_of_proj hP hPP, posSemidef_of_proj (by simp [hP]) ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hPP]; simp

omit [Fintype ι] [LinearOrder ι] in
/-- An explicit test between two pure states with squared overlap `c`. -/
lemma pairError_pure_le {P Q : Matrix d d 𝕜} (hP : Pᴴ = P) (hPP : P * P = P) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) {c w : ℝ} (hw : 0 ≤ w) (hc : c ≤ 1) (hPQP : P * Q * P = c • P)
    (hQPQ : Q * P * Q = c • Q) (h1 : rtr P = 1) (h2 : rtr Q = 1) (h3 : rtr (P * Q) = c) :
    pairError (w • P) (w • Q) ≤ w * (1 - √(1 - c)) := by
  have hP' := (posSemidef_of_proj hP hPP).smul hw
  have hQ' := (posSemidef_of_proj hQ hQQ).smul hw
  rcases hc.eq_or_lt with rfl | hc
  · refine (pairError_le hP' hQ' isTest_zero).trans (le_of_eq ?_)
    simp [testError, h1]
  set y := √(1 - c) with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  set Δ := P - Q with hΔ
  have hΔH : Δᴴ = Δ := by simp [hΔ, hP, hQ]
  have hΔ2 : Δ * Δ = P + Q - P * Q - Q * P := by
    rw [hΔ, sub_mul, mul_sub, mul_sub, hPP, hQQ]; abel
  have hΔ3 : Δ * (Δ * Δ) = y ^ 2 • Δ := by
    rw [hΔ2, hΔ, hy2]
    have e1 : P * (P * Q) = P * Q := by rw [← Matrix.mul_assoc, hPP]
    have e2 : Q * (Q * P) = Q * P := by rw [← Matrix.mul_assoc, hQQ]
    have e3 : P * (Q * P) = c • P := by rw [← Matrix.mul_assoc, hPQP]
    have e4 : Q * (P * Q) = c • Q := by rw [← Matrix.mul_assoc, hQPQ]
    simp only [sub_mul, mul_sub, mul_add, e1, e2, e3, e4, hPP, hQQ]
    module
  set M := (1 / (2 * y ^ 2)) • (Δ * Δ + y • Δ) with hM
  have hMH : Mᴴ = M := by simp [hM, hΔH]
  have hMM : M * M = M := by
    have e : (Δ * Δ + y • Δ) * (Δ * Δ + y • Δ) = (2 * y ^ 2) • (Δ * Δ + y • Δ) := by
      have e4 : Δ * Δ * (Δ * Δ) = y ^ 2 • (Δ * Δ) := by
        rw [Matrix.mul_assoc, hΔ3, mul_smul_comm]
      have e5 : Δ * Δ * Δ = y ^ 2 • Δ := by rw [Matrix.mul_assoc, hΔ3]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e4, e5, hΔ3]
      module
    rw [hM, smul_mul_assoc, mul_smul_comm, e, smul_smul, smul_smul]
    congr 1
    field_simp
  refine (pairError_le hP' hQ' (isTest_of_proj hMH hMM)).trans (le_of_eq ?_)
  have e1 : testError (w • P) (w • Q) M = w * (rtr P - rtr (Δ * M)) := by
    simp only [testError, hΔ, sub_sub_cancel, smul_mul_assoc, rtr_smul, mul_sub, Matrix.mul_one,
      rtr_sub, sub_mul]
    ring
  have h3' : rtr (Q * P) = c := by rw [rtr_mul_comm, h3]
  have e2 : rtr (Δ * M) = y := by
    rw [hM, mul_smul_comm, mul_add, hΔ3, mul_smul_comm, hΔ2, hΔ]
    simp only [rtr_smul, rtr_add, rtr_sub, h1, h2, h3, h3']
    have : c = 1 - y ^ 2 := by linarith
    rw [this]; field_simp; ring
  rw [e1, e2, h1]

/-- The weighted states of an equal-norm frame `v`: each `v i` has probability `1 / N`. -/
noncomputable def frameStates (v : ι → d → 𝕜) (i : ι) : Matrix d d 𝕜 :=
  (1 / (Fintype.card ι : ℝ)) • vecMulVec (v i) (star (v i))

omit [LinearOrder ι] [DecidableEq d] in
/-- The total trace of the states of an equal-norm frame is one. -/
lemma sum_rtr_frameStates [Nonempty ι] {v : ι → d → 𝕜} (hunit : ∀ i, star (v i) ⬝ᵥ v i = 1) :
    ∑ i, rtr (frameStates v i) = 1 := by
  have h (i : ι) : rtr (frameStates v i) = 1 / (Fintype.card ι : ℝ) := by
    rw [frameStates, rtr_smul, rtr, trace_vecMulVec, dotProduct_comm, hunit, RCLike.one_re, mul_one]
  simp [h]

/-- **Sharpness.** For every equiangular tight frame of `N ≥ 2` unit vectors in dimension `D`, taken
as equally likely pure states, the bound of `optError_le_tradeoff` is an equality, and both sides are
`1 - D / N`. -/
theorem optError_frameStates (hι : 2 ≤ Fintype.card ι) (v : ι → d → 𝕜) (c : ℝ)
    (hunit : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hangle : ∀ i j, i ≠ j → ‖star (v i) ⬝ᵥ v j‖ ^ 2 = c)
    (htight : ∑ i, vecMulVec (v i) (star (v i)) =
      ((Fintype.card ι : ℝ) / Fintype.card d) • (1 : Matrix d d 𝕜)) :
    optError (frameStates v) = 1 - (Fintype.card d : ℝ) / Fintype.card ι ∧
      optError (frameStates v) = tradeoff (Fintype.card ι - 1) (pairSum (frameStates v)) := by
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hN0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set V : ι → Matrix d d 𝕜 := fun i => vecMulVec (v i) (star (v i)) with hV
  have hVH (i : ι) : (V i)ᴴ = V i := by simp [hV, conjTranspose_vecMulVec]
  have hVV (i : ι) : V i * V i = V i := by
    simp [hV, vecMulVec_mul_vecMulVec, hunit]
  have hVt (i : ι) : rtr (V i) = 1 := by
    simp [hV, rtr, trace_vecMulVec, dotProduct_comm (v i), hunit]
  have hcc (i j : ι) (hij : i ≠ j) : (star (v i) ⬝ᵥ v j) * (star (v j) ⬝ᵥ v i) = (c : 𝕜) := by
    have : star (v j) ⬝ᵥ v i = star (star (v i) ⬝ᵥ v j) := by
      rw [star_dotProduct]
    rw [this, RCLike.star_def, RCLike.mul_conj, ← hangle i j hij]
    push_cast; rfl
  have hVVV (i j : ι) (hij : i ≠ j) : V i * V j * V i = c • V i := by
    simp only [hV, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_mul_assoc, smul_smul, hcc i j hij]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hVVt (i j : ι) (hij : i ≠ j) : rtr (V i * V j) = c := by
    simp only [hV, vecMulVec_mul_vecMulVec, rtr, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (v i), hcc i j hij, RCLike.ofReal_re]
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set D : ℝ := (Fintype.card d : ℝ) with hDdef
  have hA : ∀ i, (frameStates v i).PosSemidef := fun i =>
    (posSemidef_of_proj (hVH i) (hVV i)).smul (by positivity)
  have h1 := sum_rtr_frameStates hunit
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hD0 : 0 < D := Nat.cast_pos.mpr (Fintype.card_pos (α := d))
  -- the angle is the Welch angle
  have hwelch : 1 + (N - 1) * c = N / D := by
    have e1 : rtr ((∑ i, V i) * ∑ i, V i) = N / D * (N / D) * D := by
      rw [htight, smul_mul_assoc, Matrix.one_mul, rtr_smul, rtr_smul, rtr_one, ← hDdef]; ring
    have e2 : rtr ((∑ i, V i) * ∑ i, V i) = ∑ i : ι, ∑ j : ι, if i = j then 1 else c := by
      rw [sum_mul]
      simp only [mul_sum, rtr_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [h, hVV, hVt]
      · exact hVVt i j h
    have e3 : ∑ i : ι, ∑ j : ι, (if i = j then (1 : ℝ) else c) = N * (1 + (N - 1) * c) := by
      have : ∀ i j : ι, (if i = j then (1 : ℝ) else c) = c + if i = j then 1 - c else 0 :=
        fun i j => by split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ,
        ite_true]
      rw [← hNdef]; ring
    have e4 := e1.symm.trans (e2.trans e3)
    have : N * (1 + (N - 1) * c) = N * (N / D) := by rw [← e4]; field_simp
    exact mul_left_cancel₀ hN0.ne' this
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  have hc0 : 0 ≤ c := by rw [← hangle i₀ j₀ hij₀]; positivity
  have hc1 : c ≤ 1 := by
    have := rtr_nonneg (posSemidef_of_proj (hVH i₀) (hVV i₀))
    have h := rtr_mul_sq_le (V i₀) (V j₀)
    rw [nsq, nsq, hVH, hVH, hVV, hVV, hVt, hVt, hVVt i₀ j₀ hij₀] at h
    nlinarith
  set y := √(1 - c) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  have hy1 : y ≤ 1 := by nlinarith
  -- the sum of the pair errors
  have hp : pairSum (frameStates v) ≤ (N - 1) / 2 * (1 - y) := by
    have h := sum_le_sum fun p (hp : p ∈ pairs ι) =>
      pairError_pure_le (w := 1 / N) (hVH p.1) (hVV p.1) (hVH p.2) (hVV p.2) (by positivity) hc1
        (hVVV _ _ (by simp [pairs] at hp; exact hp.ne))
        (hVVV _ _ (by simp [pairs] at hp; exact hp.ne')) (hVt _) (hVt _)
        (hVVt _ _ (by simp [pairs] at hp; exact hp.ne))
    refine h.trans (le_of_eq ?_)
    rw [← mul_one (1 / N * _), ← mul_sum, sum_pairs_one, ← hNdef, ← hy]
    field_simp
  -- no measurement does better
  have hlow : 1 - D / N ≤ optError (frameStates v) := by
    refine le_optError fun E hE => ?_
    have e1 : measError (frameStates v) E =
        ∑ i, rtr (frameStates v i) - ∑ i, 1 / N * rtr (V i * E i) := by
      simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [frameStates, smul_mul_assoc, rtr_smul]
    have e2 : ∑ i, rtr (V i * E i) ≤ D := by
      calc ∑ i, rtr (V i * E i) ≤ ∑ i, rtr (E i) := sum_le_sum fun i _ => by
            have := rtr_mul_nonneg (isTest_of_proj (hVH i) (hVV i)).2 (hE.posSemidef i)
            rw [sub_mul, Matrix.one_mul, rtr_sub] at this
            linarith
        _ = D := by rw [← rtr_sum, hE.sum_eq_one, rtr_one]
    rw [e1, h1, ← mul_sum]
    have : 1 / N * ∑ i, rtr (V i * E i) ≤ 1 / N * D := by gcongr
    have e3 : 1 / N * D = D / N := by ring
    linarith
  have hn : 0 < N - 1 := by linarith
  have hval : tradeoff (N - 1) ((N - 1) / 2 * (1 - y)) = 1 - D / N := by
    have e1 : 4 * ((N - 1) / 2 * (1 - y)) * (1 - (N - 1) / 2 * (1 - y) / (N - 1)) = N / D - 1 := by
      have : 4 * ((N - 1) / 2 * (1 - y)) * (1 - (N - 1) / 2 * (1 - y) / (N - 1)) =
          (N - 1) * (1 - y ^ 2) := by field_simp; ring
      rw [this, hy2, ← hwelch]; ring
    rw [tradeoff, e1, show 1 + (N / D - 1) = N / D by ring]; field_simp
  have hup := optError_le_tradeoff hι hA h1
  have hmono := tradeoff_mono hn (pairSum_nonneg hA) hp (by nlinarith)
  rw [hval] at hmono
  rw [← hNdef] at hup
  exact ⟨le_antisymm (hup.trans hmono) hlow, le_antisymm hup (hmono.trans hlow)⟩

end PairErrors
