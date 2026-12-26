/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairFrame
import PairRoot

/-!
# The pretty good measurement when the sum of the states is singular

Noise on the kernel of `∑ A i` makes the sum invertible. We apply the bound for invertible sums and
let the noise tend to zero.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [LinearOrder ι] [DecidableEq d] in
/-- A matrix that the sum annihilates is annihilated by every term. -/
lemma mul_eq_zero_of_sum {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) {K : Matrix d d 𝕜}
    (h : (∑ i, A i) * K = 0) (i : ι) : A i * K = 0 := by
  classical
  refine mul_eq_zero_of_star_left_conjugate_eq_zero (hA i).nonneg ?_
  refine (sum_eq_zero_iff_of_nonneg fun j _ => star_left_conjugate_nonneg (hA j).nonneg K).mp ?_ i
    (mem_univ i)
  rw [← sum_mul, ← mul_sum, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- The limit `x → 0`. -/
lemma limit_step {n p k N e : ℝ} (hn : 0 < n) (hp0 : 0 ≤ p) (hpn : p ≤ n / 2)
    (key : ∀ x : ℝ, 0 < x → e / (1 + x * N * k) ≤
      tradeoff n ((p + x * k * (N * n / 2)) / (1 + x * N * k))) : e ≤ tradeoff n p := by
  have hu : 0 ≤ 4 * p * (1 - p / n) :=
    mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one hn]; linarith)
  have c1 : Continuous fun x : ℝ => 1 + x * N * k := by fun_prop
  have c2 : Continuous fun x : ℝ => p + x * k * (N * n / 2) := by fun_prop
  have hf : Continuous fun q : ℝ => 4 * q * (1 - q / n) := by fun_prop
  have t1 : Tendsto (fun x : ℝ => 1 + x * N * k) (𝓝[>] 0) (𝓝 1) := by
    have := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [zero_mul, add_zero] using this
  have t2 : Tendsto (fun x : ℝ => p + x * k * (N * n / 2)) (𝓝[>] 0) (𝓝 p) := by
    have := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [zero_mul, add_zero] using this
  have t3 : Tendsto (tradeoff n) (𝓝 p) (𝓝 (tradeoff n p)) :=
    (hf.tendsto p).div ((hf.tendsto p).const_add 1) (by linarith)
  have t4 := t3.comp (by simpa only [div_one] using t2.div t1 one_ne_zero)
  have t5 : Tendsto (fun x : ℝ => e / (1 + x * N * k)) (𝓝[>] 0) (𝓝 e) := by
    have h := (tendsto_const_nhds (x := e)).div t1 one_ne_zero
    rw [div_one] at h
    exact h
  refine le_of_tendsto_of_tendsto t5 t4 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using key x hx

/-- **The pretty good measurement in general.** Let `S = ∑ A i` and let `R` be the inverse square
root of `S` on the support of `S`: `R` is positive semidefinite, `P = R S R` satisfies `P * P = P`,
`P * S = S` and `P * R = R`. Then the error `1 - ∑ tr (A i R A i R)` satisfies the bound. -/
theorem measError_le_tradeoff_of_inverse_sqrt (hι : 2 ≤ Fintype.card ι) {A : ι → Matrix d d 𝕜}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) {R P : Matrix d d 𝕜}
    (hR : R.PosSemidef) (hP : R * (∑ i, A i) * R = P)
    (hPS : P * (∑ i, A i) = ∑ i, A i) (hPR : P * R = R) :
    measError A (fun i => R * A i * R) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  have hPP : P * P = P := by
    nth_rw 2 [← hP]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPR, hP]
  set S := ∑ i, A i with hS
  have hS0 : S.PosSemidef := posSemidef_sum _ fun i _ => hA i
  have hRH := hR.isHermitian.eq
  have hSH := hS0.isHermitian.eq
  have hPH : Pᴴ = P := by
    rw [← hP]; simp only [conjTranspose_mul, hRH, hSH, Matrix.mul_assoc]
  have hSP : S * P = S := by
    have := congrArg conjTranspose hPS
    rwa [conjTranspose_mul, hPH, hSH] at this
  have hRP : R * P = R := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hPH, hRH] at this
  set K := 1 - P with hK
  have hKH : Kᴴ = K := by simp [hK, hPH]
  have hKK : K * K = K := by rw [hK, sub_mul, mul_sub, mul_sub, hPP]; simp
  have hK0 : K.PosSemidef := posSemidef_of_proj hKH hKK
  have hSK : S * K = 0 := by rw [hK, mul_sub, hSP, Matrix.mul_one, sub_self]
  have hKS : K * S = 0 := by rw [hK, sub_mul, hPS, Matrix.one_mul, sub_self]
  have hRK : R * K = 0 := by rw [hK, mul_sub, hRP, Matrix.mul_one, sub_self]
  have hKR : K * R = 0 := by rw [hK, sub_mul, hPR, Matrix.one_mul, sub_self]
  have hAK (i : ι) : A i * K = 0 := mul_eq_zero_of_sum hA hSK i
  have hKA (i : ι) : K * A i = 0 := by
    have := congrArg conjTranspose (hAK i)
    rwa [conjTranspose_mul, hKH, (hA i).isHermitian.eq, conjTranspose_zero] at this
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hι
  have hN0 : 0 < N := by linarith
  have hn : 0 < N - 1 := by linarith
  set k := rtr K with hk
  have hk0 : 0 ≤ k := rtr_nonneg hK0
  have hp0 := pairSum_nonneg hA
  have hpn := pairSum_le hA h1
  rw [← hN] at hpn
  set e := measError A (fun i => R * A i * R) with he
  -- the family with noise on the kernel of `S`
  have key : ∀ x : ℝ, 0 < x → e / (1 + x * N * k) ≤
      tradeoff (N - 1) ((pairSum A + x * k * (N * (N - 1) / 2)) / (1 + x * N * k)) := by
    intro x hx
    set c := 1 + x * N * k with hc
    have hc0 : 0 < c := by positivity
    let B : ι → Matrix d d 𝕜 := fun i => c⁻¹ • (A i + x • K)
    have hB : ∀ i, (B i).PosSemidef := fun i =>
      ((hA i).add (hK0.smul hx.le)).smul (inv_nonneg.mpr hc0.le)
    have hB1 : ∑ i, rtr (B i) = 1 := by
      simp only [B, rtr_smul, rtr_add, ← mul_sum, sum_add_distrib, h1, sum_const, card_univ,
        nsmul_eq_mul, ← hN, ← hk]
      rw [show 1 + x * (N * k) = c by rw [hc]; ring, inv_mul_cancel₀ hc0.ne']
    have hBS : ∑ i, B i = c⁻¹ • (S + (x * N) • K) := by
      simp only [B, ← smul_sum, sum_add_distrib, sum_const, card_univ, ← hS]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hN]
    -- its inverse square root
    set y := (√(N * x))⁻¹ with hy
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y * y * (N * x) = 1 := by
      have h2 : √(N * x) * √(N * x) = N * x := Real.mul_self_sqrt (by positivity)
      have h3 : √(N * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [← h2, hy]; field_simp
    set W := √c • (R + y • K) with hW
    have hW0 : W.PosSemidef := (hR.add (hK0.smul hy0)).smul (Real.sqrt_nonneg _)
    have hcc : √c * √c = c := Real.mul_self_sqrt hc0.le
    have hc1 : √c * (c⁻¹ * √c) = 1 := by
      rw [mul_comm c⁻¹, ← mul_assoc, hcc, mul_inv_cancel₀ hc0.ne']
    have hWSW : W * (∑ i, B i) * W = 1 := by
      have e1 : (R + y • K) * (S + (x * N) • K) * (R + y • K) = P + (y * y * (N * x)) • K := by
        simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, hP, hRK, hKS,
          hKR, hKK, Matrix.mul_assoc, hSK, smul_zero, Matrix.mul_zero, add_zero, zero_add, smul_smul]
        congr 2; ring
      rw [hW, hBS]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [e1, hy2, one_smul, hK, add_sub_cancel]
      rw [hc1, one_smul]
    have hWu : IsUnit W.det := (isUnit_iff_isUnit_det W).mp
      (IsUnit.of_mul_eq_one_right (W * ∑ i, B i) hWSW)
    have hSu : IsUnit (∑ i, B i) := by
      have h2 : W * ((∑ i, B i) * W) = 1 := by rw [← Matrix.mul_assoc, hWSW]
      have h3 : (∑ i, B i) * W * W = 1 := mul_eq_one_comm.mp h2
      exact IsUnit.of_mul_eq_one (W * W) (by rw [← Matrix.mul_assoc, h3])
    have hBS0 : (∑ i, B i).PosSemidef := posSemidef_sum _ fun i _ => hB i
    have hBpd : (∑ i, B i).PosDef := hBS0.posDef_iff_isUnit.mpr hSu
    have hWi : W⁻¹ * W⁻¹ = ∑ i, B i := by
      calc W⁻¹ * W⁻¹ = W⁻¹ * (W * (∑ i, B i) * W) * W⁻¹ := by rw [hWSW, Matrix.mul_one]
        _ = (W⁻¹ * W) * (∑ i, B i) * (W * W⁻¹) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [nonsing_inv_mul W hWu, mul_nonsing_inv W hWu, Matrix.one_mul, Matrix.mul_one]
    have hsq : (CFC.sqrt (∑ i, B i))⁻¹ = W := by
      rw [CFC.sqrt_unique hWi hW0.inv.nonneg, nonsing_inv_nonsing_inv W hWu]
    have hpgm (i : ι) : pgm B i = R * A i * R + N⁻¹ • K := by
      have e1 : (R + y • K) * (A i + x • K) * (R + y • K) = R * A i * R + (y * y * x) • K := by
        simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, hRK, hKA,
          hKR, hKK, Matrix.mul_assoc, hAK, smul_zero, Matrix.mul_zero, add_zero, zero_add, smul_smul]
        congr 2; ring
      have e2 : y * y * x = N⁻¹ := by field_simp; linarith
      rw [pgm, hsq, hW]
      simp only [B, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [e1, e2, hc1, one_smul]
    have herr : e / c ≤ measError B (pgm B) := by
      have e1 (i : ι) : rtr (B i * (1 - pgm B i)) =
          c⁻¹ * rtr (A i * (1 - R * A i * R)) + c⁻¹ * (x * (1 - N⁻¹) * k) := by
        have e2 : (A i + x • K) * (1 - (R * A i * R + N⁻¹ • K)) =
            A i * (1 - R * A i * R) + (x * (1 - N⁻¹)) • K := by
          have e3 : K * (R * A i * R) = 0 := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hKR, Matrix.zero_mul]
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, smul_mul_assoc,
            mul_smul_comm, e3, hAK, hKK, Matrix.mul_one, smul_zero]
          module
        rw [hpgm]
        simp only [B, smul_mul_assoc, rtr_smul]
        rw [e2, rtr_add, rtr_smul, ← hk]; ring
      have e4 : 0 ≤ c⁻¹ * (x * (1 - N⁻¹) * k) := by
        have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hx.le (by linarith)) hk0)
      have : e / c = ∑ i, c⁻¹ * rtr (A i * (1 - R * A i * R)) := by
        rw [← mul_sum, he, measError]; ring
      rw [this, measError]
      exact sum_le_sum fun i _ => by rw [e1]; linarith
    have hpair : pairSum B ≤ (pairSum A + x * k * (N * (N - 1) / 2)) / c := by
      have h2 : ∀ q ∈ pairs ι, pairError (B q.1) (B q.2) ≤
          c⁻¹ * pairError (A q.1) (A q.2) + c⁻¹ * (x * k) * 1 := by
        intro q _
        have h3 : c * pairError (B q.1) (B q.2) - x * k ≤ pairError (A q.1) (A q.2) := by
          refine le_pairError fun M hM => ?_
          have h4 := mul_le_mul_of_nonneg_left (pairError_le (hB q.1) (hB q.2) hM) hc0.le
          have h5 : c * testError (B q.1) (B q.2) M = testError (A q.1) (A q.2) M + x * k := by
            simp only [testError, B, smul_mul_assoc, rtr_smul, sub_sub_cancel, Matrix.add_mul,
              rtr_add, Matrix.mul_sub, Matrix.mul_one, rtr_sub, ← hk]
            field_simp; ring
          linarith
        have h6 : pairError (B q.1) (B q.2) = c⁻¹ * (c * pairError (B q.1) (B q.2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
        rw [h6, mul_one, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc0.le)
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pairs_one, ← hN, pairSum]
      field_simp
    refine herr.trans ((pgm_le_tradeoff hι hB hB1 hBpd).trans ?_)
    refine tradeoff_mono hn (pairSum_nonneg hB) hpair ?_
    rw [div_le_iff₀ hc0, hc]
    nlinarith
  exact limit_step hn hp0 hpn key

/-- `S^(-1/2)`, the inverse taken on the support of `S`: the function `1 / √x`, zero at `0`. -/
noncomputable def invSqrt (S : Matrix d d 𝕜) : Matrix d d 𝕜 := cfc (fun x : ℝ => (√x)⁻¹) S

/-- `invSqrt S` is the inverse square root of `S` on the support of `S`. -/
lemma invSqrt_spec {S : Matrix d d 𝕜} (hS : S.PosSemidef) :
    (invSqrt S).PosSemidef ∧ ∃ P : Matrix d d 𝕜,
      invSqrt S * S * invSqrt S = P ∧ P * P = P ∧ P * S = S ∧ P * invSqrt S = invSqrt S := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ S) :=
    (Matrix.finite_real_spectrum (A := S)).continuousOn _
  have hpos : ∀ x ∈ spectrum ℝ S, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hS.nonneg hx
  let f : ℝ → ℝ := fun x => (√x)⁻¹
  let g : ℝ → ℝ := fun x => if x = 0 then 0 else 1
  have e1 : cfc f S * S * cfc f S = cfc g S := by
    nth_rw 2 [← cfc_id ℝ S hsa]
    rw [← cfc_mul f id S (hc _) (hc _), ← cfc_mul _ f S (hc _) (hc _)]
    refine cfc_congr fun x hx => ?_
    rcases (hpos x hx).eq_or_lt with h | h
    · simp [f, g, ← h]
    · have h2 : √x * √x = x := Real.mul_self_sqrt h.le
      have h3 : √x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      simp only [f, g, id, h.ne', ite_false]
      field_simp
      linarith
  refine ⟨?_, cfc g S, e1, ?_, ?_, ?_⟩
  · exact (cfc_nonneg fun x _ => by positivity : 0 ≤ cfc f S).posSemidef
  · rw [← cfc_mul g g S (hc _) (hc _)]
    congr 1; funext x; simp only [g]; split_ifs <;> simp
  · nth_rw 2 3 [← cfc_id ℝ S hsa]
    rw [← cfc_mul g id S (hc _) (hc _)]
    congr 1; funext x; simp only [g, id]; split_ifs with h <;> simp [h]
  · change cfc g S * cfc f S = cfc f S
    rw [← cfc_mul g f S (hc _) (hc _)]
    congr 1; funext x; simp only [g, f]; split_ifs with h <;> simp [h]

/-- The pretty good measurement `S^(-1/2) A i S^(-1/2)`, `S = ∑ A i`, with the inverse taken on the
support of `S`. If `S` is singular the operators sum to the projection on the support. -/
noncomputable def prettyGood (A : ι → Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  invSqrt (∑ j, A j) * A i * invSqrt (∑ j, A j)

/-- **Main theorem for the pretty good measurement**, without a condition on `∑ A i`. -/
theorem prettyGood_le_tradeoff (hι : 2 ≤ Fintype.card ι) {A : ι → Matrix d d 𝕜}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    measError A (prettyGood A) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  obtain ⟨hR, P, hP, -, hPS, hPR⟩ := invSqrt_spec (posSemidef_sum univ fun i _ => hA i)
  exact measError_le_tradeoff_of_inverse_sqrt hι hA h1 hR hP hPS hPR

/-- The pretty good measurement satisfies the bound with the constant of the regular simplex if its
error is at least `1 / N`. -/
theorem prettyGood_le_simplexConst (hι : 2 ≤ Fintype.card ι) {A : ι → Matrix d d 𝕜}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1)
    (he : 1 / (Fintype.card ι : ℝ) ≤ measError A (prettyGood A)) :
    measError A (prettyGood A) ≤ simplexConst (Fintype.card ι) * pairSum A :=
  scalar_simplex (by exact_mod_cast hι) (pairSum_nonneg hA) (pairSum_le hA h1) he
    (prettyGood_le_tradeoff hι hA h1)

end PairErrors
