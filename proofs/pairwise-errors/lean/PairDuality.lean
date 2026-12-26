/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBound

/-!
# Optimal measurements and the dual matrix

The set of measurements is compact, so the least error is attained. An optimal measurement gives a
matrix `H` above every `A i` whose trace is one minus the least error (Yuen, Kennedy and Lax).
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

omit [Fintype ι] in
omit [DecidableEq d] in
lemma norm_entry_sq_le (X : Matrix d d 𝕜) (a b : d) : ‖X a b‖ ^ 2 ≤ nsq X := by
  have h : nsq X = ∑ j, ∑ i, ‖X i j‖ ^ 2 := by
    simp only [nsq, rtr, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum,
      RCLike.star_def, RCLike.conj_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    norm_cast
  rw [h]
  exact (single_le_sum (f := fun i => ‖X i b‖ ^ 2) (fun i _ => by positivity) (mem_univ a)).trans
    (single_le_sum (f := fun j => ∑ i, ‖X i j‖ ^ 2) (fun j _ => by positivity) (mem_univ b))

lemma isCompact_measurements : IsCompact {E : ι → Matrix d d 𝕜 | IsMeasurement E} := by
  have hc : IsCompact {E : ι → Matrix d d 𝕜 |
      ∀ i a b, E i a b ∈ Metric.closedBall (0 : 𝕜) (Fintype.card d + 1)} := by
    have := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : d => isCompact_univ_pi
      fun _ : d => isCompact_closedBall (0 : 𝕜) (Fintype.card d + 1)
    have h : {E : ι → Matrix d d 𝕜 |
        ∀ i a b, E i a b ∈ Metric.closedBall (0 : 𝕜) (Fintype.card d + 1)} =
        (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : d => Set.univ.pi fun _ : d =>
          Metric.closedBall (0 : 𝕜) (Fintype.card d + 1) : Set (ι → d → d → 𝕜)) := by
      exact Set.ext fun E => ⟨fun h i _ a _ b _ => h i a b,
        fun h i a b => h i trivial a trivial b trivial⟩
    rw [h]; exact this
  refine hc.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {E : ι → Matrix d d 𝕜 | ∀ i, (E i).PosSemidef} := by
      have : {E : ι → Matrix d d 𝕜 | ∀ i, (E i).PosSemidef} =
          ⋂ i, (fun E : ι → Matrix d d 𝕜 => E i) ⁻¹' {M | M.PosSemidef} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_setOfPred_posSemidef.preimage (continuous_apply i)
    have h2 : IsClosed {E : ι → Matrix d d 𝕜 | ∑ i, E i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have : {E : ι → Matrix d d 𝕜 | IsMeasurement E} =
        {E | ∀ i, (E i).PosSemidef} ∩ {E | ∑ i, E i = 1} := by
      ext E; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [this]; exact h1.inter h2
  · intro E hE i a b
    rw [mem_closedBall_zero_iff]
    have h1 := norm_entry_sq_le (E i) a b
    have h2 : nsq (E i) ≤ rtr (E i) := by
      have := rtr_mul_nonneg (hE.posSemidef i) (hE.one_sub i)
      rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at this
      rw [nsq, (hE.posSemidef i).isHermitian.eq]; linarith
    have h3 : rtr (E i) ≤ Fintype.card d := by
      have := rtr_nonneg (hE.one_sub i)
      rw [rtr_sub, rtr_one] at this; linarith
    have h4 : (0 : ℝ) ≤ Fintype.card d := by positivity
    nlinarith [norm_nonneg (E i a b)]

omit [Fintype ι] in
omit [DecidableEq d] in
lemma isTest_of_proj' {P : Matrix d d 𝕜} (hP : Pᴴ = P) (hPP : P * P = P) : P.PosSemidef := by
  have := posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at this

/-- There is an optimal measurement. -/
lemma exists_optimal [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) :
    ∃ E : ι → Matrix d d 𝕜, IsMeasurement E ∧ measError A E = optError A := by
  classical
  have hcont : Continuous fun E : ι → Matrix d d 𝕜 => measError A E := by
    unfold measError
    refine continuous_finsetSum _ fun i _ => ?_
    exact (RCLike.continuous_re.comp continuous_id.matrix_trace).comp
      (continuous_const.mul (continuous_const.sub (continuous_apply i)))
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨E, hE, hmin⟩ := isCompact_measurements.exists_isMinOn
    ⟨_, isMeasurement_single (𝕜 := 𝕜) (d := d) (Classical.arbitrary ι)⟩ hcont.continuousOn
  exact ⟨E, hE, le_antisymm (le_optError fun F hF => hmin hF) (optError_le hA hE)⟩

/-- Duality: an operator above all weighted states whose trace is the best success probability. -/
theorem exists_dual [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) :
    ∃ H : Matrix d d 𝕜, (∀ i, (H - A i).PosSemidef) ∧ rtr H = ∑ i, rtr (A i) - optError A := by
  classical
  obtain ⟨E, hE, hopt⟩ := exists_optimal hA
  set H₀ := ∑ i, A i * E i with hH₀
  have hH₀t : H₀ᴴ = ∑ i, E i * A i := by
    rw [hH₀, conjTranspose_sum]
    exact sum_congr rfl fun i _ => by
      rw [conjTranspose_mul, (hA i).isHermitian.eq, (hE.posSemidef i).isHermitian.eq]
  have hsucc (F : ι → Matrix d d 𝕜) : measError A F = ∑ i, rtr (A i) - ∑ i, rtr (A i * F i) := by
    simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib]
  refine ⟨(1 / 2 : ℝ) • (H₀ + H₀ᴴ), fun j => ?_, ?_⟩
  swap
  · rw [rtr_smul, rtr_add, rtr_conjTranspose, ← hopt, hsucc, hH₀, rtr_sum]; ring
  have hherm : ((1 / 2 : ℝ) • (H₀ + H₀ᴴ) - A j).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose, (hA j).isHermitian.eq, star_trivial, add_comm]
  -- the variation along a projection
  have key : ∀ K : Matrix d d 𝕜, Kᴴ = K → K * K = K →
      0 ≤ rtr (((1 / 2 : ℝ) • (H₀ + H₀ᴴ) - A j) * K) := by
    intro K hK hKK
    have hKp := (isTest_of_proj' hK hKK)
    by_contra hneg
    rw [not_le] at hneg
    set δ := rtr (((1 / 2 : ℝ) • (H₀ + H₀ᴴ) - A j) * K) with hδ
    set c := ∑ i, rtr (A i * (K * E i * K)) - rtr (A j * K) with hc
    -- the varied measurement
    have hvar : ∀ x : ℝ, 0 < x → x < 1 → 2 * (-δ) + x * c ≤ 0 := by
      intro x h0 h1
      let F : ι → Matrix d d 𝕜 := fun i =>
        (1 - x • K) * E i * (1 - x • K) + if i = j then (2 * x - x ^ 2) • K else 0
      have hF : IsMeasurement F := by
        refine ⟨fun i => PosSemidef.add ?_ ?_, ?_⟩
        · have := (hE.posSemidef i).conjTranspose_mul_mul_same (1 - x • K)
          rwa [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, hK] at this
        · split_ifs
          · exact hKp.smul (by nlinarith)
          · exact PosSemidef.zero
        · simp only [F, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
          rw [← Finset.sum_mul, ← Finset.mul_sum, hE.sum_eq_one]
          simp only [Matrix.mul_one, sub_mul, mul_sub, Matrix.one_mul, smul_mul_assoc,
            mul_smul_comm, hKK]
          module
      have h2 := optError_le hA hF
      rw [← hopt, hsucc, hsucc] at h2
      have h3 : ∑ i, rtr (A i * F i) = ∑ i, rtr (A i * E i) - x * (2 * rtr (A j * K) + 2 * δ)
          + x ^ 2 * ∑ i, rtr (A i * (K * E i * K)) + (2 * x - x ^ 2) * rtr (A j * K) := by
        have e1 : ∀ i, rtr (A i * F i) = rtr (A i * E i)
            - x * (rtr (E i * A i * K) + rtr (A i * E i * K)) + x ^ 2 * rtr (A i * (K * E i * K))
            + if i = j then (2 * x - x ^ 2) * rtr (A j * K) else 0 := by
          intro i
          have : A i * ((1 - x • K) * E i * (1 - x • K)) = A i * E i
              - x • (A i * K * E i + A i * E i * K) + x ^ 2 • (A i * (K * E i * K)) := by
            simp only [Matrix.mul_one, sub_mul, mul_sub, Matrix.one_mul, smul_mul_assoc,
              mul_smul_comm, Matrix.mul_assoc]
            module
          simp only [F, Matrix.mul_add, rtr_add, this, rtr_sub, rtr_smul]
          have e2 : rtr (A i * K * E i) = rtr (E i * A i * K) := by
            rw [rtr_mul_comm, Matrix.mul_assoc]
          rw [e2]
          split_ifs with h
          · subst h; simp
          · simp
        simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
        have e3 : ∑ i, rtr (E i * A i * K) + ∑ i, rtr (A i * E i * K) =
            2 * rtr (A j * K) + 2 * δ := by
          rw [← rtr_sum, ← rtr_sum, ← sum_mul, ← sum_mul, ← hH₀t, ← hH₀, hδ, sub_mul, rtr_sub,
            smul_mul_assoc, rtr_smul, add_mul, rtr_add]
          ring
        rw [e3]
      rw [h3] at h2
      have : x * (2 * (-δ) + x * c) ≤ 0 := by rw [hc]; nlinarith
      exact nonpos_of_mul_nonpos_right this h0
    rcases le_or_gt 0 c with hc0 | hc0
    · have := hvar (1 / 2) (by norm_num) (by norm_num); nlinarith
    · have h1 : 0 < -δ := by linarith
      have h2 : 0 < -c := by linarith
      have hx : 0 < min (1 / 2) (-δ / -c) := lt_min (by norm_num) (div_pos h1 h2)
      have := hvar _ hx (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      have h3 : min (1 / 2) (-δ / -c) * -c ≤ -δ := by
        calc _ ≤ -δ / -c * -c := by gcongr; exact min_le_right _ _
          _ = -δ := div_mul_cancel₀ _ h2.ne'
      nlinarith
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  refine RCLike.nonneg_iff.mpr ⟨?_, hherm.im_star_dotProduct_mulVec_self x⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
  obtain ⟨hs, hsi⟩ := RCLike.pos_iff.mp hpos
  set s := RCLike.re (star x ⬝ᵥ x) with hsdef
  have hsc : star x ⬝ᵥ x = (s : 𝕜) := RCLike.ext (by simp [hsdef]) (by simp [hsi])
  have h := key ((1 / s) • vecMulVec x (star x)) (by simp [conjTranspose_vecMulVec]) (by
    rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, hsc, vecMulVec_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, smul_smul]
    congr 1; field_simp)
  rw [mul_smul_comm, rtr_smul, mul_vecMulVec, rtr, trace_vecMulVec, dotProduct_comm] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end PairErrors
