/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairPrettyLimit

/-!
# The trace of the square root of the sum of the squares

For weighted states `A i` of total trace one put `T = √(∑ A i ^ 2)`. We prove
`1 ≤ (tr T)² (1 + u)`, where `u = 4 p (1 - p / (N - 1))` and `p` is the sum of the pair errors.
Without the factor `1 - p / (N - 1)` this is Conjecture 3.8 of Audenaert and Mosonyi.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜} {T : Matrix d d 𝕜}

/-- The square root of the sum of the squares. -/
noncomputable def rootSq (A : ι → Matrix d d 𝕜) : Matrix d d 𝕜 := CFC.sqrt (∑ i, A i * A i)

/-- The bound when `∑ A i ^ 2` is invertible. -/
lemma one_sub_sq_rtr_le (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) (hT : T.PosDef) (hTA : T * T = ∑ i, A i * A i) :
    1 - rtr T ^ 2 ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have ht : 0 < rtr T := (RCLike.pos_iff.mp hT.trace_pos).1
  have hM := isMeasurement_quadMeas hA hT hTA
  have h2 := sq_rtr_T_le hA h1 hT hTA
  have h3 := measError_nonneg hA hM
  refine scalar_step (K := rtr ((∑ i, A i) * T⁻¹ * ∑ i, A i)) hn
    (pairSum_le hA h1) (by linarith) ht ?_ (by linarith) fun a ha β => ?_
  · have := sq_rtr_le (posSemidef_sum univ fun i _ => hA i) hT
    rwa [rtr_sum, h1, one_pow] at this
  · refine (sum_bound hA h1 hT hTA ha β).trans ?_
    have : a * β ^ 2 * measError A (quadMeas A T) ≤ a * β ^ 2 * (1 - rtr T ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- **The conjecture of Audenaert and Mosonyi, with the additional factor `1 - p / (N - 1)`.** -/
theorem one_sub_sq_rtr_rootSq_le (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    1 - rtr (rootSq A) ^ 2 ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hR := tendsto_tradeoff hn (pairSum_nonneg hA) (pairSum_le hA h1)
  have h00 : noisy A 0 = A := by funext i; simp [noisy]
  have hc (i : ι) : Continuous fun x : ℝ => noisy A x i := by unfold noisy; fun_prop
  have hcS : Continuous fun x : ℝ => ∑ i, noisy A x i * noisy A x i :=
    continuous_finsetSum _ fun i _ => (hc i).mul (hc i)
  have hpos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ι) : (noisy A x i * noisy A x i).PosDef := by
    have hB := noisy_posDef hA hx.1 hx.2 i
    have h := PosDef.conjTranspose_mul_self (noisy A x i) (mulVec_injective_of_isUnit hB.isUnit)
    rwa [hB.isHermitian.eq] at h
  have hS0 : 0 ≤ ∑ i, A i * A i := (posSemidef_sum _ fun i _ => by
    have := posSemidef_conjTranspose_mul_self (A i)
    rwa [(hA i).isHermitian.eq] at this).nonneg
  have hsq : Tendsto (fun x : ℝ => rootSq (noisy A x)) (𝓝[>] 0) (𝓝 (rootSq A)) := by
    have h2 : Tendsto (fun x : ℝ => ∑ i, noisy A x i * noisy A x i) (𝓝[>] 0)
        (𝓝[{S | 0 ≤ S}] (∑ i, A i * A i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (hcS.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [h00] at this
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
        exact (posSemidef_sum _ fun i _ => (hpos hx i).posSemidef).nonneg
    exact (continuousOn_matrix_sqrt _ hS0).tendsto.comp h2
  have hL : Tendsto (fun x : ℝ => 1 - rtr (rootSq (noisy A x)) ^ 2) (𝓝[>] 0)
      (𝓝 (1 - rtr (rootSq A) ^ 2)) :=
    tendsto_const_nhds.sub (((continuous_rtr.tendsto _).comp hsq).pow 2)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hB (i : ι) := (noisy_posDef hA hx.1 hx.2 i).posSemidef
  have hS : (∑ i, noisy A x i * noisy A x i).PosDef := posDef_sum univ_nonempty fun i _ => hpos hx i
  refine (one_sub_sq_rtr_le hι hB (sum_rtr_noisy h1) (posDef_sqrt hS)
    (CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg)).trans ?_
  refine tradeoff_mono hn (pairSum_nonneg hB) (pairSum_noisy hA hx.1 hx.2) ?_
  have := pairSum_le hA h1
  nlinarith [hx.1, hx.2]

omit [LinearOrder ι] in
lemma rtr_rootSq_nonneg : 0 ≤ rtr (rootSq A) := rtr_nonneg (CFC.sqrt_nonneg _).posSemidef

/-- Conjecture 3.8 of Audenaert and Mosonyi (2014), with their quantity `Γ*` replaced by
`1 - tr √(∑ A i ^ 2)`, its value by a theorem of Tyson, which is not proved here:
`1 - tr √(∑ A i ^ 2) ≤ 1 - 1 / √(1 + 4 p)`, and the right-hand side is at most `2 p`. -/
theorem audenaert_mosonyi (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    1 - rtr (rootSq A) ≤ 1 - 1 / √(1 + 4 * pairSum A) ∧
      1 - 1 / √(1 + 4 * pairSum A) ≤ 2 * pairSum A := by
  have hp0 := pairSum_nonneg hA
  have hs : 0 < √(1 + 4 * pairSum A) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : √(1 + 4 * pairSum A) ^ 2 = 1 + 4 * pairSum A := Real.sq_sqrt (by linarith)
  constructor
  · have h := (one_sub_sq_rtr_rootSq_le hι hA h1).trans (tradeoff_le_div hι hA h1)
    have h2 : 1 / (1 + 4 * pairSum A) ≤ rtr (rootSq A) ^ 2 := by
      have : 4 * pairSum A / (1 + 4 * pairSum A) = 1 - 1 / (1 + 4 * pairSum A) := by
        field_simp; ring
      linarith
    have h3 : 1 / √(1 + 4 * pairSum A) ≤ rtr (rootSq A) := by
      refine (pow_le_pow_iff_left₀ (by positivity) rtr_rootSq_nonneg two_ne_zero).mp ?_
      rwa [div_pow, one_pow, hs2]
    linarith
  · have h4 : (1 : ℝ) ≤ √(1 + 4 * pairSum A) := Real.one_le_sqrt.mpr (by linarith)
    have h5 : pairSum A = (√(1 + 4 * pairSum A) ^ 2 - 1) / 4 := by rw [hs2]; ring
    set s := √(1 + 4 * pairSum A)
    rw [h5, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h4), mul_nonneg hs.le
      (mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h4))]

end PairErrors
