/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairPretty

/-!
# The pretty good measurement, by continuity

The bound holds when `∑ A i` is positive definite, for every positive semidefinite `A i`.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] [LinearOrder ι] in
lemma continuousOn_matrix_sqrt :
    ContinuousOn (CFC.sqrt : Matrix d d 𝕜 → Matrix d d 𝕜) {S | 0 ≤ S} := by
  let : NormedAlgebra ℝ (Matrix d d 𝕜) :=
    { (inferInstance : Algebra ℝ (Matrix d d 𝕜)) with
      norm_smul_le := fun r M => by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact (norm_smul_le _ _).trans (by simp) }
  exact CFC.continuousOn_sqrt

omit [Fintype ι] [LinearOrder ι] in
omit [DecidableEq d] in
lemma continuous_rtr : Continuous (rtr : Matrix d d 𝕜 → ℝ) :=
  RCLike.continuous_re.comp continuous_id.matrix_trace

lemma pairSum_noisy [Nonempty ι] [Nonempty d] (hA : ∀ i, (A i).PosSemidef) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) :
    pairSum (noisy A x) ≤ (1 - x) * pairSum A + x * ((Fintype.card ι : ℝ) - 1) / 2 := by
  have h := sum_le_sum fun p (_ : p ∈ pairs ι) => pairError_noisy hA h0 h1 p.1 p.2
  rw [sum_add_distrib, ← mul_sum] at h
  have : ∑ _p ∈ pairs ι, x / (Fintype.card ι : ℝ) = x * ((Fintype.card ι : ℝ) - 1) / 2 := by
    rw [← mul_one (x / _), ← mul_sum, sum_pairs_one]
    field_simp
  rw [this] at h
  exact h

/-- **Main theorem for the pretty good measurement.** The same bound holds for the error of the
pretty good measurement, if `∑ A i` is positive definite. -/
theorem pgm_le_tradeoff (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) (hS : (∑ i, A i).PosDef) :
    measError A (pgm A) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hR := tendsto_tradeoff hn (pairSum_nonneg hA) (pairSum_le hA h1)
  have h00 : noisy A 0 = A := by funext i; simp [noisy]
  have hc (i : ι) : Continuous fun x : ℝ => noisy A x i := by unfold noisy; fun_prop
  have hcS : Continuous fun x : ℝ => ∑ i, noisy A x i := continuous_finsetSum _ fun i _ => hc i
  have hsq : Tendsto (fun x : ℝ => CFC.sqrt (∑ i, noisy A x i)) (𝓝[>] 0)
      (𝓝 (CFC.sqrt (∑ i, A i))) := by
    have h2 : Tendsto (fun x : ℝ => ∑ i, noisy A x i) (𝓝[>] 0) (𝓝[{S | 0 ≤ S}] (∑ i, A i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (hcS.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [h00] at this
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
        exact (posSemidef_sum _ fun i _ => (noisy_posDef hA hx.1 hx.2 i).posSemidef).nonneg
    exact (continuousOn_matrix_sqrt _ hS.posSemidef.nonneg).tendsto.comp h2
  have hinv : Tendsto (fun x : ℝ => (CFC.sqrt (∑ i, noisy A x i))⁻¹) (𝓝[>] 0)
      (𝓝 (CFC.sqrt (∑ i, A i))⁻¹) := by
    have hdet : (CFC.sqrt (∑ i, A i)).det ≠ 0 :=
      ((isUnit_iff_isUnit_det _).mp (posDef_sqrt hS).isUnit).ne_zero
    refine (continuousAt_matrix_inv _ ?_).tendsto.comp hsq
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hL : Tendsto (fun x : ℝ => measError (noisy A x) (pgm (noisy A x))) (𝓝[>] 0)
      (𝓝 (measError A (pgm A))) := by
    unfold measError pgm
    refine tendsto_finsetSum _ fun i _ => (continuous_rtr.tendsto _).comp ?_
    have hci : Tendsto (fun x : ℝ => noisy A x i) (𝓝[>] 0) (𝓝 (A i)) := by
      have := ((hc i).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h00] at this
    exact hci.mul (tendsto_const_nhds.sub ((hinv.mul hci).mul hinv))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  refine (pgm_bound_posDef hι (noisy_posDef hA hx.1 hx.2) (sum_rtr_noisy h1)).trans ?_
  refine tradeoff_mono hn (pairSum_nonneg fun i => (noisy_posDef hA hx.1 hx.2 i).posSemidef)
    (pairSum_noisy hA hx.1 hx.2) ?_
  have := pairSum_le hA h1
  nlinarith [hx.1, hx.2]

/-- The pretty good measurement satisfies the bound with the constant of the regular simplex if its
error is at least `1 / N`. -/
theorem pgm_le_simplexConst (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) (hS : (∑ i, A i).PosDef)
    (he : 1 / (Fintype.card ι : ℝ) ≤ measError A (pgm A)) :
    measError A (pgm A) ≤ simplexConst (Fintype.card ι) * pairSum A :=
  scalar_simplex (by exact_mod_cast hι) (pairSum_nonneg hA) (pairSum_le hA h1) he
    (pgm_le_tradeoff hι hA h1 hS)

end PairErrors
