-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZDuality
import Rigidity.CZProjection

/-!
# Calderón–Zygmund: the `L^p` estimate for the Helmholtz projection, `1 < p < ∞`

`lpGood_all`: for `P` with `IsHelmholtz P`, `1 < p < ∞` and `f ∈ L²(ℝⁿ;ℝⁿ)`,
`‖ |Pf|₁ ‖_p ≤ czConst n p · ‖ |f|₁ ‖_p` (`|v|₁ = ∑ᵢ |vᵢ|`; the right-hand side may be infinite).
`helm_Lp` states it for the Helmholtz projection `helm` of `CZProjection`: `helm f` is curl-free,
`div(helm f − f) = 0`, and it satisfies the estimate.

Cases: `p < 2` is `lpGood_of_memLp` (if `f ∉ L^p` the bound is trivial), `p = 2` is the `L²` bound,
`p > 2` is `lpGood_of_gt_two` (duality).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

/-- The constant of the `L^p` estimate. -/
def czConst (n : ℕ) (p : ℝ) : ℝ :=
  if p < 2 then lpConst n p else if p = 2 then n else n * lpConst n (Real.conjExponent p)

lemma lpConst_pos [NeZero n] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) : 0 < lpConst n p := by
  unfold lpConst interpConst
  have := weakConst_nonneg n
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have : 0 < p - 1 := by linarith
  have : 0 < 2 - p := by linarith
  refine Real.rpow_pos_of_pos ?_ _
  have : 0 < (n : ℝ) / (2 - p) := by positivity
  have : 0 ≤ weakConst n / (p - 1) := by positivity
  have : (0 : ℝ) < 3 ^ p := by positivity
  positivity

/-- **The `L^p` estimate, `1 < p < ∞`**, for every `f ∈ L²`. -/
theorem lpGood_all [NeZero n] {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}
    (hP : IsHelmholtz P) {p : ℝ} (hp : 1 < p) {f : Fin n → E n → ℝ} (hf : IsL2 f) :
    LpGood P p (czConst n p) f := by
  unfold czConst
  split_ifs with h2 h2'
  · -- `p < 2`
    by_cases hfp : ∀ i, MemLp (f i) (ENNReal.ofReal p)
    · exact lpGood_of_memLp hP hp h2 hf hfp
    · push Not at hfp
      obtain ⟨i, hi⟩ := hfp
      have hinf : eLpNorm (nrm1 f) (ENNReal.ofReal p) volume = ⊤ := by
        by_contra hne
        have hp1 : 1 ≤ ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hp.le
        apply hi
        rw [memLp_iff, inhmgELpNorm_eq_eLpNorm hp1]
        refine lt_of_le_of_lt (eLpNorm_mono_real
          (hf i).aestronglyMeasurable fun x => ?_) (lt_top_iff_ne_top.2 hne)
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j => |f j x|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
      unfold LpGood
      rw [hinf, ENNReal.mul_top (by simpa using lpConst_pos (n := n) hp h2)]
      exact le_top
  · -- `p = 2`
    subst h2'
    unfold LpGood
    have hPf := hP.memLp f hf
    have hm1 := aestronglyMeasurable_nrm1 fun i => (hPf i).aestronglyMeasurable
    have hm2 := aestronglyMeasurable_nrm1 fun i => (hf i).aestronglyMeasurable
    have h1 : eLpNorm (nrm1 (P f)) (ENNReal.ofReal 2) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal n * eLpNorm (nrm1 f) (ENNReal.ofReal 2) volume ^ (2 : ℝ) := by
      rw [← lintegral_ofReal_rpow_eq hm1 (nrm1_nonneg _) two_pos,
        ← lintegral_ofReal_rpow_eq hm2 (nrm1_nonneg _) two_pos,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint1 : Integrable fun x => n * ∑ i, P f i x ^ 2 :=
        (integrable_finsetSum _ fun i _ => (hPf i).integrable_sq).const_mul _
      have hint2 : Integrable fun x => n * ∑ i, f i x ^ 2 :=
        (integrable_finsetSum _ fun i _ => (hf i).integrable_sq).const_mul _
      calc ∫⁻ x, ENNReal.ofReal (nrm1 (P f) x ^ (2 : ℝ))
          ≤ ∫⁻ x, ENNReal.ofReal (n * ∑ i, P f i x ^ 2) := lintegral_mono fun x => by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_two]
            exact sq_nrm1_le _ x
        _ = ENNReal.ofReal (∫ x, n * ∑ i, P f i x ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal hint1
              (Eventually.of_forall fun x => by positivity)).symm
        _ ≤ ENNReal.ofReal (∫ x, n * ∑ i, f i x ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hP.norm_le f hf) (Nat.cast_nonneg n)
        _ = ∫⁻ x, ENNReal.ofReal (n * ∑ i, f i x ^ 2) :=
            ofReal_integral_eq_lintegral_ofReal hint2
              (Eventually.of_forall fun x => by positivity)
        _ ≤ ∫⁻ x, ENNReal.ofReal n * ENNReal.ofReal (nrm1 f x ^ (2 : ℝ)) :=
            lintegral_mono fun x => by
              rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
              rw [Real.rpow_two]
              unfold nrm1
              simp_rw [← sq_abs (f _ x)]
              exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    have h2 := le_of_rpow_le (Nat.cast_nonneg n) two_pos h1
    refine h2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
    calc (n : ℝ) ^ (1 / (2 : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = n := Real.rpow_one _
  · -- `p > 2`
    exact lpGood_of_gt_two hP (by push Not at h2; exact lt_of_le_of_ne h2 (Ne.symm h2')) hf

/-- **The Helmholtz projection on `L^p`.** For `f ∈ L²(ℝⁿ;ℝⁿ)` and `1 < p < ∞`, `G = helm f` is
curl-free, satisfies `div(G − f) = 0`, and `‖ |G|₁ ‖_p ≤ czConst n p · ‖ |f|₁ ‖_p`. -/
theorem helm_Lp [NeZero n] {p : ℝ} (hp : 1 < p) {f : Fin n → E n → ℝ} (hf : IsL2 f) :
    CurlFree univ (helm f) ∧ DivFree univ (fun i x => helm f i x - f i x) ∧
      eLpNorm (nrm1 (helm f)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (czConst n p) * eLpNorm (nrm1 f) (ENNReal.ofReal p) volume :=
  ⟨isHelmholtz_helm.curlFree f hf, isHelmholtz_helm.divFree f hf,
    lpGood_all isHelmholtz_helm hp hf⟩

end CZ
end Rigidity
