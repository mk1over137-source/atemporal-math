/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBest
import PairFormG
import PairFormT
import PairLinear
import PairLocal
import PairSpectral

/-!
# The best constant for every number of states

For `N ≥ 5` weighted states the least error is at most `(1 + √(1 - 2 / N))²` times the sum of the pair
errors. Together with the cases `N = 2, 3, 4` and the regular simplex this gives the best constant for
every `N ≥ 2`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- **The bound for five or more weighted states**, in every finite dimension. -/
theorem optError_le_mul_pairSum {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] (hι : 5 ≤ Fintype.card ι) {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst (Fintype.card ι) * pairSum A := by
  have hN : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have h0 : 0 ≤ 1 - 2 / N := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  set s := √(1 - 2 / N) with hsdef
  have hs2 : s ^ 2 = 1 - 2 / N := Real.sq_sqrt h0
  have h2N : 2 / N ≤ 2 / 5 := by gcongr
  have hNpos : 0 < 2 / N := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 10 / 13 < s := by nlinarith
  have hs1 : s < 1 := by nlinarith
  have hcard : N * cNu s = 1 := by rw [cNu, hs2]; field_simp; ring
  refine optError_le_of_cert (by unfold simplexConst; positivity) hA fun X hX hX1 => ?_
  obtain ⟨J, z, hJ, hz, hG, hT⟩ := exists_certificate (by linarith) hs1 hcard
    (fun x h1 h2 v w u => formG_nonneg hs hs1 h1 h2 v w u)
    (fun x h1 h2 v w u z => formT_nonneg hs hs1 h1 h2 v w u z) hX hX1
  exact ⟨J, hJ, certT_posSemidef (by unfold simplexConst; positivity) (n := N - 1) (by linarith)
    (by rw [← hNdef]; ring) hJ hX hX1 hz hG hT⟩

/-- For two states the least error is at most the pair error. -/
theorem optError_le_pairSum_two {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {A : Fin 2 → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) : optError A ≤ pairSum A := by
  have hp : pairs (Fin 2) = {(0, 1)} := by decide
  rw [pairSum, hp, sum_singleton]
  refine le_pairError fun M hM => ?_
  have hE : IsMeasurement ![M, 1 - M] := by
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · exact hM.1
    · exact hM.2
  refine (optError_le hA hE).trans (le_of_eq ?_)
  simp [measError, testError, Fin.sum_univ_two]

/-- The constant for two states is `1`. -/
lemma simplexConst_two : simplexConst 2 = 1 := by simp [simplexConst]

/-- The constant of the regular simplex bounds the least error for every number of states. -/
theorem isPairConst_simplexConst {N : ℕ} (hN : 2 ≤ N) : IsPairConst N (simplexConst N) := by
  intro D A hA
  obtain rfl | rfl | rfl | h5 : N = 2 ∨ N = 3 ∨ N = 4 ∨ 5 ≤ N := by omega
  · simpa [simplexConst_two] using optError_le_pairSum_two hA
  · simpa using optError_three hA
  · simpa using optError_four hA
  · simpa using optError_le_mul_pairSum (by simpa using h5) hA

/-- **The best constant for every number of states.** For `N ≥ 2` weighted states the least constant is
`(1 + √(1 - 2 / N))²`. It is attained by the regular simplex. -/
theorem isLeast_simplexConst {N : ℕ} (hN : 2 ≤ N) : IsLeast {C | IsPairConst N C} (simplexConst N) := by
  refine ⟨isPairConst_simplexConst hN, fun C hC => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨h1, h2⟩ := optError_simplexVec ℂ (n := n) (by omega)
  rw [Nat.cast_add_one]
  exact le_of_attained (fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity))
    (by positivity) h1 h2 hC

end PairErrors
