/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairDual

/-!
# Four states: where the largest error is known

For a given sum `p` of the pair errors we find the largest possible least error of four states with
total trace one, for small `p` and for large `p`. The new extreme family consists of the complements
of the projections of the regular tetrahedron.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- The four projections of the regular tetrahedron. -/
noncomputable def tetraProj (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  vecMulVec (realVec ℂ tetrahedron i) (star (realVec ℂ tetrahedron i))

/-- The complements of these projections, with total trace one. -/
noncomputable def tetraCompl (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 8 : ℝ) • (1 - tetraProj i)

lemma realVec_tetrahedron (i : Fin 4) :
    star (realVec ℂ tetrahedron i) ⬝ᵥ realVec ℂ tetrahedron i = 1 := by
  have h3 : (√3 : ℂ) * √3 = 3 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  fin_cases i <;> simp [realVec, tetrahedron, dotProduct, Fin.sum_univ_three] <;>
    linear_combination h3 / 3

lemma tetraProj_spec (i : Fin 4) : (tetraProj i).PosSemidef ∧ (1 - tetraProj i).PosSemidef ∧
    rtr (tetraProj i) = 1 := by
  have hH : (tetraProj i)ᴴ = tetraProj i := by simp [tetraProj, conjTranspose_vecMulVec]
  have h2 : tetraProj i * tetraProj i = tetraProj i := by
    simp [tetraProj, vecMulVec_mul_vecMulVec, realVec_tetrahedron]
  refine ⟨(isTest_of_proj hH h2).1, (isTest_of_proj hH h2).2, ?_⟩
  rw [tetraProj, rtr, trace_vecMulVec, dotProduct_comm, realVec_tetrahedron, RCLike.one_re]

lemma tetraCompl_posSemidef (i : Fin 4) : (tetraCompl i).PosSemidef :=
  (tetraProj_spec i).2.1.smul (by norm_num)

lemma sum_rtr_tetraCompl : ∑ i, rtr (tetraCompl i) = 1 := by
  simp [tetraCompl, (tetraProj_spec _).2.2, rtr_one]
  norm_num

lemma pairSum_tetrahedron : pairSum (frameStates (realVec ℂ tetrahedron)) = (3 - 2 * √2) / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := (optError_tetrahedron ℂ).2
  rw [simplexConst_four] at h
  linear_combination (6 - 4 * √2) * h + 4 * pairSum (frameStates (realVec ℂ tetrahedron)) * h2

/-- The second inequality for four states is an equality for this family. -/
theorem optError_tetraCompl :
    pairSum tetraCompl = (3 - √2) / 2 ∧ optError tetraCompl = 5 / 8 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : pairSum tetraCompl = (3 - √2) / 2 := by
    have h1 : pairSum tetraCompl = 1 / 8 * ∑ p ∈ pairs (Fin 4), (1 : ℝ) +
        1 / 8 * ∑ p ∈ pairs (Fin 4), pairError (tetraProj p.1) (tetraProj p.2) := by
      rw [pairSum, ← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      obtain ⟨a1, a2, a3⟩ := tetraProj_spec p.1
      obtain ⟨b1, b2, b3⟩ := tetraProj_spec p.2
      rw [tetraCompl, tetraCompl, pairError_smul (by norm_num), pairError_compl a1 b1 a2 b2, a3, b3,
        rtr_one]
      norm_num
    have h3 : pairSum (frameStates (realVec ℂ tetrahedron)) =
        1 / 4 * ∑ p ∈ pairs (Fin 4), pairError (tetraProj p.1) (tetraProj p.2) := by
      rw [pairSum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← pairError_smul (by norm_num)]
      simp [frameStates, tetraProj]
    rw [pairSum_tetrahedron] at h3
    rw [h1, sum_pairs_one]
    norm_num
    linarith
  refine ⟨hp, le_antisymm ?_ (le_optError fun E hE => ?_)⟩
  · have h := optError_four_upper tetraCompl_posSemidef
    rw [sum_rtr_tetraCompl, hp] at h
    linear_combination h - h2 / 24
  · have h1 : ∑ i, rtr (E i) = 3 := by rw [← rtr_sum, hE.sum_eq_one, rtr_one]; simp
    have h3 : ∀ i, rtr (tetraCompl i * E i) ≤ 1 / 8 * rtr (E i) := fun i => by
      have := rtr_mul_nonneg (tetraProj_spec i).1 (hE.posSemidef i)
      rw [tetraCompl, smul_mul_assoc, rtr_smul, Matrix.sub_mul, Matrix.one_mul, rtr_sub]
      linarith
    have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
    rw [← mul_sum, h1] at h4
    simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib,
      sum_rtr_tetraCompl]
    linarith

/-- Four numbers in increasing order. -/
lemma mem_errorRegion_four_numbers {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (h1 : a + b + c + d = 1) : (3 * a + 2 * b + c, a + b + c) ∈ errorRegion 4 := by
  have hw : ∀ i, 0 ≤ ![a, b, c, d] i := by
    intro i; fin_cases i <;> simp <;> linarith
  refine ⟨Unit, inferInstance, inferInstance, numberStates ![a, b, c, d],
    numberStates_posSemidef hw, ?_, ?_⟩
  · simp [rtr_numberStates, Fin.sum_univ_four, h1]
  · have hp : pairs (Fin 4) = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [optError_numberStates hw (k := 3) (by intro i; fin_cases i <;> simp <;> linarith), pairSum,
      hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton,
      pairError_numberStates hw (by simpa using hab),
      pairError_numberStates hw (by simpa using hab.trans hbc),
      pairError_numberStates hw (by simpa using hab.trans (hbc.trans hcd)),
      pairError_numberStates hw (by simpa using hbc),
      pairError_numberStates hw (by simpa using hbc.trans hcd),
      pairError_numberStates hw (by simpa using hcd)]
    simp [Fin.sum_univ_four]
    ring

/-- A convex set that contains two points of a line contains the points between them. -/
lemma mem_of_line {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {s t x y p : ℝ} (hx : (x, s + t * x) ∈ S)
    (hy : (y, s + t * y) ∈ S) (hxp : x ≤ p) (hpy : p ≤ y) (hxy : x < y) : (p, s + t * p) ∈ S := by
  have h0 : 0 < y - x := by linarith
  have h := hS hx hy (a := (y - p) / (y - x)) (b := (p - x) / (y - x))
    (div_nonneg (by linarith) h0.le) (div_nonneg (by linarith) h0.le) (by field_simp; ring)
  convert h using 1
  ext
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- The largest error for four states, one statement for each side of the boundary. -/
lemma isGreatest_errorRegion_four_sides {p : ℝ} :
    (0 ≤ p → p ≤ (3 - 2 * √2) / 2 →
      IsGreatest {e | (p, e) ∈ errorRegion 4} (simplexConst 4 * p)) ∧
    ((3 - √2) / 2 ≤ p → p ≤ 1 →
      IsGreatest {e | (p, e) ∈ errorRegion 4} ((7 - √2) / 12 + (1 + √2) / 12 * p)) ∧
    (1 ≤ p → p ≤ 3 / 2 → IsGreatest {e | (p, e) ∈ errorRegion 4} (1 / 2 + 1 / 6 * p)) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have h14 : 7 / 5 < √2 := by rw [Real.lt_sqrt] <;> norm_num
  have h15 : √2 < 3 / 2 := by rw [Real.sqrt_lt'] <;> norm_num
  have hconv := convex_errorRegion 4
  have v0 : ((0 : ℝ), (0 : ℝ)) ∈ errorRegion 4 := by
    simpa using mem_errorRegion_four_numbers (a := 0) (b := 0) (c := 0) (d := 1) le_rfl le_rfl
      le_rfl (by norm_num) (by norm_num)
  have v1 : ((3 - 2 * √2) / 2, 1 / 4) ∈ errorRegion 4 :=
    ⟨Fin 3, inferInstance, inferInstance, frameStates (realVec ℂ tetrahedron),
      fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity),
      sum_rtr_frameStates realVec_tetrahedron,
      by rw [pairSum_tetrahedron, (optError_tetrahedron ℂ).1]⟩
  have v2 : ((3 - √2) / 2, 5 / 8) ∈ errorRegion 4 :=
    ⟨Fin 3, inferInstance, inferInstance, tetraCompl, tetraCompl_posSemidef, sum_rtr_tetraCompl,
      by rw [optError_tetraCompl.1, optError_tetraCompl.2]⟩
  have v3 : ((1 : ℝ), (2 / 3 : ℝ)) ∈ errorRegion 4 := by
    convert mem_errorRegion_four_numbers (a := 0) (b := 1 / 3) (c := 1 / 3) (d := 1 / 3) le_rfl
      (by norm_num) le_rfl le_rfl (by norm_num) using 1
    norm_num
  have v4 : ((3 / 2 : ℝ), (3 / 4 : ℝ)) ∈ errorRegion 4 := by
    convert mem_errorRegion_four_numbers (a := 1 / 4) (b := 1 / 4) (c := 1 / 4) (d := 1 / 4)
      (by norm_num) le_rfl le_rfl le_rfl (by norm_num) using 1
    norm_num
  refine ⟨fun hp hp' => ⟨?_, ?_⟩, fun hp hp' => ⟨?_, ?_⟩, fun hp hp' => ⟨?_, ?_⟩⟩
  · have h := mem_of_line hconv (s := 0) (t := simplexConst 4) (x := 0) (y := (3 - 2 * √2) / 2)
      (by simpa using v0) ?_ hp hp' (by linarith)
    · simpa using h
    · convert v1 using 2
      rw [simplexConst_four]
      linear_combination -h2
  · rintro e ⟨D, _, _, A, hA, -, h⟩
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact optError_four hA
  · refine mem_of_line hconv ?_ ?_ hp hp' (by linarith)
    · convert v2 using 2
      linear_combination -h2 / 24
    · convert v3 using 2
      ring
  · rintro e ⟨D, _, _, A, hA, h1, h⟩
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
    simpa [h1] using optError_four_upper hA
  · refine mem_of_line hconv ?_ ?_ hp hp' (by norm_num)
    · convert v3 using 2
      norm_num
    · convert v4 using 2
      norm_num
  · rintro e ⟨D, _, _, A, hA, h1, h⟩
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
    have := optError_le_random_pair hA
    simp only [h1, Fintype.card_fin] at this
    push_cast at this
    linarith

/-- The inequalities between the sum of the pair errors and the least error for four states. -/
theorem optError_four_bounds {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {A : Fin 4 → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    pairSum A / 2 ≤ optError A ∧ optError A ≤ min ((3 + 2 * √2) / 2 * pairSum A)
      (min ((7 - √2) / 12 + (1 + √2) / 12 * pairSum A) (1 / 2 + pairSum A / 6)) := by
  have b1 := optError_four hA
  have b2 := optError_four_upper hA
  have b3 := optError_le_random_pair hA
  have b4 := pairSum_le_optError hA
  rw [simplexConst_four] at b1
  simp only [h1, Fintype.card_fin] at b2 b3 b4
  push_cast at b3 b4
  exact ⟨by linarith, le_min b1 (le_min (by linarith) (by linarith))⟩

/-- **Four states: the largest error for a given sum `p` of the pair errors**, for `p` up to the value
of the regular simplex and for `p ≥ (3 - √2) / 2`. The range between is open. -/
theorem isGreatest_errorRegion_four {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ (3 - 2 * √2) / 2 ∨ (3 - √2) / 2 ≤ p ∧ p ≤ 3 / 2) :
    IsGreatest {e | (p, e) ∈ errorRegion 4} (min ((3 + 2 * √2) / 2 * p)
      (min ((7 - √2) / 12 + (1 + √2) / 12 * p) (1 / 2 + p / 6))) := by
  have hb : ∀ e, (p, e) ∈ errorRegion 4 → e ≤ min ((3 + 2 * √2) / 2 * p)
      (min ((7 - √2) / 12 + (1 + √2) / 12 * p) (1 / 2 + p / 6)) := by
    rintro e ⟨D, _, _, A, hA, h1, h⟩
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact (optError_four_bounds hA h1).2
  refine ⟨?_, hb⟩
  -- a value that occurs and is not smaller than the minimum is the minimum
  have key {m : ℝ} (hm : (p, m) ∈ errorRegion 4) (h : min ((3 + 2 * √2) / 2 * p)
      (min ((7 - √2) / 12 + (1 + √2) / 12 * p) (1 / 2 + p / 6)) ≤ m) :
      (p, min ((3 + 2 * √2) / 2 * p) (min ((7 - √2) / 12 + (1 + √2) / 12 * p) (1 / 2 + p / 6))) ∈
        errorRegion 4 := le_antisymm h (hb m hm) ▸ hm
  obtain ⟨i1, i2, i3⟩ := isGreatest_errorRegion_four_sides (p := p)
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact key (i1 h0 h1).1 (simplexConst_four ▸ min_le_left _ _)
  · rcases le_total p 1 with h | h
    · exact key (i2 h0 h).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact key (i3 h h1).1 (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by ring))

end PairErrors
