/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic

/-!
# Sup-norm cubes in `ℝⁿ`

Shared definitions of the open cube `x + (-r, r)ⁿ` (`Rigidity.cube`) and closed cube
`x + [-r, r]ⁿ` (`Rigidity.ccube`) in `E n`, together with their basic topological and measure
theoretic properties.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Set Metric

noncomputable section

namespace Rigidity

variable {n : ℕ}

/-- The open cube `x + (-r, r)ⁿ` in `ℝⁿ`. -/
def cube (x : E n) (r : ℝ) : Set (E n) :=
  {y | ∀ i, |y i - x i| < r}

/-- The closed cube `x + [-r, r]ⁿ` in `ℝⁿ`. -/
def ccube (x : E n) (r : ℝ) : Set (E n) :=
  {y | ∀ i, |y i - x i| ≤ r}

lemma cube_subset_ccube (x : E n) (r : ℝ) : cube x r ⊆ ccube x r :=
  fun _ hy i => (hy i).le

lemma isClosed_ccube (x : E n) (r : ℝ) : IsClosed (ccube x r) := by
  have : ccube x r = ⋂ i, {y : E n | |y i - x i| ≤ r} := by
    ext y; simp [ccube]
  rw [this]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  have : Continuous fun y : E n => y i := (PiLp.continuous_apply 2 _ i)
  fun_prop

lemma closure_cube_subset (x : E n) (r : ℝ) :
    closure (cube x r) ⊆ ccube x r :=
  closure_minimal (cube_subset_ccube x r) (isClosed_ccube x r)

lemma ccube_subset_closure_cube (x : E n) {r : ℝ} (hr : 0 < r) :
    ccube x r ⊆ closure (cube x r) := by
  intro y hy
  let f : ℝ → E n := fun t => x + t • (y - x)
  have hf : Continuous f := by fun_prop
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; simp
  have := map_mem_closure (t := cube x r) hf h1 (by
    intro t ht i
    have h0 : 0 ≤ t := ht.1
    have h1 : t < 1 := ht.2
    have : f t i - x i = t * (y i - x i) := by simp [f]
    rw [this, abs_mul, abs_of_nonneg h0]
    have := hy i
    have : 0 ≤ |y i - x i| := abs_nonneg _
    nlinarith)
  simpa [f] using this

/-- Comparison of the Euclidean norm and the sup norm. -/
lemma norm_le_of_forall_abs_le (v : E n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |v i| ≤ M) : ‖v‖ ≤ n * M := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * M ^ 2 := by simp
    _ ≤ (n * M) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
          nlinarith [sq_nonneg M, mul_nonneg (sub_nonneg.2 this) (Nat.cast_nonneg (α := ℝ) n),
            mul_nonneg (mul_nonneg (sub_nonneg.2 this) (Nat.cast_nonneg (α := ℝ) n)) (sq_nonneg M)]

lemma abs_le_norm (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

lemma cube_eq_preimage (x : E n) (r : ℝ) :
    cube x r = (WithLp.ofLp) ⁻¹' (Set.pi univ fun i => Ioo (x i - r) (x i + r)) := by
    ext y
    simp only [cube, mem_ofPred_eq, abs_lt, mem_preimage, mem_pi, mem_univ, mem_Ioo, true_implies]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma measurableSet_cube (x : E n) (r : ℝ) : MeasurableSet (cube x r) := by
  rw [cube_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp (Fin n)).measurable

/-- The volume of a cube. -/
lemma volume_cube (x : E n) (r : ℝ) :
    volume (cube x r) = ENNReal.ofReal (2 * r) ^ n := by
  have hc := cube_eq_preimage x r
  have hm : MeasurableSet (Set.pi univ fun i => Ioo (x i - r) (x i + r)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioo
  rw [hc, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hm.nullMeasurableSet,
    Real.volume_pi_Ioo]
  have : ∀ i, x i + r - (x i - r) = 2 * r := fun i => by ring
  simp [this]

/-! ### Dyadic cubes -/


lemma cube_mono (x : E n) {r s : ℝ} (h : r ≤ s) : cube x r ⊆ cube x s :=
  fun _ hy i => (hy i).trans_le h

lemma isOpen_cube (x : E n) (r : ℝ) : IsOpen (cube x r) := by
  have : cube x r = ⋂ i, {y : E n | |y i - x i| < r} := by ext y; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma abs_apply_sub_le (x y : E n) (i : Fin n) : |x i - y i| ≤ ‖x - y‖ := by
  simpa using PiLp.norm_apply_le (x - y) i

lemma mem_cube_of_dist {x₀ y z : E n} {r s : ℝ} (hy : y ∈ cube x₀ r) (hz : dist z y ≤ s) :
    z ∈ cube x₀ (r + s) := by
  intro i
  have h1 := abs_apply_sub_le z y i
  rw [dist_eq_norm] at hz
  have h2 := hy i
  calc |z i - x₀ i| = |(z i - y i) + (y i - x₀ i)| := by ring_nf
    _ ≤ |z i - y i| + |y i - x₀ i| := abs_add_le _ _
    _ < r + s := by linarith

lemma volume_cube_toReal (x₀ : E n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (cube x₀ r)).toReal = (2 * r) ^ n := by
  rw [volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

lemma isCompact_ccube (x : E n) (r : ℝ) : IsCompact (ccube x r) := by
  refine (isCompact_closedBall x (Real.sqrt (n * r ^ 2))).of_isClosed_subset (isClosed_ccube x r) ?_
  intro z hz
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(z - x) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hz i
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = n * r ^ 2 := by simp

/-- The open cube is convex. -/
lemma convex_cube (x₀ : E n) (r : ℝ) : Convex ℝ (cube x₀ r) := by
  intro y hy z hz a b ha hb hab i
  have h1 := hy i
  have h2 := hz i
  have e : (a • y + b • z) i - x₀ i = a * (y i - x₀ i) + b * (z i - x₀ i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : x₀ i = (a + b) * x₀ i := by rw [hab, one_mul]
    nlinarith
  rw [e]
  have hab' : |a * (y i - x₀ i) + b * (z i - x₀ i)| ≤ a * |y i - x₀ i| + b * |z i - x₀ i| := by
    calc _ ≤ |a * (y i - x₀ i)| + |b * (z i - x₀ i)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine hab'.trans_lt ?_
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this
    linarith
  · have h3 : a * |y i - x₀ i| < a * r := mul_lt_mul_of_pos_left h1 ha'
    have h4 : b * |z i - x₀ i| ≤ b * r := mul_le_mul_of_nonneg_left h2.le hb
    have h5 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith

end Rigidity
