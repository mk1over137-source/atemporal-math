-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicDeriv
import Rigidity.Frobenius

/-!
# `½ Δ |Dw|² = |D²w|²` and the `L²` bound for the Hessian of a harmonic map

For `w : ℝⁿ → ℝⁿ` with harmonic components in `U = (-2,2)ⁿ` we write
`Ssq w = ∑ᵢⱼ (∂ⱼ wᵢ)²` (`= ‖Dw‖²_F`) and `Hsq w = ∑ᵢⱼₖ (∂ₖ∂ⱼ wᵢ)²` (`= |D²w|²`).

* `laplacian_Ssq`: `Δ (Ssq w) = 2 Hsq w` in `U` (notes: `½Δ(|Dw|²-n) = |D²w|²`);
* `hessian_L2_bound`: testing with a cutoff,
  `∫_{(-3/2,3/2)ⁿ} Hsq w ≤ C ∫_{(-15/8,15/8)ⁿ} |Ssq w - n|`.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier Rigidity.BabyKorn

variable {n : ℕ}

lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) {g : ι → E n → ℝ} {x : E n}
    (hg : ∀ a ∈ s, ContDiffAt ℝ 2 (g a) x) :
    Laplacian.laplacian (fun y => ∑ a ∈ s, g a y) x = ∑ a ∈ s, Laplacian.laplacian (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ContDiffAt ℝ 2 (g a) x := hg a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ 2 (fun y => ∑ b ∈ s, g b y) x :=
      ContDiffAt.sum fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have := h1.laplacian_add h2
    simp only [Finset.sum_insert ha]
    rw [show (fun y => g a y + ∑ b ∈ s, g b y) = g a + fun y => ∑ b ∈ s, g b y from rfl, this,
      ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]

/-- Multiplying by a cutoff supported in `cube x₀ r₂ ⊂ cube x₀ r` produces a global `C^k` function
with compact support. -/
lemma cutoff_mul_contDiff {f : E n → ℝ} {x₀ : E n} {r₁ r₂ r : ℝ} {k : ℕ∞}
    (h12 : r₁ < r₂) (hr₁ : 0 ≤ r₁) (h2r : r₂ < r)
    (hf : ∀ x ∈ cube x₀ r, ContDiffAt ℝ (k : WithTop ℕ∞) f x) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun x => cutoff x₀ r₁ r₂ x * f x) ∧
      HasCompactSupport (fun x => cutoff x₀ r₁ r₂ x * f x) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ cube x₀ r
    · exact ((cutoff_contDiff x₀ r₁ r₂).contDiffAt.of_le (by exact_mod_cast le_top)).mul (hf x hx)
    · have : ∃ i, r ≤ |x i - x₀ i| := by
        simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      have hev : ∀ᶠ x' in 𝓝 x, r₂ < |x' i - x₀ i| := by
        refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        change r₂ < |x i - x₀ i|
        linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x' hx'
      simp [cutoff_eq_zero_of h12 hr₁ hx'.le]
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_ccube x₀ r₂) ?_
    intro x hx
    by_contra hxc
    apply hx
    have : ∃ i, r₂ < |x i - x₀ i| := by
      simpa [ccube, not_le] using hxc
    obtain ⟨i, hi⟩ := this
    simp [cutoff_eq_zero_of h12 hr₁ hi.le]

lemma eb_apply (i : Fin n) : eb n i = EuclideanSpace.single i 1 := by simp [eb]

/-- Symmetry of the Laplacian: `∫ f Δg = ∫ g Δf` for smooth compactly supported `f, g`. -/
lemma integral_mul_laplacian_symm {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, f x * Laplacian.laplacian g x = ∫ x, g x * Laplacian.laplacian f x := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g := hg
  have key : ∀ (f g : E n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hgc : HasCompactSupport g) (hfc : HasCompactSupport f), ∀ i : Fin n,
      ∫ x, pd i f x * pd i g x =
        -∫ x, f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := fun f g hf hg hgc hfc i => ibp_smooth hf hg hgc i i
  have e1 : ∀ i, ∫ x, f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) =
      ∫ x, g x * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
    intro i
    have h1 := key f g hf' hg' hgc hfc i
    have h2 := key g f hg' hf' hfc hgc i
    simp_rw [mul_comm (pd i g _) (pd i f _)] at h2
    have := h1.symm.trans h2
    linarith
  have hint : ∀ (f g : E n → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f →
      ∀ i : Fin n, Integrable (fun x => f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) := by
    intro f g hf hg hfc i
    refine Continuous.integrable_of_hasCompactSupport ?_ hfc.mul_right
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) :=
      (hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    exact hf.continuous.mul ((h2.continuous.clm_apply continuous_const).clm_apply continuous_const)
  simp_rw [laplacian_eq_sum, Finset.mul_sum, eb_apply]
  rw [integral_finsetSum _ fun i _ => hint f g hf hg hfc i,
    integral_finsetSum _ fun i _ => hint g f hg hf hgc i]
  exact Finset.sum_congr rfl fun i _ => e1 i

/-- `i`-th component of a map `w : ℝⁿ → ℝⁿ`. -/
def comp (w : E n → E n) (i : Fin n) : E n → ℝ := fun x => w x i

/-- `‖Dw‖_F² = ∑ᵢⱼ (∂ⱼ wᵢ)²`. -/
def Ssq (w : E n → E n) (x : E n) : ℝ := ∑ i, ∑ j, (pd j (comp w i) x) ^ 2

/-- `|D²w|² = ∑ᵢⱼₖ (∂ₖ∂ⱼ wᵢ)²`. -/
def Hsq (w : E n → E n) (x : E n) : ℝ := ∑ i, ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2

lemma Hsq_nonneg (w : E n → E n) (x : E n) : 0 ≤ Hsq w x := by
  unfold Hsq; positivity

lemma Ssq_nonneg (w : E n → E n) (x : E n) : 0 ≤ Ssq w x := by
  unfold Ssq; positivity

section HarmonicMap

variable {w : E n → E n} {U : Set (E n)}

lemma contDiffAt_comp_pd (hU : IsOpen U) (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U)
    {x : E n} (hx : x ∈ U) (i j : Fin n) : ContDiffAt ℝ ∞ (pd j (comp w i)) x :=
  ((contDiffOn_of_harmonic hU (harmonicOnNhd_pd hU (hw i) j)) x hx).contDiffAt (hU.mem_nhds hx)

lemma contDiffAt_comp_pd_pd (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U)
    {x : E n} (hx : x ∈ U) (i j k : Fin n) : ContDiffAt ℝ ∞ (pd k (pd j (comp w i))) x :=
  ((contDiffOn_of_harmonic hU (harmonicOnNhd_pd hU (harmonicOnNhd_pd hU (hw i) j) k))
    x hx).contDiffAt (hU.mem_nhds hx)

lemma contDiffAt_Ssq (hU : IsOpen U) (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U)
    {x : E n} (hx : x ∈ U) : ContDiffAt ℝ ∞ (Ssq w) x := by
  unfold Ssq
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (contDiffAt_comp_pd hU hw hx i j).pow 2

lemma contDiffAt_Hsq (hU : IsOpen U) (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U)
    {x : E n} (hx : x ∈ U) : ContDiffAt ℝ ∞ (Hsq w) x := by
  unfold Hsq
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_
  exact (contDiffAt_comp_pd_pd hU hw hx i j k).pow 2

/-- **`Δ |Dw|² = 2 |D²w|²`** for a map with harmonic components. -/
theorem laplacian_Ssq (hU : IsOpen U) (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U)
    {x : E n} (hx : x ∈ U) : Laplacian.laplacian (Ssq w) x = 2 * Hsq w x := by
  have c2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (pd j (comp w i) y) ^ 2) x := fun i j =>
    ((contDiffAt_comp_pd hU hw hx i j).of_le (by simp)).pow 2
  unfold Ssq Hsq
  rw [laplacian_finset_sum _ (fun i _ => ContDiffAt.sum fun j _ => c2 i j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laplacian_finset_sum _ (fun j _ => c2 i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [laplacian_sq ((contDiffAt_comp_pd hU hw hx i j).of_le (by simp)),
    (harmonicOnNhd_pd hU (hw i) j x hx).2.eq_of_nhds]
  simp

end HarmonicMap

section Cutoff

/-- The cutoff used for the Hessian estimate: `1` on `[-3/2,3/2]ⁿ`, supported in `(-7/4,7/4)ⁿ`. -/
def eta (n : ℕ) : E n → ℝ := cutoff (0 : E n) (3 / 2) (7 / 4)

/-- The second cutoff: `1` on `[-7/4,7/4]ⁿ`, supported in `(-15/8,15/8)ⁿ`. -/
def chi (n : ℕ) : E n → ℝ := cutoff (0 : E n) (7 / 4) (15 / 8)

lemma eta_contDiff : ContDiff ℝ ∞ (eta n) := cutoff_contDiff _ _ _

lemma eta_nonneg (x : E n) : 0 ≤ eta n x := cutoff_nonneg _ _ _ _

lemma eta_eq_one {x : E n} (hx : ∀ i, |x i| ≤ 3 / 2) : eta n x = 1 :=
  cutoff_eq_one (by norm_num) (by norm_num) (fun i => by simpa using hx i)

lemma eta_eq_zero {x : E n} {i : Fin n} (hx : 7 / 4 ≤ |x i|) : eta n x = 0 :=
  cutoff_eq_zero_of (by norm_num) (by norm_num) (i := i) (by simpa using hx)

lemma chi_eq_one {x : E n} (hx : ∀ i, |x i| ≤ 7 / 4) : chi n x = 1 :=
  cutoff_eq_one (by norm_num) (by norm_num) (fun i => by simpa using hx i)

lemma eta_hasCompactSupport : HasCompactSupport (eta n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_ccube (0 : E n) (7 / 4)) ?_
  intro x hx
  by_contra hxc
  apply hx
  have : ∃ i, 7 / 4 < |x i - (0 : E n) i| := by
    simpa [ccube, not_le] using hxc
  obtain ⟨i, hi⟩ := this
  exact eta_eq_zero (i := i) (by simpa using hi.le)

lemma continuous_laplacian_eta : Continuous (Laplacian.laplacian (eta n)) := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (eta n))) :=
    (eta_contDiff.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have : Laplacian.laplacian (eta n) =
      fun x => ∑ i, fderiv ℝ (fderiv ℝ (eta n)) x (eb n i) (eb n i) :=
    funext (laplacian_eq_sum _)
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

lemma laplacian_eta_eq_zero {x : E n} {i : Fin n} (hx : 7 / 4 < |x i|) :
    Laplacian.laplacian (eta n) x = 0 := by
  have hev : ∀ᶠ x' in 𝓝 x, 7 / 4 < |x' i| := by
    refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx
  have : eta n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with x' hx' using eta_eq_zero hx'.le
  rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
  simp

lemma exists_laplacian_eta_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E n, |Laplacian.laplacian (eta n) x| ≤ M := by
  have hc : HasCompactSupport (Laplacian.laplacian (eta n)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_ccube (0 : E n) (7 / 4)) ?_
    intro x hx
    by_contra hxc
    apply hx
    have : ∃ i, 7 / 4 < |x i - (0 : E n) i| := by
      simpa [ccube, not_le] using hxc
    obtain ⟨i, hi⟩ := this
    exact laplacian_eta_eq_zero (i := i) (by simpa using hi)
  obtain ⟨M, hM⟩ := continuous_laplacian_eta.norm.bounded_above_of_compact_support hc.norm
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun x => by simpa using hM x⟩

/-- The constant bounding `|Δη|`. -/
def lapBound (n : ℕ) : ℝ := Classical.choose (exists_laplacian_eta_bound n)

lemma lapBound_nonneg (n : ℕ) : 0 ≤ lapBound n :=
  (Classical.choose_spec (exists_laplacian_eta_bound n)).1

lemma abs_laplacian_eta_le (x : E n) : |Laplacian.laplacian (eta n) x| ≤ lapBound n :=
  (Classical.choose_spec (exists_laplacian_eta_bound n)).2 x

end Cutoff

/-- **`L²` bound of the Hessian** (notes: `∫_{Q''} |D²w|² ≤ c ∫ ||Dw|²-n|`), via the cutoff `η`:
`∫_{(-3/2,3/2)ⁿ} |D²w|² ≤ (C/2) ∫_{(-15/8,15/8)ⁿ} | |Dw|² - n |`. -/
theorem hessian_L2_bound {w : E n → E n}
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2)) :
    ∫ x in cube (0 : E n) (3 / 2), Hsq w x ≤
      lapBound n / 2 * ∫ x in cube (0 : E n) (15 / 8), |Ssq w x - n| := by
  set U : Set (E n) := cube (0 : E n) 2 with hUdef
  have hU : IsOpen U := isOpen_cube _ _
  have hUc : ∀ x ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Ssq w x - n) x :=
    fun x hx => (contDiffAt_Ssq hU hw hx).sub contDiffAt_const
  obtain ⟨hgs, hgc⟩ := cutoff_mul_contDiff (f := fun x => Ssq w x - n) (x₀ := (0 : E n))
    (r₁ := 7 / 4) (r₂ := 15 / 8) (r := 2) (k := ⊤) (by norm_num) (by norm_num) (by norm_num) hUc
  set g : E n → ℝ := fun x => chi n x * (Ssq w x - n) with hg
  have hgs' : ContDiff ℝ ∞ g := hgs
  have hη := eta_contDiff (n := n)
  -- Step 1: integration by parts
  have step1 := integral_mul_laplacian_symm hη eta_hasCompactSupport hgs' hgc
  -- Step 2: `Δ g = 2 Hsq` on the support of `η`
  have hΔg : ∀ x, eta n x ≠ 0 → Laplacian.laplacian g x = 2 * Hsq w x := by
    intro x hx
    have hxc : ∀ i, |x i| < 7 / 4 := by
      intro i
      by_contra h
      exact hx (eta_eq_zero (i := i) (not_lt.1 h))
    have hxU : x ∈ U := fun i => by
      have := hxc i
      simp only
      rw [PiLp.zero_apply, sub_zero]
      linarith
    have hev : g =ᶠ[𝓝 x] fun y => Ssq w y - n := by
      have : cube (0 : E n) (7 / 4) ∈ 𝓝 x :=
        (isOpen_cube _ _).mem_nhds (fun i => by simpa using hxc i)
      filter_upwards [this] with y hy
      have : chi n y = 1 := chi_eq_one (fun i => by simpa using (hy i).le)
      simp [hg, this]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    have h2 := ((contDiffAt_Ssq hU hw hxU).of_le (by simp)).laplacian_sub
      (f₂ := fun _ : E n => (n : ℝ)) contDiffAt_const
    rw [show (fun y => Ssq w y - (n : ℝ)) = Ssq w - fun _ => (n : ℝ) from rfl, h2]
    simp [laplacian_Ssq hU hw hxU]
  have step2 : ∫ x, eta n x * Laplacian.laplacian g x = ∫ x, eta n x * (2 * Hsq w x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : eta n x = 0
    · simp [hx]
    · simp only [hΔg x hx]
  -- Step 3: lower bound
  obtain ⟨hHs, hHc⟩ := cutoff_mul_contDiff (f := Hsq w) (x₀ := (0 : E n))
    (r₁ := 3 / 2) (r₂ := 7 / 4) (r := 2) (k := ⊤) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => contDiffAt_Hsq hU hw hx)
  have hηH : Integrable (fun x => eta n x * Hsq w x) :=
    Continuous.integrable_of_hasCompactSupport hHs.continuous hHc
  have low : ∫ x in cube (0 : E n) (3 / 2), Hsq w x ≤ ∫ x, eta n x * Hsq w x := by
    calc ∫ x in cube (0 : E n) (3 / 2), Hsq w x
        = ∫ x in cube (0 : E n) (3 / 2), eta n x * Hsq w x := by
          refine setIntegral_congr_fun (isOpen_cube _ _).measurableSet fun x hx => ?_
          simp [eta_eq_one (fun i => by simpa using (hx i).le)]
      _ ≤ ∫ x, eta n x * Hsq w x :=
          setIntegral_le_integral hηH (Eventually.of_forall fun x =>
            mul_nonneg (eta_nonneg x) (Hsq_nonneg w x))
  -- Step 4: upper bound
  have hsub : ccube (0 : E n) (15 / 8) ⊆ U := fun x hx i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this ⊢
    linarith
  have hcont : ContinuousOn (fun x => |Ssq w x - n|) (ccube (0 : E n) (15 / 8)) := by
    intro x hx
    exact ((contDiffAt_Ssq hU hw (hsub hx)).continuousAt.sub
      continuousAt_const).abs.continuousWithinAt
  have hI : IntegrableOn (fun x => |Ssq w x - n|) (cube (0 : E n) (15 / 8)) :=
    (hcont.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
  have hgΔ : Integrable (fun x => g x * Laplacian.laplacian (eta n) x) := by
    refine Continuous.integrable_of_hasCompactSupport
      (hgs'.continuous.mul continuous_laplacian_eta) ?_
    exact hgc.mul_right
  have hbd : ∀ x, ‖g x * Laplacian.laplacian (eta n) x‖ ≤
      (cube (0 : E n) (15 / 8)).indicator (fun x => lapBound n * |Ssq w x - n|) x := by
    intro x
    by_cases hx : x ∈ cube (0 : E n) (15 / 8)
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |g x| ≤ |Ssq w x - n| := by
        simp only [hg, abs_mul]
        have : |chi n x| ≤ 1 := by
          rw [abs_of_nonneg (show 0 ≤ chi n x from cutoff_nonneg _ _ _ _)]
          exact (cutoff_le_one _ _ _ _ : chi n x ≤ 1)
        calc _ ≤ 1 * |Ssq w x - n| := by gcongr
          _ = _ := one_mul _
      calc |g x| * |Laplacian.laplacian (eta n) x| ≤ |Ssq w x - n| * lapBound n :=
            mul_le_mul h1 (abs_laplacian_eta_le x) (abs_nonneg _) (abs_nonneg _)
        _ = _ := mul_comm _ _
    · rw [Set.indicator_of_notMem hx]
      have : ∃ i, 15 / 8 ≤ |x i - (0 : E n) i| := by simpa [cube, not_lt] using hx
      obtain ⟨i, hi⟩ := this
      rw [laplacian_eta_eq_zero (i := i) (by simp at hi; linarith)]
      simp
  have hind : Integrable ((cube (0 : E n) (15 / 8)).indicator
      (fun x => lapBound n * |Ssq w x - n|)) :=
    (integrable_indicator_iff (isOpen_cube _ _).measurableSet).2 (hI.const_mul _)
  have up : ∫ x, g x * Laplacian.laplacian (eta n) x ≤
      lapBound n * ∫ x in cube (0 : E n) (15 / 8), |Ssq w x - n| := by
    calc _ ≤ ∫ x, ‖g x * Laplacian.laplacian (eta n) x‖ := integral_mono hgΔ hgΔ.norm
            (fun x => Real.le_norm_self _)
      _ ≤ ∫ x, (cube (0 : E n) (15 / 8)).indicator (fun x => lapBound n * |Ssq w x - n|) x :=
          integral_mono hgΔ.norm hind hbd
      _ = _ := by
          rw [integral_indicator (isOpen_cube _ _).measurableSet, integral_const_mul]
  have e3 : ∫ x, eta n x * (2 * Hsq w x) = 2 * ∫ x, eta n x * Hsq w x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have : 2 * ∫ x in cube (0 : E n) (3 / 2), Hsq w x ≤
      lapBound n * ∫ x in cube (0 : E n) (15 / 8), |Ssq w x - n| := by
    calc _ ≤ 2 * ∫ x, eta n x * Hsq w x := by linarith
      _ = ∫ x, eta n x * (2 * Hsq w x) := e3.symm
      _ = ∫ x, eta n x * Laplacian.laplacian g x := step2.symm
      _ = ∫ x, g x * Laplacian.laplacian (eta n) x := step1
      _ ≤ _ := up
  linarith

end Harmonic
end Rigidity
