/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic

/-!
# A weak Korn inequality on a cube

We formalize Lemma 2.7 (`lemmakornaffine`) of the lecture notes: if `u` is `C¹` on
the closed cube `[0,r]ⁿ` and `‖Du + (Du)ᵀ‖ ≤ δ` on the open cube `(0,r)ⁿ`, then there is an
affine map `x ↦ A x + b` with `‖u - (A x + b)‖ ≤ C r δ` on the open cube, with `C` depending
only on `n`.

The proof follows the notes up to the last step.  The quantity `⟪x - y, u x - u y⟫` is bounded by
`δ ‖x - y‖²` (mean value theorem along segments; only the symmetric part of `Du` enters).  We set
`b = u 0`, `A (r eⱼ) = u (r eⱼ) - u 0`, deduce `‖A + Aᵀ‖ ≤ 3 n³ δ`, and put `w = u - (A · + b)`,
which vanishes at the `n + 1` corners `0, r e₁, …, r eₙ`.  The final step is replaced by an explicit
identity: for each `i`, `r ⟪w y, eᵢ⟫ = ⟪w y, y - 0⟫ - ⟪w y, y - r eᵢ⟫`, and both terms on the right
are controlled by the bound on `⟪x - y, w x - w y⟫`.  No convex hull argument is needed.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open Set Metric

namespace Rigidity.Korn

/-- The open cube `(0, r)ⁿ` in `ℝⁿ`. -/
def Q (n : ℕ) (r : ℝ) : Set (E n) :=
  {x | ∀ i, 0 < x i ∧ x i < r}

variable {n : ℕ}

/-- The homeomorphism between `ℝⁿ` (Euclidean) and `Fin n → ℝ`. -/
private noncomputable def hm (n : ℕ) : E n ≃ₜ (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph

private lemma Q_eq (r : ℝ) :
    Q n r = hm n ⁻¹' (Set.pi univ fun _ => Ioo 0 r) := by
  ext x
  simp [Q, hm, EuclideanSpace.equiv]

lemma isOpen_Q (r : ℝ) : IsOpen (Q n r) := by
  rw [Q_eq]
  exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage (hm n).continuous

lemma convex_Q (r : ℝ) : Convex ℝ (Q n r) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this
    simpa using hy i
  · constructor <;> nlinarith [mul_pos ha' h1.1, mul_nonneg hb h2.1.le,
      mul_pos ha' (sub_pos.2 h1.2), mul_nonneg hb (sub_pos.2 h2.2).le]

lemma mem_closure_Q {r : ℝ} (hr : 0 < r) {x : E n} :
    x ∈ closure (Q n r) ↔ ∀ i, 0 ≤ x i ∧ x i ≤ r := by
  rw [Q_eq, ← (hm n).preimage_closure, closure_pi_set]
  simp [hm, EuclideanSpace.equiv, closure_Ioo hr.ne, Pi.le_def, forall_and]

lemma Q_subset_closure (r : ℝ) : Q n r ⊆ closure (Q n r) := subset_closure

lemma norm_sub_sq_le {r : ℝ} (hr : 0 < r) {x y : E n}
    (hx : x ∈ closure (Q n r)) (hy : y ∈ closure (Q n r)) :
    ‖x - y‖ ^ 2 ≤ n * r ^ 2 := by
  rw [mem_closure_Q hr] at hx hy
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hx i
        have := hy i
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith
    _ = n * r ^ 2 := by simp

/-- Corners of the cube: `corner 0 = 0`, `corner (i+1) = r eᵢ`. We index them by
`Option (Fin n)`. -/
noncomputable def corner (r : ℝ) : Option (Fin n) → E n
  | none => 0
  | some i => r • EuclideanSpace.single i (1 : ℝ)

lemma corner_mem {r : ℝ} (hr : 0 < r) (o : Option (Fin n)) : corner r o ∈ closure (Q n r) := by
  rw [mem_closure_Q hr]
  intro i
  cases o with
  | none => simp [corner, hr.le]
  | some j =>
    by_cases h : i = j <;> simp [corner, h, hr.le]

/-! ### The symmetric-part estimate along segments -/

/-- If `‖Du + Duᵀ‖ ≤ δ` on the open set `U` and `x, y` are joined by a segment in `U`, then
`|⟪x - y, u x - u y⟫| ≤ δ ‖x - y‖²`. -/
lemma inner_sub_le_of_segment {u : E n → E n} {δ : ℝ}
    {U : Set (E n)} (hU : IsOpen U) (hc : Convex ℝ U)
    (hu : DifferentiableOn ℝ u U)
    (hδ : ∀ x ∈ U, ‖fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x)‖ ≤ δ)
    {x y : E n} (hx : x ∈ U) (hy : y ∈ U) :
    |inner ℝ (x - y) (u x - u y)| ≤ δ * ‖x - y‖ ^ 2 := by
  set v := x - y with hv
  let γ : ℝ → E n := fun t => y + t • v
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add y
    simpa only [id, one_smul] using h
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => by
    have := hc hy hx (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    convert this using 1
    simp [γ, hv, sub_smul, smul_sub]
    abel
  let f : ℝ → ℝ := fun t => inner ℝ v (u (γ t))
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f (inner ℝ v (fderiv ℝ u (γ t) v)) t := fun t ht => by
    have h1 : HasFDerivAt u (fderiv ℝ u (γ t)) (γ t) :=
      ((hu _ (hseg t ht)).differentiableAt (hU.mem_nhds (hseg t ht))).hasFDerivAt
    have h2 : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) v) t := h1.comp_hasDerivAt t (hγ t)
    simpa using (hasDerivAt_const t v).inner ℝ h2
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f t‖ ≤ δ * ‖v‖ ^ 2 := fun t ht => by
    rw [(hder t ht).deriv, Real.norm_eq_abs]
    set D := fderiv ℝ u (γ t)
    have hS := hδ _ (hseg t ht)
    have h2 : inner ℝ v ((D + ContinuousLinearMap.adjoint D) v) = 2 * inner ℝ v (D v) := by
      rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm v (D v)]
      ring
    have h3 : |inner ℝ v ((D + ContinuousLinearMap.adjoint D) v)| ≤ δ * ‖v‖ ^ 2 := by
      calc _ ≤ ‖v‖ * ‖(D + ContinuousLinearMap.adjoint D) v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖D + ContinuousLinearMap.adjoint D‖ * ‖v‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖v‖ * (δ * ‖v‖) := by gcongr
        _ = _ := by ring
    rw [h2, abs_mul] at h3
    rw [abs_two] at h3
    linarith [abs_nonneg (inner ℝ v (D v))]
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f t := fun t ht => (hder t ht).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_deriv_le hfd hbd (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [f, γ, hv, ← inner_sub_right, Real.norm_eq_abs] using this

/-- Pointwise bound `|⟪x - y, u x - u y⟫| ≤ δ ‖x - y‖²` on the closed cube. -/
lemma inner_sub_le_closure {u : E n → E n} {δ r : ℝ}
    (hu : DifferentiableOn ℝ u (Q n r)) (hcont : ContinuousOn u (closure (Q n r)))
    (hδ : ∀ x ∈ Q n r, ‖fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x)‖ ≤ δ)
    {x y : E n} (hx : x ∈ closure (Q n r)) (hy : y ∈ closure (Q n r)) :
    |inner ℝ (x - y) (u x - u y)| ≤ δ * ‖x - y‖ ^ 2 := by
  let g : E n × E n → ℝ :=
    fun p => δ * ‖p.1 - p.2‖ ^ 2 - |inner ℝ (p.1 - p.2) (u p.1 - u p.2)|
  have hcl : closure (Q n r ×ˢ Q n r) = closure (Q n r) ×ˢ closure (Q n r) := closure_prod_eq
  have hgc : ContinuousOn g (closure (Q n r ×ˢ Q n r)) := by
    rw [hcl]
    have h1 : ContinuousOn (fun p : E n × E n => u p.1)
        (closure (Q n r) ×ˢ closure (Q n r)) := hcont.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : E n × E n => u p.2)
        (closure (Q n r) ×ˢ closure (Q n r)) := hcont.comp continuousOn_snd (fun p hp => hp.2)
    have h0 : Continuous fun p : E n × E n => δ * ‖p.1 - p.2‖ ^ 2 := by fun_prop
    refine ContinuousOn.sub h0.continuousOn (ContinuousOn.abs ?_)
    exact ContinuousOn.inner (by fun_prop) (h1.sub h2)
  have himg := hgc.image_closure
  have hsub : g '' (Q n r ×ˢ Q n r) ⊆ Ici 0 := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have := inner_sub_le_of_segment (isOpen_Q r) (convex_Q r) hu hδ ha hb
    simp only [mem_Ici, g]
    linarith
  have := himg ⟨(x, y), by rw [hcl]; exact ⟨hx, hy⟩, rfl⟩
  have h2 := closure_minimal hsub isClosed_Ici this
  simp only [mem_Ici, g] at h2
  linarith

/-! ### The skew part and the affine map -/

/-- The linear map `A` with `A (r eⱼ) = u (r eⱼ) - u 0`. -/
noncomputable def affA (u : E n → E n) (r : ℝ) :
    E n →L[ℝ] E n :=
  ∑ j : Fin n, (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight
    ((r⁻¹ : ℝ) • (u (corner r (some j)) - u (corner r none)))

lemma affA_apply (u : E n → E n) {r : ℝ} (_hr : 0 < r)
    (v : E n) :
    affA u r v = ∑ j : Fin n, (v j * r⁻¹) • (u (corner r (some j)) - u (corner r none)) := by
  simp [affA, EuclideanSpace.inner_single_left, mul_smul]

lemma affA_corner (u : E n → E n) {r : ℝ} (hr : 0 < r)
    (o : Option (Fin n)) :
    affA u r (corner r o) = u (corner r o) - u (corner r none) := by
  cases o with
  | none => simp [corner]
  | some k =>
    rw [affA_apply u hr]
    simp only [corner, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [hr.ne']
    · intro j _ hj; simp [hj]
    · simp

/-- `‖w‖ ≤ ∑ᵢ |⟪eᵢ, w⟫|`. -/
lemma norm_le_sum_abs_inner (w : E n) :
    ‖w‖ ≤ ∑ i, |inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) w| := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  calc ‖w‖ = ‖∑ i, inner ℝ (b i) w • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖inner ℝ (b i) w • b i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul]

lemma abs_inner_basis_le (i : Fin n) (v : E n) :
    |inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) v| ≤ ‖v‖ := by
  simpa using abs_real_inner_le_norm (EuclideanSpace.basisFun (Fin n) ℝ i) v

lemma entry_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a c dj di : E)
    {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * (r⁻¹ * inner ℝ a dj + r⁻¹ * inner ℝ di c) =
      inner ℝ (r • c - 0) dj + inner ℝ (r • a - 0) di - inner ℝ (r • c - r • a) (dj - di) := by
  simp only [sub_zero, inner_sub_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm c di]
  field_simp
  ring

/-- The corners give bounds on the entries, hence on the norm of `A + Aᵀ`. -/
lemma norm_affA_add_adjoint_le {u : E n → E n}
    {r M : ℝ} (hr : 0 < r)
    (hP : ∀ o p : Option (Fin n), |inner ℝ (corner r o - corner r p)
      (u (corner r o) - u (corner r p))| ≤ M) :
    ‖affA u r + ContinuousLinearMap.adjoint (affA u r)‖ ≤ n ^ 2 * (3 * M / r ^ 2) := by
  set A := affA u r
  set S := A + ContinuousLinearMap.adjoint A
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : ∀ j, corner r (some j) = r • b j := fun j => by simp [corner, b]
  have h0 : corner r (none : Option (Fin n)) = 0 := rfl
  have hA : ∀ j, A (b j) = r⁻¹ • (u (corner r (some j)) - u 0) := fun j => by
    have h := affA_corner u hr (some j)
    rw [hb j, map_smul, ← hb j, h0] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hent : ∀ i j : Fin n, |inner ℝ (b i) (S (b j))| ≤ 3 * M / r ^ 2 := by
    intro i j
    have e1 : inner ℝ (b i) (S (b j)) =
        r⁻¹ * inner ℝ (b i) (u (corner r (some j)) - u 0) +
        r⁻¹ * inner ℝ (u (corner r (some i)) - u 0) (b j) := by
      simp only [S, add_apply, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_right, real_inner_smul_left]
    have e2 := entry_identity (b i) (b j) (u (corner r (some j)) - u 0)
      (u (corner r (some i)) - u 0) hr.ne'
    rw [← e1, ← hb j, ← hb i, show u (corner r (some j)) - u 0 - (u (corner r (some i)) - u 0) =
      u (corner r (some j)) - u (corner r (some i)) by abel, ← h0] at e2
    have h1 := hP (some j) none
    have h2 := hP (some i) none
    have h3 := hP (some j) (some i)
    have : |r ^ 2 * inner ℝ (b i) (S (b j))| ≤ 3 * M := by
      rw [e2]
      calc _ ≤ |inner ℝ (corner r (some j) - corner r none)
              (u (corner r (some j)) - u (corner r none))|
            + |inner ℝ (corner r (some i) - corner r none)
              (u (corner r (some i)) - u (corner r none))|
            + |inner ℝ (corner r (some j) - corner r (some i))
              (u (corner r (some j)) - u (corner r (some i)))| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ 3 * M := by linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hP none none)
  set m := 3 * M / r ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  calc ‖S v‖ ≤ ∑ i, |inner ℝ (b i) (S v)| := norm_le_sum_abs_inner _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖v‖ * m := by
        refine Finset.sum_le_sum fun i _ => ?_
        have e : inner ℝ (b i) (S v) = ∑ j, inner ℝ (b j) v * inner ℝ (b i) (S (b j)) := by
          conv_lhs => rw [← b.sum_repr' v]
          simp [map_sum, inner_sum, inner_smul_right]
        rw [e]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_inner_basis_le j v) (hent i j) (abs_nonneg _) (norm_nonneg _)
    _ = n ^ 2 * m * ‖v‖ := by simp; ring

/-- If `w` is nearly orthogonal to `y - c` for each of the `n + 1` corners `c`, then `w` is small:
the identity `r ⟪eᵢ, w⟫ = ⟪w, y - 0⟫ - ⟪w, y - r eᵢ⟫` replaces the convex hull argument. -/
lemma norm_le_of_corner_bounds {r K : ℝ} (hr : 0 < r) {w y : E n}
    (h : ∀ o : Option (Fin n), |inner ℝ w (y - corner r o)| ≤ K) :
    ‖w‖ ≤ n * (2 * K / r) := by
  refine (norm_le_sum_abs_inner w).trans ?_
  have : ∀ i : Fin n, |inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) w| ≤ 2 * K / r := by
    intro i
    have hb : EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i 1 := by simp
    have e : r * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) w =
        inner ℝ w (y - corner r none) - inner ℝ w (y - corner r (some i)) := by
      rw [hb]
      simp only [corner, sub_zero, inner_sub_right, real_inner_smul_right]
      rw [real_inner_comm]
      ring
    rw [le_div_iff₀ hr, mul_comm]
    have h1 := h none
    have h2 := h (some i)
    calc _ = |r * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) w| := by
            rw [abs_mul, abs_of_pos hr, mul_comm]
      _ ≤ _ := by
            rw [e]
            exact (abs_sub _ _).trans (by linarith)
  calc _ ≤ ∑ _i : Fin n, 2 * K / r := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp

lemma abs_inner_self_apply_le (A : E n →L[ℝ] E n)
    (v : E n) :
    |inner ℝ v (A v)| ≤ ‖A + ContinuousLinearMap.adjoint A‖ * ‖v‖ ^ 2 / 2 := by
  have h2 : inner ℝ v ((A + ContinuousLinearMap.adjoint A) v) = 2 * inner ℝ v (A v) := by
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm v (A v)]
    ring
  have h3 : |inner ℝ v ((A + ContinuousLinearMap.adjoint A) v)| ≤
      ‖A + ContinuousLinearMap.adjoint A‖ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖v‖ * ‖(A + ContinuousLinearMap.adjoint A) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖A + ContinuousLinearMap.adjoint A‖ * ‖v‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  rw [h2, abs_mul, abs_two] at h3
  linarith

/-- Main estimates, in terms of the minimal hypotheses (differentiability in the open cube,
continuity on the closed cube). -/
theorem affA_estimates {u : E n → E n} {δ r : ℝ}
    (hr : 0 < r) (hu : DifferentiableOn ℝ u (Q n r)) (hcont : ContinuousOn u (closure (Q n r)))
    (hδ : ∀ x ∈ Q n r, ‖fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x)‖ ≤ δ) :
    ‖affA u r + ContinuousLinearMap.adjoint (affA u r)‖ ≤ 3 * n ^ 3 * δ ∧
    ∀ y ∈ Q n r, ‖u y - (affA u r y + u 0)‖ ≤ 5 * n ^ 5 * r * δ := by
  have hδ0 : 0 ≤ δ := by
    have hmem : (WithLp.toLp 2 (fun _ : Fin n => r / 2) : E n) ∈ Q n r :=
      fun i => by simp only; constructor <;> linarith
    exact (norm_nonneg _).trans (hδ _ hmem)
  have hPc : ∀ x y, x ∈ closure (Q n r) → y ∈ closure (Q n r) →
      |inner ℝ (x - y) (u x - u y)| ≤ δ * (n * r ^ 2) := fun x y hx hy =>
    (inner_sub_le_closure hu hcont hδ hx hy).trans
      (mul_le_mul_of_nonneg_left (norm_sub_sq_le hr hx hy) hδ0)
  have hS : ‖affA u r + ContinuousLinearMap.adjoint (affA u r)‖ ≤ 3 * n ^ 3 * δ := by
    refine (norm_affA_add_adjoint_le (M := δ * (n * r ^ 2)) hr fun o p =>
      hPc _ _ (corner_mem hr o) (corner_mem hr p)).trans (le_of_eq ?_)
    field_simp
  refine ⟨hS, fun y hy => ?_⟩
  have hyc : y ∈ closure (Q n r) := subset_closure hy
  set A := affA u r
  set K := δ * (n * r ^ 2) + 3 * n ^ 3 * δ * (n * r ^ 2) / 2 with hK
  have hw : ∀ o : Option (Fin n), |inner ℝ (u y - (A y + u 0)) (y - corner r o)| ≤ K := by
    intro o
    have hup : u (corner r o) = A (corner r o) + u 0 := by
      have := affA_corner u hr o
      have h0 : corner r (none : Option (Fin n)) = 0 := rfl
      rw [h0] at this
      rw [this]; abel
    have e : u y - (A y + u 0) = (u y - u (corner r o)) - A (y - corner r o) := by
      rw [map_sub, hup]; abel
    have hv : ‖y - corner r o‖ ^ 2 ≤ n * r ^ 2 := norm_sub_sq_le hr hyc (corner_mem hr o)
    rw [e, inner_sub_left, real_inner_comm (y - corner r o) (u y - u (corner r o)),
      real_inner_comm (y - corner r o) (A (y - corner r o))]
    refine (abs_sub _ _).trans (add_le_add (hPc _ _ hyc (corner_mem hr o)) ?_)
    refine (abs_inner_self_apply_le A _).trans ?_
    have := mul_le_mul hS hv (by positivity) (by positivity)
    linarith
  have h1 := norm_le_of_corner_bounds hr hw
  refine h1.trans ?_
  have hn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hpos) (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrd : 0 ≤ r * δ := by positivity
  have : (n : ℝ) * (2 * K / r) = (2 * n ^ 2 + 3 * n ^ 5) * (r * δ) := by
    rw [hK]; field_simp
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hn hrd]

/-- **Lemma 2.7 (weak Korn inequality on a cube).**  Let `u` be `C¹` on the closed cube
`[0, r]ⁿ` with `‖Du + (Du)ᵀ‖ ≤ δ` on the open cube.  Then there is an affine map `x ↦ A x + b`
with `‖u x - (A x + b)‖ ≤ 5 n⁵ r δ` on the open cube. -/
theorem korn_cube {u : E n → E n} {δ r : ℝ}
    (hr : 0 < r) (hu : ContDiffOn ℝ 1 u (closure (Q n r)))
    (hδ : ∀ x ∈ Q n r, ‖fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x)‖ ≤ δ) :
    ∃ (A : E n →L[ℝ] E n)
      (b : E n),
      ‖A + ContinuousLinearMap.adjoint A‖ ≤ 3 * n ^ 3 * δ ∧
      ∀ x ∈ Q n r, ‖u x - (A x + b)‖ ≤ 5 * n ^ 5 * r * δ := by
  have hd : DifferentiableOn ℝ u (Q n r) :=
    (hu.differentiableOn one_ne_zero).mono subset_closure
  obtain ⟨h1, h2⟩ := affA_estimates hr hd hu.continuousOn hδ
  exact ⟨affA u r, u 0, h1, h2⟩

end Rigidity.Korn
