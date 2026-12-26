/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBlock
import PairForms

/-!
# The certificate for five or more states

`X` is a positive semidefinite matrix on `d × ι` with unit diagonal blocks, `ν = 1 / N`. Let
`K = k(X)`, let `δ i` be the diagonal blocks of `K`, `θ i = (δ i - ν) (δ i + ν)⁻¹` and
`J = f(X) - 2 γ (K θ + θ K)`. The theorem `exists_certificate` says that `J` satisfies the inequalities
(G) and (T) if the two real forms `formG` and `formT` are nonnegative on `[0, N]`.

A vector is given by its real coordinates in an eigenbasis of `X`, so a scalar product is a sum over
the coordinates `e`, and a function of `X` multiplies them by its values. The left sides of (G) and (T)
are sums of values of `formG` and `formT` plus terms that are nonnegative or zero.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors.Spectral

/-! ## The two forms in coordinates -/

/-- The integrand of the left side of (G). -/
noncomputable def intG (s f k v w u : ℝ) : ℝ :=
  v ^ 2 + ((1 + s) ^ 2 + 2) * (v * (f * v - 2 * cGam s * (k * w + u) - v))
    + 2 * cNu s / s * ((v + w) * (f * v - 2 * cGam s * (k * w + u) - v))
    - cKap s * (v + w) ^ 2 - (f * v - 2 * cGam s * (k * w + u)) ^ 2

/-- The difference of `intG` and `formG`. -/
lemma intG_sub_formG {s : ℝ} (hs : s ≠ 0) (l x f k v w u : ℝ) :
    intG s f k v w u - formG s l x f k v w u =
      cE s * ((1 - cNu s) * (k * v ^ 2) - (k * v - u - cNu s * (v + w)) ^ 2)
      + cE s * (1 - cNu s) * (k * v ^ 2 - k * w ^ 2 - cNu s * (v + w) ^ 2)
      + 2 * cE s * (1 - cNu s) * (k * v * w - v * u)
      + 2 * cE s * (1 - s - cNu s) * (k * w ^ 2 - w * u)
      + -4 * cA s * (1 - cNu s) ^ 2 * ((x - 1) * v ^ 2)
      + 2 * cNu s * (1 - cNu s) * (1 + s) * ((x - 1) * (v * w))
      + l * ((x - 1) * w ^ 2) := by
  unfold intG formG cE cKap cGam cA cNu
  field_simp
  ring

/-- The integrand of the left side of (T). -/
noncomputable def intT (s x f k v w u t : ℝ) : ℝ :=
  intG s f k v w u + (1 + s) ^ 2 * ((cA s * v + cAz s * w) ^ 2 - x ^ 2 * f * (cA s * v + cAz s * w) ^ 2
    + 4 * cGam s * (x * k * ((cA s * v + cAz s * w) * t)))

/-- The integrand of the inequality `pinching_nonneg`. -/
noncomputable def intB (s x k v w u t : ℝ) : ℝ :=
  ((1 - cNu s) * x * (cA s * v + cAz s * w) + cA s * k * v - cA s * v - cGam s * w) ^ 2
    - ((1 - cNu s) * t + cA s * u - (1 - cNu s) * w) ^ 2 + cKap s * k * w ^ 2

/-- The difference of `intT` and `formT`. -/
lemma intT_sub_formT {s : ℝ} (hn : 1 - cNu s ≠ 0) (x f k v w u t : ℝ) :
    intT s x f k v w u t - formT s x f k v w u ((1 - cNu s) * t + cA s * u) =
      (intG s f k v w u - formG s (2 * cNu s ^ 3 / s) x f k v w u)
      + cNu s * intB s x k v w u t
      - (1 + s) ^ 2 * (cA s ^ 2 * ((x - 1) * v ^ 2) + 2 * cA s * cAz s * ((x - 1) * (v * w))
        + cAz s ^ 2 * ((x - 1) * w ^ 2)) := by
  have h : ((1 - cNu s) * t + cA s * u - cA s * u) / (1 - cNu s) = t := by field_simp; ring
  unfold intT formT intB
  rw [h]
  ring

section
variable {E : Type*} [Fintype E] {s : ℝ} {x f k v w u t : E → ℝ}

/-- The values of `formG` give a lower bound of the left side of (G). -/
lemma sum_formG_le (hs0 : 0 < s) (hs1 : s < 1) (l : ℝ)
    (h1 : ∑ e, (x e - 1) * v e ^ 2 = 0) (h2 : ∑ e, (x e - 1) * (v e * w e) = 0)
    (h3 : ∑ e, (x e - 1) * w e ^ 2 = 0)
    (hA : ∑ e, (k e * v e - u e - cNu s * (v e + w e)) ^ 2 ≤ (1 - cNu s) * ∑ e, k e * v e ^ 2)
    (i1 : ∑ e, (k e * v e * w e - v e * u e) = 0) (i2 : ∑ e, (k e * w e ^ 2 - w e * u e) = 0)
    (i3 : ∑ e, (k e * v e ^ 2 - k e * w e ^ 2 - cNu s * (v e + w e) ^ 2) = 0) :
    ∑ e, formG s l (x e) (f e) (k e) (v e) (w e) (u e) ≤ ∑ e, intG s (f e) (k e) (v e) (w e) (u e) := by
  have hE : 0 ≤ cE s := by
    have : 0 < 1 - s := by linarith
    unfold cE cA cGam
    positivity
  have h := Finset.sum_congr (rfl : (univ : Finset E) = univ)
    fun e _ => intG_sub_formG hs0.ne' l (x e) (f e) (k e) (v e) (w e) (u e)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h h1 h2 h3 hA i1 i2 i3
  rw [i1, i2, i3, h1, h2, h3] at h
  nlinarith [mul_le_mul_of_nonneg_left hA hE]

/-- The values of `formT` give a lower bound of the left side of (T). -/
lemma sum_formT_le (hs0 : 0 < s) (hs1 : s < 1)
    (h1 : ∑ e, (x e - 1) * v e ^ 2 = 0) (h2 : ∑ e, (x e - 1) * (v e * w e) = 0)
    (h3 : ∑ e, (x e - 1) * w e ^ 2 = 0)
    (hA : ∑ e, (k e * v e - u e - cNu s * (v e + w e)) ^ 2 ≤ (1 - cNu s) * ∑ e, k e * v e ^ 2)
    (i1 : ∑ e, (k e * v e * w e - v e * u e) = 0) (i2 : ∑ e, (k e * w e ^ 2 - w e * u e) = 0)
    (i3 : ∑ e, (k e * v e ^ 2 - k e * w e ^ 2 - cNu s * (v e + w e) ^ 2) = 0)
    (hB : 0 ≤ ∑ e, intB s (x e) (k e) (v e) (w e) (u e) (t e)) :
    ∑ e, formT s (x e) (f e) (k e) (v e) (w e) (u e) ((1 - cNu s) * t e + cA s * u e)
      ≤ ∑ e, intT s (x e) (f e) (k e) (v e) (w e) (u e) (t e) := by
  have hn : 0 < cNu s := by unfold cNu; nlinarith
  have hn1 : 1 - cNu s ≠ 0 := by unfold cNu; nlinarith
  have hG := sum_formG_le (f := f) hs0 hs1 (2 * cNu s ^ 3 / s) h1 h2 h3 hA i1 i2 i3
  have h := Finset.sum_congr (rfl : (univ : Finset E) = univ)
    fun e _ => intT_sub_formT hn1 (x e) (f e) (k e) (v e) (w e) (u e) (t e)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h
  rw [h1, h2, h3] at h
  nlinarith [mul_nonneg hn.le hB]

end

/-! ## Real coordinates of vectors in an eigenbasis

`ip p q` is the real part of the scalar product. For a Hermitian matrix `M` there are real coordinates
in which `ip` is the usual scalar product and every function of `M` is a multiplication
(`exists_coords`). The second part compares vectors on `d × ι` with their components on `d`.
-/

section
variable {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]

/-- The real part of the scalar product. -/
noncomputable def ip (p q : m → 𝕜) : ℝ := RCLike.re (star p ⬝ᵥ q)

lemma ip_eq_sum (p q : m → 𝕜) :
    ip p q = ∑ i, (RCLike.re (p i) * RCLike.re (q i) + RCLike.im (p i) * RCLike.im (q i)) := by
  simp [ip, dotProduct, RCLike.mul_re]

lemma ip_comm (p q : m → 𝕜) : ip p q = ip q p := by
  rw [ip_eq_sum, ip_eq_sum]
  exact sum_congr rfl fun i _ => by ring

lemma ip_mulVec {M : Matrix m m 𝕜} (hM : M.IsHermitian) (p q : m → 𝕜) :
    ip p (M *ᵥ q) = ip (M *ᵥ p) q := by
  rw [ip, ip, star_mulVec, hM.eq, dotProduct_mulVec]

lemma ip_add_right (p q r : m → 𝕜) : ip p (q + r) = ip p q + ip p r := by
  simp [ip, dotProduct_add]

lemma ip_sub_right (p q r : m → 𝕜) : ip p (q - r) = ip p q - ip p r := by
  simp [ip, dotProduct_sub]

lemma ip_smul_right (p q : m → 𝕜) (c : ℝ) : ip p (c • q) = c * ip p q := by
  simp [ip, dotProduct_smul, RCLike.smul_re]

/-- Real coordinates in an eigenbasis of `M`. -/
lemma exists_coords [DecidableEq m] {M : Matrix m m 𝕜} (hM : M.IsHermitian) :
    ∃ (x : m × Bool → ℝ) (Φ : (m → 𝕜) →ₗ[ℝ] (m × Bool → ℝ)),
      (∀ p q, ip p q = ∑ e, Φ p e * Φ q e) ∧
      (∀ (φ : ℝ → ℝ) q e, Φ (cfc φ M *ᵥ q) e = φ (x e) * Φ q e) ∧
      ∀ e, ∃ q, ip q q = 1 ∧ ip q (M *ᵥ q) = x e := by
  set U : Matrix m m 𝕜 := (hM.eigenvectorUnitary : Matrix m m 𝕜) with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  refine ⟨fun e => hM.eigenvalues e.1,
    { toFun := fun q e => if e.2 then RCLike.re ((star U *ᵥ q) e.1) else RCLike.im ((star U *ᵥ q) e.1)
      map_add' := fun p q => by
        ext e; by_cases h : e.2 <;> simp [h, mulVec_add]
      map_smul' := fun c q => by
        ext e; by_cases h : e.2 <;> simp [h, mulVec_smul, RCLike.smul_re, RCLike.smul_im] }, ?_, ?_, ?_⟩
  · intro p q
    have h : ip p q = ip (star U *ᵥ p) (star U *ᵥ q) := by
      rw [ip, ip, star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec, mulVec_mulVec,
        hUU', one_mulVec]
    rw [h, ip_eq_sum, Fintype.sum_prod_type]
    simp
  · intro φ q e
    have h : star U *ᵥ (cfc φ M *ᵥ q)
        = diagonal (RCLike.ofReal ∘ φ ∘ hM.eigenvalues) *ᵥ (star U *ᵥ q) := by
      rw [hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, mulVec_mulVec, mulVec_mulVec,
        ← mul_assoc, ← mul_assoc, hUU, one_mul]
    by_cases he : e.2 <;> simp [he, h, mulVec_diagonal]
  · intro e
    refine ⟨(hM.eigenvectorBasis e.1).ofLp, ?_, (hM.eigenvalues_eq e.1).symm⟩
    have h := hM.eigenvectorBasis.orthonormal.1 e.1
    have h2 : inner 𝕜 (hM.eigenvectorBasis e.1) (hM.eigenvectorBasis e.1) = (1 : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, h]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    rw [ip, h2, RCLike.one_re]

lemma posSemidef_of_ip {M : Matrix m m 𝕜} (hM : M.IsHermitian) (h : ∀ q, 0 ≤ ip q (M *ᵥ q)) :
    M.PosSemidef :=
  .of_dotProduct_mulVec_nonneg hM fun q =>
    RCLike.nonneg_iff.mpr ⟨h q, hM.im_star_dotProduct_mulVec_self q⟩

lemma ip_nonneg {M : Matrix m m 𝕜} (hM : M.PosSemidef) (q : m → 𝕜) : 0 ≤ ip q (M *ᵥ q) :=
  (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg q)).1

lemma ip_self_nonneg (q : m → 𝕜) : 0 ≤ ip q q := by
  rw [ip_eq_sum]
  exact sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end

section
variable {ι d 𝕜 : Type*} [RCLike 𝕜]

/-- The component `i` of a vector on `d × ι`. -/
def comp (i : ι) : (d × ι → 𝕜) →ₗ[ℝ] (d → 𝕜) where
  toFun q s := q (s, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector on `d × ι` with the component `i` equal to `p` and all other components zero. -/
def emb [DecidableEq ι] (i : ι) : (d → 𝕜) →ₗ[ℝ] (d × ι → 𝕜) where
  toFun p t := if t.2 = i then p t.1 else 0
  map_add' _ _ := by ext t; by_cases h : t.2 = i <;> simp [h]
  map_smul' _ _ := by ext t; by_cases h : t.2 = i <;> simp [h]

lemma comp_emb [DecidableEq ι] (i j : ι) (p : d → 𝕜) : comp j (emb i p) = if j = i then p else 0 := by
  ext s; by_cases h : j = i <;> simp [comp, emb, h]

variable [Fintype ι] [Fintype d]

lemma ip_eq_sum_comp (p q : d × ι → 𝕜) : ip p q = ∑ j, ip (comp j p) (comp j q) := by
  simp only [ip_eq_sum, Fintype.sum_prod_type]
  exact sum_comm

variable [DecidableEq ι]

lemma ip_emb (i : ι) (p : d → 𝕜) (q : d × ι → 𝕜) : ip (emb i p) q = ip p (comp i q) := by
  rw [ip_eq_sum_comp, sum_eq_single i]
  · rw [comp_emb, ite_eq_left rfl]
  · intro j _ hj
    simp [comp_emb, hj, ip]
  · simp

lemma comp_mulVec_emb (Y : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) (p : d → 𝕜) :
    comp j (Y *ᵥ emb i p) = block Y j i *ᵥ p := by
  ext s
  simp [comp, emb, block, mulVec, dotProduct, Fintype.sum_prod_type]

lemma comp_blockDiagonal (T : ι → Matrix d d 𝕜) (j : ι) (q : d × ι → 𝕜) :
    comp j ((blockDiagonal T : Matrix (d × ι) (d × ι) 𝕜) *ᵥ q) = T j *ᵥ comp j q := by
  ext s
  simp [comp, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

/-- The component `i` and the other components. -/
lemma ip_split (i : ι) (q : d × ι → 𝕜) :
    ip q q = ip (comp i q) (comp i q) + ∑ j ∈ univ.erase i, ip (comp j q) (comp j q) := by
  rw [ip_eq_sum_comp]
  exact (add_sum_erase _ (fun j => ip (comp j q) (comp j q)) (mem_univ i)).symm

omit [Fintype d] in
lemma sum_emb_comp (q : d × ι → 𝕜) : ∑ i, emb i (comp i q) = q := by
  ext t
  simp [emb, comp]

variable [DecidableEq d]

/-- The compression of `X` to a block is the identity. -/
lemma ip_unit {X : Matrix (d × ι) (d × ι) 𝕜} (hX1 : ∀ i, block X i i = 1) (i : ι) (p q : d → 𝕜) :
    ip (emb i p) (X *ᵥ emb i q) = ip (emb i p) (emb i q) := by
  rw [ip_emb, ip_emb, comp_mulVec_emb, hX1, one_mulVec, comp_emb, ite_eq_left rfl]

/-- The spectrum of `X` lies in `[0, N]`. -/
lemma eigenvalue_le {X : Matrix (d × ι) (d × ι) 𝕜} (hX : X.PosSemidef) (hX1 : ∀ i, block X i i = 1)
    (q : d × ι → 𝕜) : ip q (X *ᵥ q) ≤ Fintype.card ι * ip q q := by
  obtain ⟨x, Φ, h1, h2, h3⟩ := exists_coords hX.1
  have hx : ∀ e, 0 ≤ x e := fun e => by
    obtain ⟨p, -, hp⟩ := h3 e
    exact hp ▸ ip_nonneg hX p
  have h4 : ∀ p, ip p (X *ᵥ p) = ∑ e, x e * Φ p e ^ 2 := fun p => by
    rw [h1]
    refine sum_congr rfl fun e _ => ?_
    have := h2 id p e
    rw [cfc_id ℝ X] at this
    rw [this, id]; ring
  have h5 : ∀ e, Φ q e = ∑ i, Φ (emb i (comp i q)) e := fun e => by
    conv_lhs => rw [← sum_emb_comp q, map_sum, Finset.sum_apply]
  have h6 : ip q q = ∑ i, ∑ e, x e * Φ (emb i (comp i q)) e ^ 2 := by
    rw [ip_eq_sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [← h4, ip_unit hX1, ip_emb, comp_emb, ite_eq_left rfl]
  rw [h4, h6, sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum, h5]
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => Φ (emb i (comp i q)) e)
  rw [card_univ] at this
  calc x e * (∑ i, Φ (emb i (comp i q)) e) ^ 2
      ≤ x e * (Fintype.card ι * ∑ i, Φ (emb i (comp i q)) e ^ 2) :=
        mul_le_mul_of_nonneg_left this (hx e)
    _ = _ := by ring

end

/-! ## The operator `θ = (δ - ν) (δ + ν)⁻¹`

In real coordinates of an eigenbasis of `δ` each statement about `δ` and `θ = theta s δ` is a statement
about the numbers `r ≥ 0` and `(r - ν) / (r + ν)`.
-/

/-- `(r - ν) / (r + ν)`. -/
noncomputable def cTh (s r : ℝ) : ℝ := (r - cNu s) / (r + cNu s)

lemma cNu_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < cNu s := by unfold cNu; nlinarith

lemma one_sub_cNu_pos (s : ℝ) : 0 < 1 - cNu s := by unfold cNu; nlinarith [sq_nonneg s]

lemma cTh_mul {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 ≤ r) :
    cTh s r * (r + cNu s) = r - cNu s := by
  have := cNu_pos hs0 hs1
  unfold cTh
  field_simp

lemma cTh_bounds {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 ≤ r) :
    -1 ≤ cTh s r ∧ cTh s r ≤ 1 := by
  have := cNu_pos hs0 hs1
  unfold cTh
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith

/-- The scalar inequality for `theta_a`. -/
lemma cTh_a {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 ≤ r) : r * (1 - cTh s r) ^ 2 ≤ cNu s := by
  have h := cNu_pos hs0 hs1
  have h1 : 1 - cTh s r = 2 * cNu s / (r + cNu s) := by unfold cTh; field_simp; ring
  rw [h1, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h.le (sq_nonneg (r - cNu s))]

/-- The scalar inequality for `theta_b`. -/
lemma cTh_b {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 ≤ r) :
    0 ≤ ((1 - cNu s) * (cA s + cAz s * cTh s r) + cA s * r - cA s - cGam s * cTh s r) ^ 2
      - (cTh s r * ((1 - cNu s) * (cA s + cAz s * cTh s r) + cA s * r)
        - (1 - cNu s) * cTh s r) ^ 2 + cKap s * r * cTh s r ^ 2 := by
  have h := cNu_pos hs0 hs1
  have h1 := one_sub_cNu_pos s
  have h2 : 0 < 1 - s := by linarith
  have h3 : 0 < 2 * r + (1 - s ^ 2) := by unfold cNu at h; linarith
  have e : ((1 - cNu s) * (cA s + cAz s * cTh s r) + cA s * r - cA s - cGam s * cTh s r) ^ 2
      - (cTh s r * ((1 - cNu s) * (cA s + cAz s * cTh s r) + cA s * r)
        - (1 - cNu s) * cTh s r) ^ 2 + cKap s * r * cTh s r ^ 2
      = cTh s r ^ 2 * r * (4 * (1 - cNu s) * cAz s
        * (((1 - s) * (2 + s + s ^ 2) / 4) * r + cA s * cNu s ^ 2) / (r + cNu s) ^ 2) := by
    have h4 : cTh s r = (2 * r - (1 - s ^ 2)) / (2 * r + (1 - s ^ 2)) := by
      unfold cTh cNu; field_simp
    rw [h4]
    unfold cKap cAz cGam cA cNu
    have h5 : r + (1 - s ^ 2) / 2 = (2 * r + (1 - s ^ 2)) / 2 := by ring
    rw [h5]
    field_simp
    ring
  rw [e]
  have h6 : 0 ≤ cAz s := by unfold cAz; positivity
  have h7 : 0 ≤ cA s := by unfold cA; positivity
  positivity

section
variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- `θ = (δ - ν) (δ + ν)⁻¹`. -/
noncomputable def theta (s : ℝ) (δ : Matrix d d 𝕜) : Matrix d d 𝕜 := cfc (cTh s) δ

lemma theta_isHermitian (s : ℝ) (δ : Matrix d d 𝕜) : (theta s δ).IsHermitian :=
  cfc_predicate (R := ℝ) (cTh s) δ

/-- Coordinates for `δ` and `θ`. -/
lemma exists_coords_theta (s : ℝ) {δ : Matrix d d 𝕜} (hδ : δ.PosSemidef) :
    ∃ (r : d × Bool → ℝ) (Ψ : (d → 𝕜) →ₗ[ℝ] (d × Bool → ℝ)),
      (∀ p q, ip p q = ∑ e, Ψ p e * Ψ q e) ∧ (∀ q e, Ψ (δ *ᵥ q) e = r e * Ψ q e) ∧
      (∀ q e, Ψ (theta s δ *ᵥ q) e = cTh s (r e) * Ψ q e) ∧ ∀ e, 0 ≤ r e := by
  obtain ⟨r, Ψ, h1, h2, h3⟩ := exists_coords hδ.1
  refine ⟨r, Ψ, h1, fun q e => ?_, h2 _, fun e => ?_⟩
  · have := h2 id q e
    rwa [cfc_id ℝ δ] at this
  · obtain ⟨p, -, hp⟩ := h3 e
    exact hp ▸ ip_nonneg hδ p

variable {s : ℝ} {δ : Matrix d d 𝕜}

/-- `θ² ≤ 1`. -/
lemma theta_sq_le (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q : d → 𝕜) :
    ip (theta s δ *ᵥ q) (theta s δ *ᵥ q) ≤ ip q q := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  simp only [h1, h3]
  refine sum_le_sum fun e _ => ?_
  obtain ⟨h5, h6⟩ := cTh_bounds hs0 hs1 (h4 e)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)) (sq_nonneg (Ψ q e))]

/-- `0 ≤ 1 + θ`. -/
lemma theta_one_add (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q : d → 𝕜) :
    0 ≤ ip q (q + theta s δ *ᵥ q) := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  simp only [h1, h3, map_add, Pi.add_apply]
  refine sum_nonneg fun e _ => ?_
  obtain ⟨h5, h6⟩ := cTh_bounds hs0 hs1 (h4 e)
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (sq_nonneg (Ψ q e))]

/-- The vector for the Cauchy-Schwarz step in `pinching_le`. -/
lemma theta_a (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q : d → 𝕜) :
    ∃ p : d → 𝕜, cNu s * ip p q = ip (q - theta s δ *ᵥ q) (q - theta s δ *ᵥ q) ∧
      cNu s * ip p (δ *ᵥ p) ≤ ip (q - theta s δ *ᵥ q) (q - theta s δ *ᵥ q) := by
  have h := cNu_pos hs0 hs1
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  refine ⟨(cNu s)⁻¹ • (q - theta s δ *ᵥ q - theta s δ *ᵥ (q - theta s δ *ᵥ q)), ?_, ?_⟩
  · simp only [h1, h3, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    field_simp
  · simp only [h1, h2, h3, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h5 := mul_le_mul_of_nonneg_right (cTh_a hs0 hs1 (h4 e))
      (sq_nonneg ((1 - cTh s (r e)) * Ψ q e))
    have h6 : (cNu s)⁻¹ * (r e * (1 - cTh s (r e)) ^ 2 * ((1 - cTh s (r e)) * Ψ q e) ^ 2)
        ≤ ((1 - cTh s (r e)) * Ψ q e) ^ 2 := by
      rw [inv_mul_le_iff₀ h]; exact h5
    calc _ = (cNu s)⁻¹ * (r e * (1 - cTh s (r e)) ^ 2 * ((1 - cTh s (r e)) * Ψ q e) ^ 2) := by
          field_simp
      _ ≤ _ := h6
      _ = _ := by ring

/-- The defining equation of `θ`. -/
lemma theta_eq (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q : d → 𝕜) :
    ip (δ *ᵥ q - theta s δ *ᵥ (δ *ᵥ q) - cNu s • (q + theta s δ *ᵥ q))
      (δ *ᵥ q - theta s δ *ᵥ (δ *ᵥ q) - cNu s • (q + theta s δ *ᵥ q)) = 0 := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  simp only [h1, h2, h3, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine sum_eq_zero fun e _ => ?_
  have h5 := cTh_mul hs0 hs1 (h4 e)
  rw [mul_self_eq_zero]
  linear_combination (-Ψ q e) * h5

/-- `δ` and `θ` commute. -/
lemma theta_comm (hδ : δ.PosSemidef) (p q : d → 𝕜) :
    ip p (δ *ᵥ (theta s δ *ᵥ q)) = ip p (theta s δ *ᵥ (δ *ᵥ q)) := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  simp only [h1, h2, h3]
  exact sum_congr rfl fun e _ => by ring

/-- `⟨q, δ q⟩ - ⟨θ q, δ θ q⟩ = ν |q + θ q|²`. -/
lemma theta_id (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q : d → 𝕜) :
    ip q (δ *ᵥ q) - ip (theta s δ *ᵥ q) (δ *ᵥ (theta s δ *ᵥ q))
      - cNu s * ip (q + theta s δ *ᵥ q) (q + theta s δ *ᵥ q) = 0 := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  simp only [h1, h2, h3, map_add, Pi.add_apply, mul_sum, ← sum_sub_distrib]
  refine sum_eq_zero fun e _ => ?_
  linear_combination (-(1 + cTh s (r e)) * Ψ q e ^ 2) * cTh_mul hs0 hs1 (h4 e)

/-- The diagonal component in `pinching_nonneg`. -/
lemma theta_b (hs0 : 0 < s) (hs1 : s < 1) (hδ : δ.PosSemidef) (q W : d → 𝕜)
    (hW : W = (1 - cNu s) • (cA s • q + cAz s • theta s δ *ᵥ q) + cA s • δ *ᵥ q) :
    0 ≤ ip (W - cA s • q - cGam s • theta s δ *ᵥ q) (W - cA s • q - cGam s • theta s δ *ᵥ q)
      - ip (theta s δ *ᵥ W - (1 - cNu s) • theta s δ *ᵥ q)
          (theta s δ *ᵥ W - (1 - cNu s) • theta s δ *ᵥ q)
      + cKap s * ip (theta s δ *ᵥ q) (δ *ᵥ (theta s δ *ᵥ q)) := by
  obtain ⟨r, Ψ, h1, h2, h3, h4⟩ := exists_coords_theta s hδ
  subst hW
  simp only [h1, h2, h3, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_nonneg fun e _ => ?_
  have h5 := mul_nonneg (cTh_b hs0 hs1 (h4 e)) (sq_nonneg (Ψ q e))
  refine h5.trans_eq ?_
  ring

end

/-! ## The certificate `J` -/

section
variable {ι d 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [DecidableEq d] in
lemma ip_block (Y : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p q : d → 𝕜) :
    ip p (block Y i i *ᵥ q) = ip (emb i p) (Y *ᵥ emb i q) := by
  rw [ip_emb, comp_mulVec_emb]

omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
lemma block_posSemidef {Y : Matrix (d × ι) (d × ι) 𝕜} (hY : Y.PosSemidef) (i : ι) :
    (block Y i i).PosSemidef := hY.submatrix fun s => (s, i)

omit [DecidableEq d] in
lemma blockDiagonal_mulVec_emb (T : ι → Matrix d d 𝕜) (i : ι) (p : d → 𝕜) :
    (blockDiagonal T : Matrix (d × ι) (d × ι) 𝕜) *ᵥ emb i p = emb i (T i *ᵥ p) := by
  ext t
  simp [emb, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  aesop

/-- `k(X)`. -/
noncomputable def opK (X : Matrix (d × ι) (d × ι) 𝕜) : Matrix (d × ι) (d × ι) 𝕜 := cfc cK X

/-- The operator `θ` in the block `i`. -/
noncomputable def opT (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : Matrix d d 𝕜 :=
  theta s (block (opK X) i i)

/-- The block diagonal operator `θ`. -/
noncomputable def opTh (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) : Matrix (d × ι) (d × ι) 𝕜 :=
  blockDiagonal (opT s X)

/-- The certificate. -/
noncomputable def opJ (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) : Matrix (d × ι) (d × ι) 𝕜 :=
  cfc (cF s) X - (2 * cGam s) • (opK X * opTh s X + opTh s X * opK X)

/-- The free operator in (G). -/
noncomputable def opZ (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : Matrix d d 𝕜 :=
  (cNu s * (1 - cNu s) / s) • (1 + opT s X i)

lemma opK_posSemidef (X : Matrix (d × ι) (d × ι) 𝕜) : (opK X).PosSemidef :=
  nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => by unfold cK; split_ifs <;> positivity)

lemma opT_isHermitian (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : (opT s X i).IsHermitian :=
  theta_isHermitian _ _

lemma opTh_isHermitian (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) : (opTh s X).IsHermitian := by
  rw [IsHermitian, opTh, blockDiagonal_conjTranspose]
  exact congrArg _ (funext fun i => opT_isHermitian s X i)

lemma opJ_isHermitian (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) : (opJ s X).IsHermitian := by
  have hF : (cfc (cF s) X).IsHermitian := cfc_predicate (R := ℝ) (cF s) X
  rw [IsHermitian, opJ, conjTranspose_sub, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, (opTh_isHermitian s X).eq, (opK_posSemidef X).1.eq, hF.eq, star_trivial,
    add_comm]

lemma opZ_posSemidef {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) :
    (opZ s X i).PosSemidef := by
  have h := cNu_pos hs0 hs1
  have h1 := one_sub_cNu_pos s
  refine PosSemidef.smul (posSemidef_of_ip (isHermitian_one.add (opT_isHermitian s X i)) fun q => ?_)
    (by positivity)
  rw [add_mulVec, one_mulVec]
  exact theta_one_add hs0 hs1 (block_posSemidef (opK_posSemidef X) i) q

lemma opJ_mulVec (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (q : d × ι → 𝕜) :
    opJ s X *ᵥ q = cfc (cF s) X *ᵥ q
      - (2 * cGam s) • (opK X *ᵥ (opTh s X *ᵥ q) + opTh s X *ᵥ (opK X *ᵥ q)) := by
  rw [opJ, sub_mulVec, smul_mulVec, add_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- `|K v - u - ν (v + w)|² ≤ (1 - ν) ⟨v, K v⟩`. -/
lemma pinching_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hcard : (Fintype.card ι : ℝ) * cNu s = 1)
    (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p : d → 𝕜) (y : d × ι → 𝕜)
    (hy : y = opK X *ᵥ emb i p - opTh s X *ᵥ (opK X *ᵥ emb i p)
      - cNu s • (emb i p + emb i (opT s X i *ᵥ p))) :
    ip y y ≤ (1 - cNu s) * ip (emb i p) (opK X *ᵥ emb i p) := by
  have hK := opK_posSemidef X
  have hn := cNu_pos hs0 hs1
  set k := ip (emb i p) (opK X *ᵥ emb i p) with hk
  have h0 : ip (comp i y) (comp i y) = 0 := by
    subst hy
    simp only [map_sub, map_smul, map_add, comp_emb, opTh, comp_blockDiagonal, comp_mulVec_emb,
      ite_eq_left]
    exact theta_eq hs0 hs1 (block_posSemidef hK i) p
  have h1 : ∀ j ∈ univ.erase i, ip (comp j y) (comp j y) ≤ cNu s * k := fun j hj => by
    have hji := ne_of_mem_erase hj
    obtain ⟨r, h2, h3⟩ := theta_a hs0 hs1 (block_posSemidef hK j) (comp j (opK X *ᵥ emb i p))
    have h4 : comp j y = comp j (opK X *ᵥ emb i p) - opT s X j *ᵥ comp j (opK X *ᵥ emb i p) := by
      subst hy
      simp only [map_sub, map_smul, map_add, comp_emb, opTh, comp_blockDiagonal, ite_eq_right hji,
        add_zero, smul_zero, sub_zero]
    rw [h4]
    change cNu s * _ = ip (_ - opT s X j *ᵥ _) (_ - opT s X j *ᵥ _) at h2
    change cNu s * _ ≤ ip (_ - opT s X j *ᵥ _) (_ - opT s X j *ᵥ _) at h3
    rw [← h2] at h3 ⊢
    have h5 := ip_nonneg hK (emb i p - emb j r)
    have h6 : ip (emb i p - emb j r) (opK X *ᵥ (emb i p - emb j r))
        = k - 2 * ip r (comp j (opK X *ᵥ emb i p)) + ip r (block (opK X) j j *ᵥ r) := by
      rw [mulVec_sub, ip_sub_right, ip_comm _ (opK X *ᵥ emb i p), ip_comm _ (opK X *ᵥ emb j r),
        ip_sub_right, ip_sub_right, ip_block, ← ip_emb, ip_comm (opK X *ᵥ emb i p) (emb i p), ← hk,
        ip_comm (opK X *ᵥ emb i p) (emb j r), ip_comm (opK X *ᵥ emb j r) (emb i p),
        ip_mulVec hK.1 (emb i p), ip_comm (opK X *ᵥ emb i p) (emb j r),
        ip_comm (opK X *ᵥ emb j r) (emb j r)]
      ring
    rw [h6] at h5
    nlinarith [mul_nonneg hn.le h5]
  have h7 := sum_le_card_nsmul _ _ _ h1
  rw [card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one] at h7
  rw [ip_split i, h0, zero_add]
  linear_combination h7 + k * hcard

/-- `|W - a v - γ w|² - |θ W - (1 - ν) w|² + κ ⟨w, K w⟩ ≥ 0` for `W = (1 - ν) X h v + a K v`. -/
lemma pinching_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {X : Matrix (d × ι) (d × ι) 𝕜}
    (hX1 : ∀ i, block X i i = 1) (i : ι) (p : d → 𝕜) (W : d × ι → 𝕜)
    (hW : W = (1 - cNu s) • X *ᵥ (cA s • emb i p + cAz s • emb i (opT s X i *ᵥ p))
      + cA s • opK X *ᵥ emb i p) :
    0 ≤ ip (W - cA s • emb i p - cGam s • emb i (opT s X i *ᵥ p))
          (W - cA s • emb i p - cGam s • emb i (opT s X i *ᵥ p))
      - ip (opTh s X *ᵥ W - (1 - cNu s) • emb i (opT s X i *ᵥ p))
          (opTh s X *ᵥ W - (1 - cNu s) • emb i (opT s X i *ᵥ p))
      + cKap s * ip (emb i (opT s X i *ᵥ p)) (opK X *ᵥ emb i (opT s X i *ᵥ p)) := by
  have hK := opK_posSemidef X
  have h1 : ∀ j ∈ univ.erase i,
      ip (comp j (opTh s X *ᵥ W - (1 - cNu s) • emb i (opT s X i *ᵥ p)))
        (comp j (opTh s X *ᵥ W - (1 - cNu s) • emb i (opT s X i *ᵥ p)))
      ≤ ip (comp j (W - cA s • emb i p - cGam s • emb i (opT s X i *ᵥ p)))
        (comp j (W - cA s • emb i p - cGam s • emb i (opT s X i *ᵥ p))) := fun j hj => by
    simp only [map_sub, map_smul, comp_emb, opTh, comp_blockDiagonal,
      ite_eq_right (ne_of_mem_erase hj), smul_zero, sub_zero]
    exact theta_sq_le hs0 hs1 (block_posSemidef hK j) _
  have h2 : comp i W = (1 - cNu s) • (cA s • p + cAz s • opT s X i *ᵥ p)
      + cA s • block (opK X) i i *ᵥ p := by
    have h : cA s • emb i p + cAz s • emb i (opT s X i *ᵥ p)
        = emb i (cA s • p + cAz s • opT s X i *ᵥ p) := by simp only [map_add, map_smul]
    rw [hW, h, map_add, map_smul, map_smul, comp_mulVec_emb, comp_mulVec_emb, hX1, one_mulVec]
  have h3 := theta_b hs0 hs1 (block_posSemidef hK i) p _ h2
  rw [ip_split i, ip_split i (opTh s X *ᵥ W - _), ← ip_block]
  have h4 := sum_le_sum h1
  simp only [map_sub, map_smul, comp_emb, opTh, comp_blockDiagonal, ite_eq_left] at h4 ⊢
  change 0 ≤ ip (_ - _ • opT s X i *ᵥ _) (_ - _ • opT s X i *ᵥ _) - _ + _ at h3
  change 0 ≤ _ - ip (opT s X i *ᵥ _ - _ • opT s X i *ᵥ _) (opT s X i *ᵥ _ - _ • opT s X i *ᵥ _) + _ at h3
  change 0 ≤ _ + _ * ip (opT s X i *ᵥ _) (_ *ᵥ (opT s X i *ᵥ _)) at h3
  linarith

/-- The left side of (G) for a vector. -/
lemma certG_ge (C n : ℝ) {J : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    {z : ι → Matrix d d 𝕜} (hz : ∀ i, (z i).IsHermitian) (i : ι) (p : d → 𝕜) :
    ip (emb i p) (emb i p) + (C + 2) * ip (emb i p) (J *ᵥ emb i p - emb i p)
      + 2 * (n⁻¹ + 1) * ip (emb i (z i *ᵥ p)) (J *ᵥ emb i p - emb i p)
      - (n⁻¹ + 1) * ip (emb i (z i *ᵥ p)) (emb i (z i *ᵥ p)) - ip (J *ᵥ emb i p) (J *ᵥ emb i p)
      ≤ ip p (certG C n J z i *ᵥ p) := by
  set M := block J i i with hM
  have hMh : M.IsHermitian := by
    ext a b
    exact congrFun (congrFun hJ (a, i)) (b, i)
  set q := M *ᵥ p - p with hq
  have h1 : ∀ j ∈ univ.erase i, ip p ((block J i j * block J j i) *ᵥ p)
      = ip (comp j (J *ᵥ emb i p)) (comp j (J *ᵥ emb i p)) := fun j _ => by
    have h : block J i j = (block J j i)ᴴ := by
      ext a b
      exact (congrFun (congrFun hJ (a, i)) (b, j)).symm
    rw [comp_mulVec_emb, h, ← mulVec_mulVec, ip, ip, star_mulVec, ← dotProduct_mulVec]
  have h2 : ip p ((∑ j ∈ univ.erase i, block J i j * block J j i) *ᵥ p)
      = ∑ j ∈ univ.erase i, ip (comp j (J *ᵥ emb i p)) (comp j (J *ᵥ emb i p)) := by
    rw [← sum_congr rfl h1]
    simp only [sum_mulVec, ip, dotProduct_sum, map_sum]
  have h3 : ip p (certG C n J z i *ᵥ p) = C * ip p q
      + n⁻¹ * (2 * ip (z i *ᵥ p) q - ip (z i *ᵥ p) (z i *ᵥ p))
      - ∑ j ∈ univ.erase i, ip (comp j (J *ᵥ emb i p)) (comp j (J *ᵥ emb i p)) := by
    rw [← h2, certG]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, ip_sub_right, ip_add_right, ip_smul_right,
      ← mulVec_mulVec, one_mulVec, ip_mulVec (hz i) p, ← hM, hq, ip_mulVec hMh p]
    rw [ip_comm (M *ᵥ p) (z i *ᵥ p)]
    ring
  have h4 : ip (J *ᵥ emb i p) (J *ᵥ emb i p) = ip (p + q) (p + q)
      + ∑ j ∈ univ.erase i, ip (comp j (J *ᵥ emb i p)) (comp j (J *ᵥ emb i p)) := by
    rw [ip_split i, comp_mulVec_emb, hq, add_sub_cancel]
  have h5 : ∀ r, ip (emb i r) (J *ᵥ emb i p - emb i p) = ip r q := fun r => by
    rw [ip_emb, map_sub, comp_mulVec_emb, comp_emb, ite_eq_left rfl]
  have h6 : ∀ r t : d → 𝕜, ip (emb i r) (emb i t) = ip r t := fun r t => by
    rw [ip_emb, comp_emb, ite_eq_left rfl]
  have h7 := ip_self_nonneg (q - z i *ᵥ p)
  rw [h3, h4, h5, h5, h6, h6]
  simp only [ip_sub_right, ip_add_right, ip_comm (q - _), ip_comm (p + _)] at h7 ⊢
  rw [ip_comm q (z i *ᵥ p)] at h7
  rw [ip_comm q p]
  linarith

lemma certG_isHermitian (C n : ℝ) {J : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    {z : ι → Matrix d d 𝕜} (hz : ∀ i, (z i).IsHermitian) (i : ι) : (certG C n J z i).IsHermitian := by
  simp only [IsHermitian, certG, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_sum, conjTranspose_one, ← block_conjTranspose, hJ.eq, (hz i).eq,
    star_trivial]
  rw [add_comm (z i * _)]

omit [DecidableEq ι] in
lemma certHSH_isHermitian (C n : ℝ) {J X : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    (hX : X.IsHermitian) {z : ι → Matrix d d 𝕜} (hz : ∀ i, (z i).IsHermitian) (i : ι) :
    (certH C n z i * certS J X i * certH C n z i).IsHermitian := by
  simp only [IsHermitian, certH, certS, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_one, ← block_conjTranspose, hJ.eq, hX.eq, (hz i).eq, star_trivial,
    mul_assoc]

end

/-! ## The certificate in coordinates

For `p : d → 𝕜` the vectors are `v = emb i p`, `w = θ v`, `u = θ K v`, `h v = a v + (a - 1) w` and
`t = θ X h v`.
-/

section
variable {ι d 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {s : ℝ} {X : Matrix (d × ι) (d × ι) 𝕜} {E : Type*} [Fintype E] {x : E → ℝ}
  {Φ : (d × ι → 𝕜) →ₗ[ℝ] (E → ℝ)}

/-- The vector `w`. -/
noncomputable def vW (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p : d → 𝕜) : d × ι → 𝕜 :=
  emb i (opT s X i *ᵥ p)

/-- The vector `u`. -/
noncomputable def vU (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p : d → 𝕜) : d × ι → 𝕜 :=
  opTh s X *ᵥ (opK X *ᵥ emb i p)

/-- The vector `h v`. -/
noncomputable def vH (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p : d → 𝕜) : d × ι → 𝕜 :=
  cA s • emb i p + cAz s • vW s X i p

/-- The vector `t`. -/
noncomputable def vT (s : ℝ) (X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) (p : d → 𝕜) : d × ι → 𝕜 :=
  opTh s X *ᵥ (X *ᵥ vH s X i p)

/-- The relations between the coordinates. -/
structure IsCoord (s : ℝ) (x v w u t : E → ℝ) : Prop where
  h1 : ∑ e, (x e - 1) * v e ^ 2 = 0
  h2 : ∑ e, (x e - 1) * (v e * w e) = 0
  h3 : ∑ e, (x e - 1) * w e ^ 2 = 0
  hA : ∑ e, (cK (x e) * v e - u e - cNu s * (v e + w e)) ^ 2 ≤ (1 - cNu s) * ∑ e, cK (x e) * v e ^ 2
  i1 : ∑ e, (cK (x e) * v e * w e - v e * u e) = 0
  i2 : ∑ e, (cK (x e) * w e ^ 2 - w e * u e) = 0
  i3 : ∑ e, (cK (x e) * v e ^ 2 - cK (x e) * w e ^ 2 - cNu s * (v e + w e) ^ 2) = 0
  hB : 0 ≤ ∑ e, intB s (x e) (cK (x e)) (v e) (w e) (u e) (t e)

omit [Fintype E] in
lemma map_X (hφ : ∀ (φ : ℝ → ℝ) q e, Φ (cfc φ X *ᵥ q) e = φ (x e) * Φ q e) (hX : X.IsHermitian)
    (q : d × ι → 𝕜) (e : E) : Φ (X *ᵥ q) e = x e * Φ q e := by
  have := hφ id q e
  rwa [cfc_id ℝ X] at this

/-- The coordinates of the vectors `v`, `w`, `u`, `t` satisfy these relations. -/
lemma isCoord (hs0 : 0 < s) (hs1 : s < 1) (hcard : (Fintype.card ι : ℝ) * cNu s = 1)
    (hX : X.IsHermitian) (hX1 : ∀ i, block X i i = 1)
    (hΦ : ∀ p q, ip p q = ∑ e, Φ p e * Φ q e)
    (hφ : ∀ (φ : ℝ → ℝ) q e, Φ (cfc φ X *ᵥ q) e = φ (x e) * Φ q e) (i : ι) (p : d → 𝕜) :
    IsCoord s x (Φ (emb i p)) (Φ (vW s X i p)) (Φ (vU s X i p)) (Φ (vT s X i p)) := by
  have hXq := map_X hφ hX
  have hKq : ∀ q e, Φ (opK X *ᵥ q) e = cK (x e) * Φ q e := hφ cK
  have hK := opK_posSemidef X
  have hδ := block_posSemidef hK i
  have hu : ∀ q, ip (emb i q) (vU s X i p) = ip q (opT s X i *ᵥ (block (opK X) i i *ᵥ p)) :=
    fun q => by rw [ip_emb, vU, opTh, comp_blockDiagonal, comp_mulVec_emb]
  have hx : ∀ q r : d → 𝕜, ∑ e, (x e - 1) * (Φ (emb i q) e * Φ (emb i r) e) = 0 := fun q r => by
    have h := ip_unit hX1 i q r
    rw [hΦ, hΦ, ← sub_eq_zero, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun e _ => by rw [hXq]; ring
  refine ⟨?_, hx _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hx p p]
    exact sum_congr rfl fun e _ => by ring
  · rw [← hx (opT s X i *ᵥ p) (opT s X i *ᵥ p)]
    exact sum_congr rfl fun e _ => by rw [vW]; ring
  · have h := pinching_le hs0 hs1 hcard X i p _ rfl
    rw [hΦ, hΦ] at h
    simp only [map_sub, map_smul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hKq] at h
    convert h using 1
    · exact sum_congr rfl fun e _ => by rw [vU, vW]; ring
    · congr 1
      exact sum_congr rfl fun e _ => by ring
  · have h : ip (emb i p) (opK X *ᵥ vW s X i p) - ip (emb i p) (vU s X i p) = 0 := by
      rw [hu, vW, ← ip_block, sub_eq_zero]
      exact theta_comm hδ p p
    rw [hΦ, hΦ, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun e _ => by rw [hKq]; ring
  · have h : ip (vW s X i p) (opK X *ᵥ vW s X i p) - ip (vW s X i p) (vU s X i p) = 0 := by
      rw [vW, hu, ← ip_block, sub_eq_zero]
      exact theta_comm hδ _ p
    rw [hΦ, hΦ, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun e _ => by rw [hKq]; ring
  · have h : ip (emb i p) (opK X *ᵥ emb i p) - ip (vW s X i p) (opK X *ᵥ vW s X i p)
        - cNu s * ip (emb i p + vW s X i p) (emb i p + vW s X i p) = 0 := by
      rw [vW, ← ip_block, ← ip_block, ← map_add, ip_emb, comp_emb, ite_eq_left rfl]
      exact theta_id hs0 hs1 hδ p
    rw [hΦ, hΦ, hΦ, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun e _ => by rw [hKq, hKq, map_add, Pi.add_apply]; ring
  · have h := pinching_nonneg hs0 hs1 hX1 i p _ rfl
    change 0 ≤ ip (_ • X *ᵥ vH s X i p + _ - _ - _ • vW s X i p)
      (_ • X *ᵥ vH s X i p + _ - _ - _ • vW s X i p)
      - ip (_ *ᵥ (_ • X *ᵥ vH s X i p + _) - _ • vW s X i p)
          (_ *ᵥ (_ • X *ᵥ vH s X i p + _) - _ • vW s X i p)
      + _ * ip (vW s X i p) (_ *ᵥ vW s X i p) at h
    rw [mulVec_add, mulVec_smul, mulVec_smul] at h
    change 0 ≤ _ - ip (_ • vT s X i p + _ • vU s X i p - _) (_ • vT s X i p + _ • vU s X i p - _)
      + _ at h
    rw [hΦ, hΦ, hΦ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at h
    refine h.trans_eq (sum_congr rfl fun e _ => ?_)
    simp only [map_sub, map_smul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hKq, hXq]
    rw [intB, vH]
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The left side of (G) in coordinates. -/
lemma sum_intG_le (hs0 : 0 < s) (hcard : (Fintype.card ι : ℝ) * cNu s = 1)
    (hΦ : ∀ p q, ip p q = ∑ e, Φ p e * Φ q e)
    (hφ : ∀ (φ : ℝ → ℝ) q e, Φ (cfc φ X *ᵥ q) e = φ (x e) * Φ q e) (hZ : ∀ i, (opZ s X i).IsHermitian)
    (i : ι) (p : d → 𝕜) :
    ∑ e, intG s (cF s (x e)) (cK (x e)) (Φ (emb i p) e) (Φ (vW s X i p) e) (Φ (vU s X i p) e)
      ≤ ip p (certG ((1 + s) ^ 2) (Fintype.card ι - 1) (opJ s X) (opZ s X) i *ᵥ p) := by
  have hn : cNu s ≠ 0 := right_ne_zero_of_mul_eq_one hcard
  have hn1 := one_sub_cNu_pos s
  have hN : ((Fintype.card ι : ℝ) - 1)⁻¹ + 1 = (1 - cNu s)⁻¹ := by
    rw [eq_div_of_mul_eq hn hcard]
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (certG_ge _ _ (opJ_isHermitian s X) hZ i p)
  have hz : emb i (opZ s X i *ᵥ p) = (cNu s * (1 - cNu s) / s) • (emb i p + vW s X i p) := by
    rw [opZ, smul_mulVec, add_mulVec, one_mulVec, map_smul, map_add, vW]
  have hw : opTh s X *ᵥ emb i p = vW s X i p := by rw [opTh, blockDiagonal_mulVec_emb, vW]
  have hJ : opJ s X *ᵥ emb i p = cfc (cF s) X *ᵥ emb i p
      - (2 * cGam s) • (opK X *ᵥ vW s X i p + vU s X i p) := by rw [opJ_mulVec, hw, vU]
  have hKq : ∀ q e, Φ (opK X *ᵥ q) e = cK (x e) * Φ q e := hφ cK
  rw [hz, hJ, hN]
  simp only [hΦ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [map_sub, map_smul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hKq,
    hφ]
  rw [intG, cKap]
  field_simp

/-- The additional term in (T) in coordinates. -/
lemma sum_intT_eq (hs0 : 0 < s) (hcard : (Fintype.card ι : ℝ) * cNu s = 1)
    (hX : X.IsHermitian) (hΦ : ∀ p q, ip p q = ∑ e, Φ p e * Φ q e)
    (hφ : ∀ (φ : ℝ → ℝ) q e, Φ (cfc φ X *ᵥ q) e = φ (x e) * Φ q e) (hZ : ∀ i, (opZ s X i).IsHermitian)
    (i : ι) (p : d → 𝕜) :
    ∑ e, intT s (x e) (cF s (x e)) (cK (x e)) (Φ (emb i p) e) (Φ (vW s X i p) e) (Φ (vU s X i p) e)
        (Φ (vT s X i p) e)
      = ∑ e, intG s (cF s (x e)) (cK (x e)) (Φ (emb i p) e) (Φ (vW s X i p) e) (Φ (vU s X i p) e)
        + (1 + s) ^ 2 * ip p ((certH ((1 + s) ^ 2) (Fintype.card ι - 1) (opZ s X) i * certS (opJ s X) X i
          * certH ((1 + s) ^ 2) (Fintype.card ι - 1) (opZ s X) i) *ᵥ p) := by
  have hn : cNu s ≠ 0 := right_ne_zero_of_mul_eq_one hcard
  have hn1 := one_sub_cNu_pos s
  have hK := (opK_posSemidef X).1
  set H := certH ((1 + s) ^ 2) (Fintype.card ι - 1) (opZ s X) i with hH
  have hHh : H.IsHermitian := by
    rw [IsHermitian, hH, certH, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
      (hZ i).eq]
  have hv : emb i (H *ᵥ p) = vH s X i p := by
    have h : (((Fintype.card ι : ℝ) - 1) * (1 + s) ^ 2)⁻¹ * (cNu s * (1 - cNu s) / s) = cAz s := by
      rw [eq_div_of_mul_eq hn hcard]
      have h3 : 1 / cNu s - 1 = (1 - cNu s) / cNu s := by field_simp
      have h4 : ((1 - cNu s) / cNu s * (1 + s) ^ 2)⁻¹ * (cNu s * (1 - cNu s) / s)
          = cNu s ^ 2 / ((1 + s) ^ 2 * s) := by field_simp
      rw [h3, h4]
      unfold cAz cNu
      field_simp
      ring
    have h2 : cA s = 1 + cAz s := by unfold cA cAz; field_simp; ring
    rw [hH, certH, opZ, smul_smul, h, add_mulVec, smul_mulVec, add_mulVec, one_mulVec, vH, vW, h2]
    simp only [map_add, map_smul]
    module
  have hS : ip p ((H * certS (opJ s X) X i * H) *ᵥ p) = ip (vH s X i p) (vH s X i p)
      - ip (X *ᵥ vH s X i p) (cfc (cF s) X *ᵥ (X *ᵥ vH s X i p))
      + 4 * cGam s * ip (opK X *ᵥ (X *ᵥ vH s X i p)) (vT s X i p) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec hHh, certS, sub_mulVec, one_mulVec, ip_sub_right,
      ip_block, hv, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec hX, opJ_mulVec, ip_sub_right,
      ip_smul_right, ip_add_right, ip_mulVec hK, ip_mulVec (opTh_isHermitian s X) (X *ᵥ _), vT,
      ip_comm (opTh s X *ᵥ _), ← hv, ip_emb, comp_emb, ite_eq_left rfl]
    ring
  have hKq : ∀ q e, Φ (opK X *ᵥ q) e = cK (x e) * Φ q e := hφ cK
  have hXq := map_X hφ hX
  rw [hS]
  simp only [hΦ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [intT]
  simp only [hKq, hφ, hXq]
  rw [vH]
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end

end PairErrors.Spectral

namespace PairErrors

open Spectral

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- **The certificate.** If the two real forms are nonnegative on `[0, N]`, then `J = opJ s X` and
`z = opZ s X` satisfy the inequalities (G) and (T). -/
theorem exists_certificate {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcard : (Fintype.card ι : ℝ) * cNu s = 1)
    (hfG : ∀ x, 0 ≤ x → x * cNu s ≤ 1 → ∀ v w u,
      0 ≤ formG s (-5 * cNu s ^ 2 * s) x (cF s x) (cK x) v w u)
    (hfT : ∀ x, 0 ≤ x → x * cNu s ≤ 1 → ∀ v w u z, 0 ≤ formT s x (cF s x) (cK x) v w u z)
    {X : Matrix (d × ι) (d × ι) 𝕜} (hX : X.PosSemidef) (hX1 : ∀ i, block X i i = 1) :
    ∃ (J : Matrix (d × ι) (d × ι) 𝕜) (z : ι → Matrix d d 𝕜), J.IsHermitian ∧
      (∀ i, (z i).PosSemidef) ∧
      (∀ i, (certG ((1 + s) ^ 2) (Fintype.card ι - 1) J z i).PosSemidef) ∧
      ∀ i, ((1 + s) ^ 2 • (certH ((1 + s) ^ 2) (Fintype.card ι - 1) z i * certS J X i
        * certH ((1 + s) ^ 2) (Fintype.card ι - 1) z i)
        + certG ((1 + s) ^ 2) (Fintype.card ι - 1) J z i).PosSemidef := by
  have hZ := opZ_posSemidef hs0 hs1 X
  have hG := certG_isHermitian ((1 + s) ^ 2) (Fintype.card ι - 1) (opJ_isHermitian s X) fun i => (hZ i).1
  obtain ⟨x, Φ, hΦ, hφ, hx⟩ := exists_coords hX.1
  have hx0 : ∀ e, 0 ≤ x e := fun e => by
    obtain ⟨q, -, hq⟩ := hx e
    exact hq ▸ ip_nonneg hX q
  have hx1 : ∀ e, x e * cNu s ≤ 1 := fun e => by
    obtain ⟨q, hq1, hq⟩ := hx e
    have h := eigenvalue_le hX hX1 q
    rw [hq1, hq, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (cNu_pos hs0 hs1).le).trans hcard.le
  refine ⟨opJ s X, opZ s X, opJ_isHermitian s X, hZ, fun i => posSemidef_of_ip (hG i) fun p => ?_,
    fun i => posSemidef_of_ip (.add (.smul ?_ (.all _)) (hG i)) fun p => ?_⟩
  · obtain ⟨h1, h2, h3, hA, i1, i2, i3, -⟩ := isCoord hs0 hs1 hcard hX.1 hX1 hΦ hφ i p
    exact (sum_nonneg fun e _ => hfG _ (hx0 e) (hx1 e) _ _ _).trans
      ((sum_formG_le hs0 hs1 _ h1 h2 h3 hA i1 i2 i3).trans
        (sum_intG_le hs0 hcard hΦ hφ (fun i => (hZ i).1) i p))
  · exact certHSH_isHermitian _ _ (opJ_isHermitian s X) hX.1 (fun i => (hZ i).1) i
  · obtain ⟨h1, h2, h3, hA, i1, i2, i3, hB⟩ := isCoord hs0 hs1 hcard hX.1 hX1 hΦ hφ i p
    have h := sum_formT_le (f := fun e => cF s (x e)) hs0 hs1 h1 h2 h3 hA i1 i2 i3 hB
    rw [sum_intT_eq hs0 hcard hX.1 hΦ hφ (fun i => (hZ i).1)] at h
    rw [add_mulVec, smul_mulVec, ip_add_right, ip_smul_right]
    have h4 := sum_intG_le hs0 hcard hΦ hφ (fun i => (hZ i).1) i p
    have h5 := (sum_nonneg fun e _ => hfT _ (hx0 e) (hx1 e) _ _ _ _).trans h
    linarith

end PairErrors
