/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBound
import PairLyapunov

/-!
# The pretty good measurement

The bound `u / (1 + u)` for the pretty good measurement when every `A i` is positive definite.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The pretty good measurement `S^(-1/2) A i S^(-1/2)`, `S = ∑ A i`. We use it only when `S` is
positive definite. -/
noncomputable def pgm (A : ι → Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  (CFC.sqrt (∑ j, A j))⁻¹ * A i * (CFC.sqrt (∑ j, A j))⁻¹

omit [Fintype ι] [LinearOrder ι] in
lemma posDef_sqrt {S : Matrix d d 𝕜} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit (CFC.sqrt_nonneg _).posSemidef).mpr ?_
  have h : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  exact isUnit_of_mul_isUnit_left (h ▸ hS.isUnit)

omit [LinearOrder ι] in
lemma isMeasurement_pgm {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef)
    (hS : (∑ i, A i).PosDef) : IsMeasurement (pgm A) := by
  have hT := posDef_sqrt hS
  have hTT : CFC.sqrt (∑ i, A i) * CFC.sqrt (∑ i, A i) = ∑ i, A i :=
    CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt (∑ i, A i)).det := (isUnit_iff_isUnit_det _).mp hT.isUnit
  refine ⟨fun i => ?_, ?_⟩
  · have := (hA i).conjTranspose_mul_mul_same (CFC.sqrt (∑ i, A i))⁻¹
    rwa [hT.inv.isHermitian.eq] at this
  · simp only [pgm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    nth_rw 2 [← hTT]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]

section blocks

/-- The block `(i, j)` of a matrix on `ι × d`. -/
def blk (M : Matrix (ι × d) (ι × d) 𝕜) (i j : ι) : Matrix d d 𝕜 := .of fun a b => M (i, a) (j, b)

/-- The matrix on `ι × d` with given blocks. -/
def ofBlk (f : ι → ι → Matrix d d 𝕜) : Matrix (ι × d) (ι × d) 𝕜 := .of fun x y => f x.1 y.1 x.2 y.2

omit [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜] in
@[simp] lemma blk_ofBlk (f : ι → ι → Matrix d d 𝕜) (i j : ι) : blk (ofBlk f) i j = f i j := rfl

omit [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜] in
lemma ext_blk {M N : Matrix (ι × d) (ι × d) 𝕜} (h : ∀ i j, blk M i j = blk N i j) : M = N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (h i j) a) b

omit [LinearOrder ι] [DecidableEq d] in
lemma blk_mul (M N : Matrix (ι × d) (ι × d) 𝕜) (i j : ι) :
    blk (M * N) i j = ∑ k, blk M i k * blk N k j := by
  ext a b
  simp [blk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] in
lemma blk_conjTranspose (M : Matrix (ι × d) (ι × d) 𝕜) (i j : ι) : blk Mᴴ i j = (blk M j i)ᴴ := rfl

omit [LinearOrder ι] [DecidableEq d] in
lemma rtr_blk (M : Matrix (ι × d) (ι × d) 𝕜) : rtr M = ∑ i, rtr (blk M i i) := by
  simp [rtr, Matrix.trace, blk, Fintype.sum_prod_type]

omit [LinearOrder ι] in
omit [DecidableEq d] in
lemma rtr_mul_blk (M N : Matrix (ι × d) (ι × d) 𝕜) :
    rtr (M * N) = ∑ i, ∑ j, rtr (blk M i j * blk N j i) := by
  rw [rtr_blk]; simp only [blk_mul, rtr_sum]

/-- The block diagonal matrix with blocks `p i`. -/
def diagBlk (p : ι → Matrix d d 𝕜) : Matrix (ι × d) (ι × d) 𝕜 :=
  ofBlk fun i j => if i = j then p i else 0

lemma blk_diagBlk_mul (p : ι → Matrix d d 𝕜) (M : Matrix (ι × d) (ι × d) 𝕜) (i j : ι) :
    blk (diagBlk p * M) i j = p i * blk M i j := by
  simp [blk_mul, diagBlk, ite_mul]

lemma blk_mul_diagBlk (p : ι → Matrix d d 𝕜) (M : Matrix (ι × d) (ι × d) 𝕜) (i j : ι) :
    blk (M * diagBlk p) i j = blk M i j * p j := by
  simp [blk_mul, diagBlk, mul_ite]

lemma diagBlk_posDef {p : ι → Matrix d d 𝕜} (hp : ∀ i, (p i).PosDef) : (diagBlk p).PosDef := by
  have fac (k : ι) : ∃ W : Matrix d d 𝕜, p k = Wᴴ * W := by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp k).posSemidef.nonneg
    exact ⟨R, by rw [hR, star_eq_conjTranspose]⟩
  choose W hW using fac
  have h1 : (diagBlk p).PosSemidef := by
    have : diagBlk p = (diagBlk W)ᴴ * diagBlk W := by
      refine ext_blk fun i j => ?_
      rw [blk_mul_diagBlk, blk_conjTranspose]
      by_cases h : i = j
      · subst h; simp [diagBlk, hW]
      · simp [diagBlk, h, Ne.symm h]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  refine h1.posDef_iff_isUnit.mpr ?_
  refine IsUnit.of_mul_eq_one (diagBlk fun i => (p i)⁻¹) (ext_blk fun i j => ?_)
  rw [blk_diagBlk_mul]
  by_cases h : i = j
  · subst h
    have hu : IsUnit (p i).det := (isUnit_iff_isUnit_det _).mp (hp i).isUnit
    simp only [diagBlk, blk_ofBlk, ite_true, mul_nonsing_inv _ hu]
    ext a b; simp [blk, Matrix.one_apply]
  · simp only [diagBlk, blk_ofBlk, h, ite_false, Matrix.mul_zero]
    ext a b; simp [blk, h]

end blocks

/-- The optimisation in the scalars for the pretty good measurement. -/
lemma scalar_step' {n p t r X : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hpn : p ≤ n / 2)
    (ht : 0 < t) (ht1 : t ^ 2 ≤ 1) (hr : t ^ 2 ≤ r) (hX : (1 + r) / 2 ≤ t * X)
    (h : ∀ a : ℝ, 0 < a → ∀ β : ℝ, 0 ≤ β →
      β * (X - t) ≤ p + (1 - a) ^ 2 / (4 * a) * n + a * β ^ 2 * (r - t ^ 2)) :
    1 - t ^ 2 ≤ tradeoff n p := by
  have hκ : ∀ a : ℝ, 0 < a → 0 ≤ (1 - a) ^ 2 / (4 * a) * n := fun a ha => by positivity
  set e := 1 - t ^ 2 with he
  have he0 : 0 ≤ e := by linarith
  have hY0 : 0 ≤ r - t ^ 2 := by linarith
  have hXt : (e + (r - t ^ 2)) / 2 ≤ t * (X - t) := by rw [he]; nlinarith
  have hXt0 : 0 ≤ X - t := by
    by_contra hc
    nlinarith [mul_neg_of_pos_of_neg ht (not_le.mp hc)]
  refine scalar_step (K := 1 / t) hn hpn he0 ht (by field_simp; exact le_rfl) (by linarith)
    fun a ha β => ?_
  have hKt : 1 / t - t = e / t := by rw [he]; field_simp
  rw [hKt]
  rcases lt_or_ge β 0 with hβ | hβ
  · have : β * (e / t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ.le (by positivity)
    have := hκ a ha
    have : 0 ≤ a * β ^ 2 * e := by positivity
    linarith
  rcases hY0.eq_or_lt with hY | hY
  · -- then `X - t` vanishes, and so does `e`
    have h0 : X - t ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := h 1 one_pos ((p + 1) / (X - t)) (by positivity)
      rw [← hY, div_mul_cancel₀ _ hc.ne'] at this
      norm_num at this
    have h1 : X - t = 0 := le_antisymm h0 hXt0
    rw [h1, ← hY] at hXt
    have h2 : e = 0 := by linarith
    rw [h2]
    have := hκ a ha
    simp only [zero_div, mul_zero, add_zero]
    linarith
  set c := √(e / (r - t ^ 2)) with hc
  have hc2 : c ^ 2 = e / (r - t ^ 2) := Real.sq_sqrt (by positivity)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h1 := h a ha (c * β) (by positivity)
  have h2 : a * (c * β) ^ 2 * (r - t ^ 2) = a * β ^ 2 * e := by
    rw [mul_pow, hc2]; field_simp
  rw [h2] at h1
  refine le_trans ?_ h1
  have h3 : e / t ≤ c * (X - t) := by
    rw [div_le_iff₀ ht]
    have h4 : e = c ^ 2 * (r - t ^ 2) := by rw [hc2]; field_simp
    have h5 : c * ((e + (r - t ^ 2)) / 2) ≤ c * (t * (X - t)) := by gcongr
    have h6 : e ≤ c * ((e + (r - t ^ 2)) / 2) := by
      have : c * ((e + (r - t ^ 2)) / 2) - e = (r - t ^ 2) * c * (c - 1) ^ 2 / 2 := by
        rw [h4]; ring
      have : 0 ≤ (r - t ^ 2) * c * (c - 1) ^ 2 / 2 := by positivity
      linarith
    linarith
  calc β * (e / t) ≤ β * (c * (X - t)) := by gcongr
    _ = c * β * (X - t) := by ring

section main

variable {A : ι → Matrix d d 𝕜}

/-- The bound for the pretty good measurement when every `A i` is positive definite. -/
theorem pgm_bound_posDef (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosDef)
    (h1 : ∑ i, rtr (A i) = 1) :
    measError A (pgm A) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hA' : ∀ i, (A i).PosSemidef := fun i => (hA i).posSemidef
  have hS : (∑ i, A i).PosDef := posDef_sum univ_nonempty fun i _ => hA i
  set T := CFC.sqrt (∑ i, A i) with hT
  have hTpd : T.PosDef := posDef_sqrt hS
  have hTT : T * T = ∑ i, A i := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hu : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hTpd.isUnit
  have hTi : (T⁻¹)ᴴ = T⁻¹ := hTpd.inv.isHermitian.eq
  set p : ι → Matrix d d 𝕜 := fun i => CFC.sqrt (A i) with hp
  have hppd (i : ι) : (p i).PosDef := posDef_sqrt (hA i)
  have hpp (i : ι) : p i * p i = A i := CFC.sqrt_mul_sqrt_self _ (hA' i).nonneg
  have hpH (i : ι) : (p i)ᴴ = p i := (hppd i).isHermitian.eq
  set P := diagBlk p with hP
  have hPpd : P.PosDef := diagBlk_posDef hppd
  set Q : Matrix (ι × d) (ι × d) 𝕜 := ofBlk fun i j => p i * T⁻¹ * p j with hQ
  have hQpsd : Q.PosSemidef := by
    obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hTpd.inv.posSemidef.nonneg
    rw [star_eq_conjTranspose] at hW
    let V : Matrix d (ι × d) 𝕜 := .of fun a y => (W * p y.1) a y.2
    have : Q = Vᴴ * V := by
      refine ext_blk fun i j => ?_
      have : blk (Vᴴ * V) i j = (W * p i)ᴴ * (W * p j) := by
        ext a b; rfl
      rw [this, hQ, blk_ofBlk, conjTranspose_mul, hpH, hW]
      simp only [Matrix.mul_assoc]
    rw [this]; exact posSemidef_conjTranspose_mul_self V
  have hQQ (i j : ι) : blk (Q * Q) i j = p i * p j := by
    rw [blk_mul]
    have : ∀ k, blk Q i k * blk Q k j = p i * T⁻¹ * A k * (T⁻¹ * p j) := fun k => by
      rw [hQ, blk_ofBlk, blk_ofBlk, ← hpp k]; simp only [Matrix.mul_assoc]
    simp only [this]
    rw [← sum_mul, ← mul_sum, ← hTT]
    calc p i * T⁻¹ * (T * T) * (T⁻¹ * p j) = p i * (T⁻¹ * T) * (T * T⁻¹) * p j := by
          simp only [Matrix.mul_assoc]
      _ = p i * p j := by
          rw [nonsing_inv_mul T hu, mul_nonsing_inv T hu, Matrix.mul_one, Matrix.mul_one]
  have hQQ1 : rtr (Q * Q) = 1 := by
    rw [rtr_blk, ← h1]; exact sum_congr rfl fun i _ => by rw [hQQ, hpp]
  obtain ⟨R, hR, hL⟩ := exists_lyapunov hPpd hQpsd
  have hRH (i j : ι) : (blk R i j)ᴴ = blk R j i := by
    rw [← blk_conjTranspose, hR.isHermitian.eq]
  set t := rtr (Q * P) with ht
  -- `t` as a sum over the diagonal blocks
  have ht1 : t = ∑ i, rtr (blk Q i i * p i) := by
    rw [ht, rtr_blk]; exact sum_congr rfl fun i _ => by rw [blk_mul_diagBlk]
  have ht2 : t = ∑ i, rtr (p i * (p i * blk R i i)) := by
    have h : ∀ i, blk R i i * p i + p i * blk R i i = (2 : ℝ) • blk Q i i := fun i => by
      rw [← blk_mul_diagBlk, ← blk_diagBlk_mul]
      exact congrArg (fun M => blk M i i) hL
    rw [ht1]
    refine sum_congr rfl fun i _ => ?_
    have h' := congrArg (fun M => rtr (M * p i)) (h i)
    simp only [Matrix.add_mul, rtr_add, smul_mul_assoc, rtr_smul] at h'
    have e1 : rtr (blk R i i * p i * p i) = rtr (p i * (p i * blk R i i)) := by
      rw [Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc]
    have e2 : rtr (p i * blk R i i * p i) = rtr (p i * (p i * blk R i i)) := rtr_mul_comm _ _
    rw [e1, e2] at h'
    linarith
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne (rtr_mul_nonneg' hQpsd hPpd.posSemidef) fun h0 => ?_
    obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQpsd.nonneg
    rw [star_eq_conjTranspose] at hW
    have h2 : rtr (Wᴴᴴ * P * Wᴴ) = 0 := by
      rw [h0, ht, hW, conjTranspose_conjTranspose, rtr_mul_comm, ← Matrix.mul_assoc]
    have h3 : Wᴴ = 0 := eq_zero_of_rtr hPpd h2
    rw [hW, h3] at hQQ1
    simp at hQQ1
  have hnp : ∑ i, nsq (p i) = 1 := by
    rw [← h1]; exact sum_congr rfl fun i _ => by rw [nsq, hpH, hpp]
  have hsucc : 1 - measError A (pgm A) = ∑ i, nsq (blk Q i i) := by
    have : ∀ i, nsq (blk Q i i) = rtr (A i * pgm A i) := fun i => by
      have e : (blk Q i i)ᴴ * blk Q i i = p i * (T⁻¹ * A i * T⁻¹ * p i) := by
        rw [hQ, blk_ofBlk]
        simp only [conjTranspose_mul, hpH, hTi]
        rw [← hpp i]; simp only [Matrix.mul_assoc]
      rw [nsq, e, rtr_mul_comm, Matrix.mul_assoc, hpp, rtr_mul_comm, pgm, ← hT]
    simp only [this, measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib, h1]
    ring
  have hQiH (i : ι) : (blk Q i i)ᴴ = blk Q i i := by
    rw [← blk_conjTranspose, hQpsd.isHermitian.eq]
  have htQ : t ^ 2 ≤ 1 - measError A (pgm A) := by
    rw [hsucc, ht1, ← mul_one (∑ i, nsq (blk Q i i)), ← hnp]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => nsq_nonneg _) (fun i _ => nsq_nonneg _)
      fun i _ => ?_
    have := rtr_mul_sq_le (blk Q i i) (p i)
    rwa [hQiH] at this
  have hdiag : t ^ 2 ≤ ∑ i, nsq (p i * blk R i i) := by
    rw [ht2, ← one_mul (∑ i, nsq (p i * blk R i i)), ← hnp]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => nsq_nonneg _) (fun i _ => nsq_nonneg _)
      fun i _ => ?_
    have := rtr_mul_sq_le (p i) (p i * blk R i i)
    rwa [hpH] at this
  have hr : rtr (P * P * (R * R)) = ∑ i, ∑ j, nsq (p i * blk R i j) := by
    have : rtr (P * P * (R * R)) = rtr (P * R * (P * R)ᴴ) := by
      rw [conjTranspose_mul, hR.isHermitian.eq, hPpd.isHermitian.eq,
        show P * P * (R * R) = P * (P * R * R) by simp only [Matrix.mul_assoc], rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_blk]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [blk_conjTranspose, blk_diagBlk_mul, nsq_comm]
  have hrd : ∑ i, nsq (p i * blk R i i) ≤ rtr (P * P * (R * R)) := by
    rw [hr]
    exact sum_le_sum fun i _ =>
      single_le_sum (f := fun j => nsq (p i * blk R i j)) (fun j _ => nsq_nonneg _) (mem_univ i)
  have herr : 0 ≤ measError A (pgm A) := measError_nonneg hA' (isMeasurement_pgm hA' hS)
  have hfin := scalar_step' hn (pairSum_nonneg hA') (pairSum_le hA' h1) ht0 (by linarith)
    (hdiag.trans hrd) (lyapunov_ineq hPpd.posSemidef hQpsd hR hL hQQ1 ht0) fun a ha β hβ => ?_
  · linarith
  -- the bounds for the pairs
  have hpair (i j : ι) : β * (rtr (blk R j i * (p i * p j)) + rtr (blk R i j * (p j * p i))) ≤
      pairError (A i) (A j) + (1 - a) ^ 2 / (4 * a) * (rtr (A i) + rtr (A j)) +
        a * β ^ 2 * (nsq (p i * blk R i j) + nsq (p j * blk R j i)) := by
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    refine le_pairError fun M hM => ?_
    have h := test_lower ha (p i) (p j) (β • blk R i j) hM
    have hs : rtr (blk R i j * (p j * p i)) = rtr (blk R j i * (p i * p j)) := by
      rw [← rtr_conjTranspose]
      simp only [conjTranspose_mul, hpH, hRH]
      rw [rtr_mul_comm]
    have e (Z : Matrix d d 𝕜) : nsq (β • Z) = β ^ 2 * nsq Z := by
      rw [nsq, nsq, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, rtr_smul,
        rtr_smul]; ring
    rw [hpH, hpH, hpp, hpp, conjTranspose_smul, star_trivial, hRH, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, rtr_smul, e, e, Matrix.mul_assoc] at h
    have e4 : nsq (p i) = rtr (A i) := by rw [nsq, hpH, hpp]
    have e5 : nsq (p j) = rtr (A j) := by rw [nsq, hpH, hpp]
    rw [e4, e5] at h
    rw [hs]
    linarith
  have h := sum_le_sum fun q (_ : q ∈ pairs ι) => hpair q.1 q.2
  simp only [sum_add_distrib (f := fun p : ι × ι => _ + _), sum_add_distrib, ← mul_sum] at h
  have s1 := sum_pairs_symm fun i j => rtr (blk R j i * (p i * p j))
  have s2 := sum_pairs_symm fun i _ => rtr (A i)
  have s3 := sum_pairs_symm fun i j => nsq (p i * blk R i j)
  simp only [sum_add_distrib] at s1 s2 s3
  rw [s1, s2, s3, ← hr] at h
  have t1 : ∑ i, ∑ j, rtr (blk R j i * (p i * p j)) = rtr (Q * Q * R) := by
    rw [rtr_mul_blk]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hQQ, rtr_mul_comm]
  have t2 : ∑ i, rtr (blk R i i * (p i * p i)) = t := by
    rw [ht2]
    exact sum_congr rfl fun i _ => by rw [rtr_mul_comm, Matrix.mul_assoc]
  have t3 : ∑ i, ∑ _j : ι, rtr (A i) = Fintype.card ι := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1, mul_one]
  rw [t1, t2, t3, h1] at h
  refine h.trans ?_
  have : a * β ^ 2 * (rtr (P * P * (R * R)) - ∑ i, nsq (p i * blk R i i)) ≤
      a * β ^ 2 * (rtr (P * P * (R * R)) - t ^ 2) := by gcongr
  rw [pairSum]
  linarith

end main

end PairErrors
