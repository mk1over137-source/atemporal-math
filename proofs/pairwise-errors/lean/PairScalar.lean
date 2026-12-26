/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairSums

/-!
# The bound when `∑ A i ^ 2` is invertible

The two Cauchy-Schwarz inequalities for `T = √(∑ A i ^ 2)` and the choice of the scalars.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜} {T : Matrix d d 𝕜}

/-- `u / (1 + u)` with `u = 4 p (1 - p / n)`. -/
noncomputable def tradeoff (n p : ℝ) : ℝ :=
  4 * p * (1 - p / n) / (1 + 4 * p * (1 - p / n))

omit [Fintype ι] [LinearOrder ι] in
/-- `(tr S)² ≤ tr (S T⁻¹ S) · tr T`. -/
lemma sq_rtr_le {S : Matrix d d 𝕜} (hS : S.PosSemidef) (hT : T.PosDef) :
    rtr S ^ 2 ≤ rtr (S * T⁻¹ * S) * rtr T := by
  have hu : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT.isUnit
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hQ
  have h := rtr_mul_sq_le (Q * S) (Q * T)
  have e (U V : Matrix d d 𝕜) (hU : Uᴴ = U) : (Q * U)ᴴ * (Q * V) = U * T⁻¹ * V := by
    rw [conjTranspose_mul, hU, hQ]; simp only [Matrix.mul_assoc]
  rw [nsq, nsq, e _ _ hS.isHermitian.eq, e _ _ hS.isHermitian.eq, e _ _ hT.isHermitian.eq,
    Matrix.mul_assoc S, nonsing_inv_mul T hu, mul_nonsing_inv T hu, Matrix.mul_one,
    Matrix.one_mul] at h
  exact h

omit [LinearOrder ι] in
/-- `(tr T)² ≤` success of the measurement. -/
lemma sq_rtr_T_le (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) (hT : T.PosDef)
    (hTA : T * T = ∑ i, A i * A i) : rtr T ^ 2 ≤ 1 - measError A (quadMeas A T) := by
  have hu : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT.isUnit
  have hTi : T⁻¹ᴴ = T⁻¹ := hT.inv.isHermitian.eq
  have h2 : 1 - measError A (quadMeas A T) = (∑ i, rtr (A i)) * ∑ i, rtr (A i * quadMeas A T i) := by
    simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib, h1]; ring
  have h3 : rtr T = ∑ i, rtr (T⁻¹ * (A i * A i)) := by
    rw [← rtr_sum, ← mul_sum, ← hTA, ← Matrix.mul_assoc, nonsing_inv_mul T hu, Matrix.one_mul]
  rw [h2, h3]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => rtr_nonneg (hA i))
    (fun i _ => rtr_mul_nonneg (hA i) ((isMeasurement_quadMeas hA hT hTA).posSemidef i)) fun i _ => ?_
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  rw [star_eq_conjTranspose] at hR
  have h := rtr_mul_sq_le Rᴴ (A i * T⁻¹ * Rᴴ)
  have e1 : rtr (Rᴴᴴ * (A i * T⁻¹ * Rᴴ)) = rtr (T⁻¹ * (A i * A i)) := by
    rw [conjTranspose_conjTranspose, rtr_mul_comm, Matrix.mul_assoc, ← hR, Matrix.mul_assoc,
      rtr_mul_comm, Matrix.mul_assoc]
  have e2 : nsq Rᴴ = rtr (A i) := by rw [nsq_conjTranspose, nsq, ← hR]
  have e3 : nsq (A i * T⁻¹ * Rᴴ) = rtr (A i * quadMeas A T i) := by
    rw [nsq_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hTi, (hA i).isHermitian.eq]
    have : A i * T⁻¹ * Rᴴ * (R * (T⁻¹ * A i)) = A i * T⁻¹ * (A i * (T⁻¹ * A i)) := by
      rw [show A i * (T⁻¹ * A i) = Rᴴ * R * (T⁻¹ * A i) by rw [← hR]]
      simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm, quadMeas]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, e3] at h
  exact h

/-- The optimisation in the scalars `a` and `β`. -/
lemma scalar_step {n p e K t : ℝ} (hn : 0 < n) (hpn : p ≤ n / 2) (he : 0 ≤ e)
    (ht : 0 < t) (hK : 1 ≤ K * t) (hte : t ^ 2 ≤ 1 - e)
    (h : ∀ a : ℝ, 0 < a → ∀ β : ℝ, β * (K - t) ≤ p + (1 - a) ^ 2 / (4 * a) * n + a * β ^ 2 * e) :
    e ≤ tradeoff n p := by
  set s := 1 - e with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hte
  have hr : 0 < √s := Real.sqrt_pos.mpr hs0
  have hrs : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have htr : t ≤ √s := Real.le_sqrt_of_sq_le hte
  -- `K - t ≥ e / √s`
  have hKt : e / √s ≤ K - t := by
    have h1 : 1 / √s ≤ K := by
      rw [div_le_iff₀ hr]
      have : 0 < K := by
        by_contra hK0
        nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hK0)) ht.le]
      nlinarith
    have h2 : e / √s = 1 / √s - √s := by
      field_simp
      rw [hrs]; ring
    linarith
  -- the bound on the odds for every `a`
  have key : ∀ a : ℝ, 0 < a → e / s ≤ 4 * a * p + n * (1 - a) ^ 2 := by
    intro a ha
    have h1 := h a ha (1 / (2 * a * √s))
    have h2 : 1 / (2 * a * √s) * (e / √s) ≤ 1 / (2 * a * √s) * (K - t) :=
      mul_le_mul_of_nonneg_left hKt (by positivity)
    have h3 : 1 / (2 * a * √s) * (e / √s) = e / s / (2 * a) := by
      have : 1 / (2 * a * √s) * (e / √s) = e / √s ^ 2 / (2 * a) := by field_simp
      rw [this, hrs]
    have h4 : a * (1 / (2 * a * √s)) ^ 2 * e = e / s / (4 * a) := by
      have : a * (1 / (2 * a * √s)) ^ 2 * e = e / √s ^ 2 / (4 * a) := by field_simp; ring
      rw [this, hrs]
    rw [h4] at h1
    rw [h3] at h2
    have h5 : e / s / (2 * a) - e / s / (4 * a) ≤ p + (1 - a) ^ 2 / (4 * a) * n := by linarith
    have h6 : e / s / (2 * a) - e / s / (4 * a) = e / s / (4 * a) := by field_simp; ring
    rw [h6, div_le_iff₀ (by positivity)] at h5
    calc e / s ≤ _ := h5
      _ = _ := by field_simp
  -- choose `a = 1 - 2 p / n`, by a limit if this is zero
  have hodds : e / s ≤ 4 * p * (1 - p / n) := by
    have hlim : Tendsto (fun x : ℝ => 4 * (1 - 2 * p / n + x) * p + n * (1 - (1 - 2 * p / n + x)) ^ 2)
        (𝓝[>] 0) (𝓝 (4 * (1 - 2 * p / n + 0) * p + n * (1 - (1 - 2 * p / n + 0)) ^ 2)) := by
      refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
      fun_prop
    have h0 : 0 ≤ 1 - 2 * p / n := by
      rw [sub_nonneg, div_le_one hn]; linarith
    have := ge_of_tendsto hlim (b := e / s) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact key _ (by have : (0 : ℝ) < x := hx; linarith))
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hu : 0 ≤ 4 * p * (1 - p / n) := le_trans (by positivity) hodds
  rw [tradeoff, le_div_iff₀ (by linarith)]
  rw [div_le_iff₀ hs0, hs] at hodds
  linarith

/-- The bound when `∑ A i ^ 2` is invertible. -/
theorem quadMeas_bound (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) (hT : T.PosDef) (hTA : T * T = ∑ i, A i * A i) :
    measError A (quadMeas A T) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hS : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => hA i
  have hM := isMeasurement_quadMeas hA hT hTA
  have hne : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [rtr, Matrix.trace] at h1
  have ht : 0 < rtr T := (RCLike.pos_iff.mp hT.trace_pos).1
  have hp : pairSum A ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
    have h := sum_le_sum fun p (_ : p ∈ pairs ι) => pairError_le_half (hA p.1) (hA p.2)
    rw [← sum_div, sum_pairs_symm fun i _ => rtr (A i)] at h
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1, mul_one] at h
    exact h
  refine scalar_step (K := rtr ((∑ i, A i) * T⁻¹ * ∑ i, A i)) hn hp ?_ ht
    ?_ (sq_rtr_T_le hA h1 hT hTA) fun a ha β => ?_
  · refine sum_nonneg fun i _ => rtr_mul_nonneg (hA i) ?_
    have : 1 - quadMeas A T i = ∑ j ∈ univ.erase i, quadMeas A T j := by
      rw [← hM.sum_eq_one, ← add_sum_erase univ _ (mem_univ i)]; abel
    rw [this]
    exact posSemidef_sum _ fun j _ => hM.posSemidef j
  · have := sq_rtr_le hS hT
    rwa [rtr_sum, h1, one_pow] at this
  · exact sum_bound hA h1 hT hTA ha β

end PairErrors
