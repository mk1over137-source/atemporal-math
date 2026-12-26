/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairDuality
import PairPretty

/-!
# Reduction of a constant to an inequality for self-adjoint unitaries

Suppose that for all self-adjoint unitaries `X i` there are matrices `U i j` above `X i - X j` and
`X j - X i` with the sum `K + g ∑ X i`. Then the least error satisfies a linear inequality in the sum
of the pair errors. The proof scales the dual matrix and dilates contractions to unitaries. A change of
all signs replaces `g` by `-g` and gives a second inequality.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

omit [Fintype ι] [LinearOrder ι] in
/-- A matrix `E` with `0 ≤ E ≤ 1` is the corner of a projection. We use the self-adjoint unitary
`2 P - 1`. -/
lemma exists_dilation {E : Matrix d d 𝕜} (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    ∃ X : Matrix (d ⊕ d) (d ⊕ d) 𝕜, Xᴴ = X ∧ X * X = 1 ∧ X.toBlocks₁₁ = (2 : ℝ) • E - 1 := by
  set Y : Matrix d d 𝕜 := (2 : ℝ) • E - 1 with hY
  have hEH := hE.isHermitian.eq
  have hYH : Yᴴ = Y := by simp [hY, hEH]
  have hW : (1 - Y * Y).PosSemidef := by
    have h1 := (hE1.conjTranspose_mul_mul_same E).add (hE.conjTranspose_mul_mul_same (1 - E))
    have h2 : 1 - Y * Y = (4 : ℝ) • (Eᴴ * (1 - E) * E + (1 - E)ᴴ * E * (1 - E)) := by
      rw [hY, hEH, hE1.isHermitian.eq]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
        Matrix.mul_assoc]
      module
    rw [h2]; exact h1.smul (by norm_num)
  set Z := CFC.sqrt (1 - Y * Y) with hZ
  have hZZ : Z * Z = 1 - Y * Y := CFC.sqrt_mul_sqrt_self _ hW.nonneg
  have hZH : Zᴴ = Z := (CFC.sqrt_nonneg (1 - Y * Y)).posSemidef.isHermitian.eq
  have hcomm : Y * Z = Z * Y := by
    have h : Commute (1 - Y * Y) Y := show (1 - Y * Y) * Y = Y * (1 - Y * Y) by noncomm_ring
    exact (h.cfcₙ_nnreal NNReal.sqrt).eq.symm
  refine ⟨fromBlocks Y Z Z (-Y), ?_, ?_, toBlocks_fromBlocks₁₁ _ _ _ _⟩
  · rw [fromBlocks_conjTranspose, hYH, hZH, conjTranspose_neg, hYH]
  · rw [fromBlocks_multiply, hZZ, hcomm, ← fromBlocks_one]
    congr 1 <;> simp [hcomm]

/-- For all self-adjoint unitaries `X i` on `d` there are matrices above both signs of the differences
`X i - X j` with the sum `K + g ∑ X i`. -/
def HasMajorants (ι d 𝕜 : Type*) [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (K g : ℝ) : Prop :=
  ∀ X : ι → Matrix d d 𝕜, (∀ i, (X i)ᴴ = X i) → (∀ i, X i * X i = 1) →
    ∃ U : ι × ι → Matrix d d 𝕜,
      (∀ p ∈ pairs ι, (U p - (X p.1 - X p.2)).PosSemidef ∧ (U p + (X p.1 - X p.2)).PosSemidef) ∧
      ∑ p ∈ pairs ι, U p = K • 1 + g • ∑ i, X i

/-- A change of all signs replaces `g` by `-g`. -/
lemma HasMajorants.neg {K g : ℝ} (h : HasMajorants ι d 𝕜 K g) : HasMajorants ι d 𝕜 K (-g) := by
  intro X hX hX2
  obtain ⟨U, hU, hs⟩ := h (fun i => -X i) (fun i => by simp [hX]) (fun i => by simp [hX2])
  refine ⟨U, fun p hp => ?_, by rw [hs, sum_neg_distrib, smul_neg, neg_smul]⟩
  have := hU p hp
  rw [neg_sub_neg, ← neg_sub (X p.1), sub_neg_eq_add, ← sub_eq_add_neg] at this
  exact this.symm

/-- Operators above both signs of the differences of self-adjoint unitaries, with a prescribed sum,
bound the error by the pair errors and the total trace. -/
theorem HasMajorants.mul_optError_le [Nonempty ι] {K g : ℝ} (hmaj : HasMajorants ι (d ⊕ d) 𝕜 K g)
    (hA : ∀ i, (A i).PosSemidef) :
    (K - Fintype.card ι * g) * optError A ≤ 4 * pairSum A +
      (K - Fintype.card ι * g - 2 * (Fintype.card ι - 1 - g)) * ∑ i, rtr (A i) := by
  obtain ⟨H, hHA, hHt⟩ := exists_dual hA
  set τ := ∑ i, rtr (A i) with hτ
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hHp : H.PosSemidef := by
    have := (hHA (Classical.arbitrary ι)).add (hA (Classical.arbitrary ι))
    rwa [sub_add_cancel] at this
  have key : ∀ x : ℝ, 0 < x → (K - N * g) * (optError A - x * Fintype.card d) ≤
      4 * pairSum A + (K - N * g - 2 * (N - 1 - g)) * τ := by
    intro x hx
    set G := H + x • (1 : Matrix d d 𝕜) with hG
    have hGpd : G.PosDef := PosDef.posSemidef_add hHp (PosDef.one.smul hx)
    set L := CFC.sqrt G with hL
    have hLpd : L.PosDef := posDef_sqrt hGpd
    have hLL : L * L = G := CFC.sqrt_mul_sqrt_self _ hGpd.posSemidef.nonneg
    have hu : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hLpd.isUnit
    have hLi : (L⁻¹)ᴴ = L⁻¹ := hLpd.inv.isHermitian.eq
    have hE (i : ι) : (L⁻¹ * A i * L⁻¹).PosSemidef := by
      have := (hA i).conjTranspose_mul_mul_same L⁻¹
      rwa [hLi] at this
    have hE1 (i : ι) : (1 - L⁻¹ * A i * L⁻¹).PosSemidef := by
      have h1 : (G - A i).PosSemidef := by
        have := (hHA i).add (PosSemidef.one.smul hx.le : (x • (1 : Matrix d d 𝕜)).PosSemidef)
        rwa [show H - A i + x • 1 = G - A i by rw [hG]; abel] at this
      have := h1.conjTranspose_mul_mul_same L⁻¹
      rw [hLi, Matrix.mul_sub, Matrix.sub_mul, ← hLL, ← Matrix.mul_assoc, nonsing_inv_mul L hu,
        Matrix.one_mul, mul_nonsing_inv L hu] at this
      exact this
    choose X hXH hXX hXb using fun i => exists_dilation (hE i) (hE1 i)
    obtain ⟨U, hU, hUs⟩ := hmaj X hXH hXX
    -- compression to the first block, multiplied by `L` on both sides
    let c : Matrix (d ⊕ d) (d ⊕ d) 𝕜 → Matrix d d 𝕜 := fun M => L * M.toBlocks₁₁ * L
    have cadd (M M' : Matrix (d ⊕ d) (d ⊕ d) 𝕜) : c (M + M') = c M + c M' := by
      have : (M + M').toBlocks₁₁ = M.toBlocks₁₁ + M'.toBlocks₁₁ := rfl
      simp only [c, this, Matrix.mul_add, Matrix.add_mul]
    have csmul (r : ℝ) (M : Matrix (d ⊕ d) (d ⊕ d) 𝕜) : c (r • M) = r • c M := by
      have : (r • M).toBlocks₁₁ = r • M.toBlocks₁₁ := rfl
      simp only [c, this, mul_smul_comm, smul_mul_assoc]
    have csum (s : Finset (ι × ι)) (f : ι × ι → Matrix (d ⊕ d) (d ⊕ d) 𝕜) :
        c (∑ p ∈ s, f p) = ∑ p ∈ s, c (f p) := map_sum (AddMonoidHom.mk' c cadd) f s
    have csum' (f : ι → Matrix (d ⊕ d) (d ⊕ d) 𝕜) :
        c (∑ i, f i) = ∑ i, c (f i) := map_sum (AddMonoidHom.mk' c cadd) f univ
    have cpos {M : Matrix (d ⊕ d) (d ⊕ d) 𝕜} (hM : M.PosSemidef) : (c M).PosSemidef := by
      have h1 : (M.toBlocks₁₁).PosSemidef := hM.submatrix Sum.inl
      have := h1.conjTranspose_mul_mul_same L
      rwa [hLpd.isHermitian.eq] at this
    have cone : c 1 = G := by
      have : (1 : Matrix (d ⊕ d) (d ⊕ d) 𝕜).toBlocks₁₁ = 1 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
      simp only [c, this, Matrix.mul_one, hLL]
    have cX (i : ι) : c (X i) = (2 : ℝ) • A i - G := by
      simp only [c, hXb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hLL, mul_smul_comm,
        smul_mul_assoc]
      congr 2
      calc L * (L⁻¹ * A i * L⁻¹) * L = (L * L⁻¹) * A i * (L⁻¹ * L) := by
            simp only [Matrix.mul_assoc]
        _ = A i := by
            rw [nonsing_inv_mul L hu, mul_nonsing_inv L hu, Matrix.mul_one, Matrix.one_mul]
    -- the bound for one pair
    have hpair : ∀ p ∈ pairs ι,
        (rtr (A p.1) + rtr (A p.2)) / 2 - rtr (c (U p)) / 4 ≤ pairError (A p.1) (A p.2) := by
      intro p hp
      refine le_pairError fun M hM => ?_
      have csub (M M' : Matrix (d ⊕ d) (d ⊕ d) 𝕜) : c (M - M') = c M - c M' := by
        rw [sub_eq_add_neg, cadd, show -M' = (-1 : ℝ) • M' by simp, csmul]; simp [sub_eq_add_neg]
      have h1 := rtr_mul_nonneg (cpos (hU p hp).1) hM.1
      have h2 := rtr_mul_nonneg (cpos (hU p hp).2) hM.2
      rw [csub, csub, cX, cX] at h1
      rw [cadd, csub, cX, cX] at h2
      simp only [testError, sub_sub_cancel, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
        Matrix.sub_mul, smul_mul_assoc, rtr_add, rtr_sub, rtr_smul] at h1 h2 ⊢
      linarith
    have hs := sum_le_sum hpair
    have hcX : rtr (∑ i, c (X i)) = 2 * τ - N * rtr G := by
      rw [rtr_sum]
      simp only [cX, rtr_sub, rtr_smul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum, ← hτ, ← hN]
    have hsU : ∑ p ∈ pairs ι, rtr (c (U p)) = rtr (c (∑ p ∈ pairs ι, U p)) := by
      rw [csum, rtr_sum]
    rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_pairs_symm fun i _ => rtr (A i), hsU, hUs, cadd, csmul, csmul, cone, csum',
      rtr_add, rtr_smul, rtr_smul, hcX] at hs
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← hτ, ← hN] at hs
    have hGt : rtr G = τ - optError A + x * Fintype.card d := by
      rw [hG, rtr_add, rtr_smul, rtr_one, hHt]
    rw [hGt] at hs
    rw [pairSum]
    linarith
  have hlim : Tendsto (fun x : ℝ => (K - N * g) * (optError A - x * Fintype.card d)) (𝓝[>] 0)
      (𝓝 ((K - N * g) * (optError A - 0 * Fintype.card d))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, sub_zero] at hlim
  exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with x hx using key x hx)

end PairErrors
