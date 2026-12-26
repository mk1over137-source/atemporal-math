/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairScalar

/-!
# The bound for the least error

For weighted states of total trace one with pair errors summing to `p`, the least error of a
measurement is at most `u / (1 + u)`, `u = 4 p (1 - p / (N - 1))`. Here `∑ A i ^ 2` may be singular.
The bound `simplexConst N * p` follows when the least error is at least `1 / N`.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

omit [LinearOrder ι] in
omit [Fintype d] in
lemma IsMeasurement.one_sub {E : ι → Matrix d d 𝕜} (hE : IsMeasurement E) (i : ι) :
    (1 - E i).PosSemidef := by
  classical
  have : 1 - E i = ∑ j ∈ univ.erase i, E j := by
    rw [← hE.sum_eq_one, ← add_sum_erase univ _ (mem_univ i)]; abel
  rw [this]
  exact posSemidef_sum _ fun j _ => hE.posSemidef j

omit [LinearOrder ι] in
lemma measError_nonneg (hA : ∀ i, (A i).PosSemidef) {E : ι → Matrix d d 𝕜}
    (hE : IsMeasurement E) : 0 ≤ measError A E :=
  sum_nonneg fun i _ => rtr_mul_nonneg (hA i) (hE.one_sub i)

omit [LinearOrder ι] in
lemma optError_le (hA : ∀ i, (A i).PosSemidef) {E : ι → Matrix d d 𝕜} (hE : IsMeasurement E) :
    optError A ≤ measError A E :=
  csInf_le ⟨0, by rintro _ ⟨E, hE, rfl⟩; exact measError_nonneg hA hE⟩ ⟨E, hE, rfl⟩

omit [Fintype d] in
lemma isMeasurement_single (i₀ : ι) :
    IsMeasurement (fun i => if i = i₀ then (1 : Matrix d d 𝕜) else 0) := by
  refine ⟨fun i => ?_, by simp⟩
  split_ifs
  exacts [PosSemidef.one, PosSemidef.zero]

lemma le_optError [Nonempty ι] {r : ℝ}
    (h : ∀ E : ι → Matrix d d 𝕜, IsMeasurement E → r ≤ measError A E) : r ≤ optError A :=
  le_csInf ⟨_, _, isMeasurement_single (Classical.arbitrary ι), rfl⟩
    (by rintro _ ⟨E, hE, rfl⟩; exact h E hE)

/-- Mixing with white noise. -/
noncomputable def noisy (A : ι → Matrix d d 𝕜) (x : ℝ) (i : ι) : Matrix d d 𝕜 :=
  (1 - x) • A i + (x / (Fintype.card ι * Fintype.card d)) • 1

lemma rtr_one : rtr (1 : Matrix d d 𝕜) = Fintype.card d := by simp [rtr, trace_one]

section noisy

variable {x : ℝ}

omit [LinearOrder ι] in
lemma noisy_posDef [Nonempty ι] [Nonempty d] (hA : ∀ i, (A i).PosSemidef) (h0 : 0 < x)
    (h1 : x < 1) (i : ι) : (noisy A x i).PosDef :=
  PosDef.posSemidef_add ((hA i).smul (by linarith)) (PosDef.one.smul (by positivity))

omit [LinearOrder ι] in
lemma sum_rtr_noisy [Nonempty ι] [Nonempty d] (h1 : ∑ i, rtr (A i) = 1) :
    ∑ i, rtr (noisy A x i) = 1 := by
  simp only [noisy, rtr_add, rtr_smul, rtr_one, sum_add_distrib, ← mul_sum, h1, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [LinearOrder ι] in
lemma pairError_noisy [Nonempty ι] [Nonempty d] (hA : ∀ i, (A i).PosSemidef) (h0 : 0 < x)
    (h1 : x < 1) (i j : ι) :
    pairError (noisy A x i) (noisy A x j) ≤
      (1 - x) * pairError (A i) (A j) + x / Fintype.card ι := by
  have hx : 0 < 1 - x := by linarith
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hx]
  refine le_pairError fun M hM => ?_
  rw [div_le_iff₀' hx, sub_le_iff_le_add]
  refine (pairError_le (noisy_posDef hA h0 h1 i).posSemidef (noisy_posDef hA h0 h1 j).posSemidef
    hM).trans (le_of_eq ?_)
  simp only [testError, noisy, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, rtr_add, rtr_smul,
    sub_sub_cancel, rtr_sub, rtr_one]
  field_simp
  ring

lemma optError_noisy [Nonempty ι] [Nonempty d] (hA : ∀ i, (A i).PosSemidef) (h0 : 0 < x)
    (h1 : x < 1) : (1 - x) * optError A ≤ optError (noisy A x) := by
  have hx : 0 < 1 - x := by linarith
  refine le_optError fun E hE => ?_
  have h2 : measError (noisy A x) E = (1 - x) * measError A E +
      x / (Fintype.card ι * Fintype.card d) * ∑ i, rtr (1 - E i) := by
    simp only [measError, noisy, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, rtr_add, rtr_smul,
      sum_add_distrib, ← mul_sum]
  have h3 : 0 ≤ x / (Fintype.card ι * Fintype.card d : ℝ) * ∑ i, rtr (1 - E i) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => rtr_nonneg (hE.one_sub i))
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left (optError_le hA hE) hx.le]

end noisy

omit [LinearOrder ι] in
omit [DecidableEq d] in
lemma nonempty_of_sum_rtr (h1 : ∑ i, rtr (A i) = 1) : Nonempty ι ∧ Nonempty d := by
  constructor <;> by_contra h <;> rw [not_nonempty_iff] at h <;> simp [rtr, Matrix.trace] at h1

lemma pairSum_nonneg (hA : ∀ i, (A i).PosSemidef) : 0 ≤ pairSum A :=
  sum_nonneg fun _ _ => pairError_nonneg (hA _) (hA _)

lemma sum_pairs_one : ∑ _p ∈ pairs ι, (1 : ℝ) = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  have h := sum_pairs_symm (fun _ _ : ι => (1 / 2 : ℝ))
  simp only [add_halves, sum_const, card_univ, nsmul_eq_mul] at h ⊢
  rw [h]; ring

/-- The sum of the pair errors is at most `(N - 1) / 2`. -/
lemma pairSum_le (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    pairSum A ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
  have h := sum_le_sum fun p (_ : p ∈ pairs ι) => pairError_le_half (hA p.1) (hA p.2)
  rw [← sum_div, sum_pairs_symm fun i _ => rtr (A i)] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1, mul_one] at h
  exact h

lemma tradeoff_mono {n p q : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ n / 2) :
    tradeoff n p ≤ tradeoff n q := by
  have hle (r : ℝ) (h0 : 0 ≤ r) (h : r ≤ n / 2) : 0 ≤ 4 * r * (1 - r / n) :=
    mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one hn]; linarith)
  have h1 := hle p hp (hpq.trans hq)
  have h2 := hle q (hp.trans hpq) hq
  have h3 : 4 * p * (1 - p / n) ≤ 4 * q * (1 - q / n) := by
    have : 4 * q * (1 - q / n) - 4 * p * (1 - p / n) = 4 * (q - p) * (n - p - q) / n := by
      field_simp; ring
    have : 0 ≤ 4 * (q - p) * (n - p - q) / n :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hn.le
    linarith
  rw [tradeoff, tradeoff, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma tendsto_tradeoff {n p : ℝ} (hn : 0 < n) (hp0 : 0 ≤ p) (hpn : p ≤ n / 2) :
    Tendsto (fun x : ℝ => tradeoff n ((1 - x) * p + x * n / 2)) (𝓝[>] 0) (𝓝 (tradeoff n p)) := by
  have hd : 1 + 4 * ((1 - 0) * p + 0 * n / 2) * (1 - ((1 - 0) * p + 0 * n / 2) / n) ≠ 0 := by
    have : 0 ≤ 4 * p * (1 - p / n) :=
      mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one hn]; linarith)
    simp only [sub_zero, one_mul, zero_mul, zero_div, add_zero]
    linarith
  have hR : Tendsto (fun x : ℝ => tradeoff n ((1 - x) * p + x * n / 2)) (𝓝[>] 0)
      (𝓝 (tradeoff n ((1 - 0) * p + 0 * n / 2))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hf : Continuous fun x : ℝ => 4 * ((1 - x) * p + x * n / 2) *
        (1 - ((1 - x) * p + x * n / 2) / n) := by fun_prop
    exact (hf.continuousAt.div (continuous_const.add hf).continuousAt hd).tendsto
  simpa using hR

/-- **Main theorem.** Let `A i` be `N ≥ 2` weighted states of total trace one, and let `p` be the
sum of the least errors over all pairs. The least error for all states is at most `u / (1 + u)`,
where `u = 4 p (1 - p / (N - 1))`. -/
theorem optError_le_tradeoff (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    optError A ≤ tradeoff (Fintype.card ι - 1) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  set n : ℝ := (Fintype.card ι : ℝ) - 1 with hn'
  have hn : 0 < n := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hp0 := pairSum_nonneg hA
  have hpn := pairSum_le hA h1
  rw [← hn'] at hpn
  -- the bound for the noisy ensemble
  have key : ∀ x : ℝ, 0 < x → x < 1 →
      (1 - x) * optError A ≤ tradeoff n ((1 - x) * pairSum A + x * n / 2) := by
    intro x h0 hx
    have hB := noisy_posDef hA h0 hx
    have hB1 : ∑ i, rtr (noisy A x i) = 1 := sum_rtr_noisy h1
    have hS : (∑ i, noisy A x i * noisy A x i).PosDef := posDef_sum univ_nonempty fun i _ => by
      have := (hB i).conjTranspose_mul_mul_same (B := noisy A x i)
      have h := PosDef.conjTranspose_mul_self (noisy A x i)
        (mulVec_injective_of_isUnit (hB i).isUnit)
      rwa [(hB i).isHermitian.eq] at h
    set T := CFC.sqrt (∑ i, noisy A x i * noisy A x i) with hTdef
    have hTT : T * T = ∑ i, noisy A x i * noisy A x i :=
      CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
    have hT : T.PosDef := by
      refine (PosSemidef.posDef_iff_isUnit (CFC.sqrt_nonneg _).posSemidef).mpr ?_
      have : IsUnit (T * T) := hTT ▸ hS.isUnit
      exact isUnit_of_mul_isUnit_left this
    have h2 := quadMeas_bound hι (fun i => (hB i).posSemidef) hB1 hT hTT
    have h3 := optError_le (fun i => (hB i).posSemidef)
      (isMeasurement_quadMeas (fun i => (hB i).posSemidef) hT hTT)
    have h4 : pairSum (noisy A x) ≤ (1 - x) * pairSum A + x * n / 2 := by
      have h := sum_le_sum fun p (_ : p ∈ pairs ι) => pairError_noisy hA h0 hx p.1 p.2
      rw [sum_add_distrib, ← mul_sum] at h
      have : ∑ _p ∈ pairs ι, x / (Fintype.card ι : ℝ) = x * n / 2 := by
        rw [← mul_one (x / _), ← mul_sum, sum_pairs_one, hn']
        field_simp
      rw [this] at h
      exact h
    refine (optError_noisy hA h0 hx).trans (h3.trans (h2.trans ?_))
    exact tradeoff_mono hn (pairSum_nonneg fun i => (hB i).posSemidef) h4 (by nlinarith)
  -- the limit `x → 0`
  have hR := tendsto_tradeoff hn hp0 hpn
  have hL : Tendsto (fun x : ℝ => (1 - x) * optError A) (𝓝[>] 0) (𝓝 ((1 - 0) * optError A)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  have := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact key x hx.1 hx.2)
  simpa using this

lemma tradeoff_le_div (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    tradeoff (Fintype.card ι - 1) (pairSum A) ≤ 4 * pairSum A / (1 + 4 * pairSum A) := by
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hp0 := pairSum_nonneg hA
  have hpn := pairSum_le hA h1
  have h2 : 0 ≤ pairSum A / ((Fintype.card ι : ℝ) - 1) := by positivity
  have h3 : pairSum A / ((Fintype.card ι : ℝ) - 1) ≤ 1 := by rw [div_le_one hn]; linarith
  have h4 : 0 ≤ 4 * pairSum A * (1 - pairSum A / ((Fintype.card ι : ℝ) - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [tradeoff, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- A bound that does not depend on the number of states. -/
theorem optError_le_div (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    optError A ≤ 4 * pairSum A / (1 + 4 * pairSum A) :=
  (optError_le_tradeoff hι hA h1).trans (tradeoff_le_div hι hA h1)

/-- The constant `(1 + √(1 - 2 / N))²` of the regular simplex. -/
noncomputable def simplexConst (N : ℝ) : ℝ := (1 + √(1 - 2 / N)) ^ 2

lemma scalar_simplex {N e p : ℝ} (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hpn : p ≤ (N - 1) / 2)
    (he : 1 / N ≤ e) (h : e ≤ tradeoff (N - 1) p) : e ≤ simplexConst N * p := by
  have hN0 : 0 < N := by linarith
  have hr0 : 0 ≤ 1 - 2 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  rw [simplexConst]
  set r := √(1 - 2 / N) with hr
  have hr1 : r ^ 2 = 1 - 2 / N := Real.sq_sqrt hr0
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : 0 < 1 - r ^ 2 := by rw [hr1]; ring_nf; positivity
  have hNr : N = 2 / (1 - r ^ 2) := by rw [hr1]; field_simp; ring
  have hr3 : 0 < 1 - r := by nlinarith
  have hn : 0 < N - 1 := by linarith
  have hnr : N - 1 = (1 + r ^ 2) / (1 - r ^ 2) := by rw [hNr]; field_simp; ring
  have he0 : (1 - r ^ 2) / 2 ≤ e := by
    refine le_trans (le_of_eq ?_) he
    rw [hNr]; field_simp
  have hu : 0 ≤ 4 * p * (1 - p / (N - 1)) :=
    mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one hn]; linarith)
  have hun : 4 * p * (1 - p / (N - 1)) ≤ N - 1 := by
    have : N - 1 - 4 * p * (1 - p / (N - 1)) = (N - 1 - 2 * p) ^ 2 / (N - 1) := by
      field_simp; ring
    have : 0 ≤ (N - 1 - 2 * p) ^ 2 / (N - 1) := by positivity
    linarith
  rw [tradeoff, le_div_iff₀ (by linarith)] at h
  have hep : 0 < e := lt_of_lt_of_le (by positivity) he
  have he1 : e * N ≤ N - 1 := by nlinarith
  have he2 : 0 < 1 - e := by nlinarith
  by_contra hc
  rw [not_le] at hc
  set q := e / (1 + r) ^ 2 with hq
  have hpq : p < q := by rw [hq, lt_div_iff₀ (by positivity)]; linarith
  have hqn : q ≤ (N - 1) / 2 := by
    have h1 : e ≤ (1 + r ^ 2) / 2 := by
      have : e ≤ (N - 1) / N := by rwa [le_div_iff₀ hN0]
      refine this.trans (le_of_eq ?_)
      rw [hnr, hNr]; field_simp
    have h2 : q ≤ (1 + r ^ 2) / 2 / (1 + r) ^ 2 := by rw [hq]; gcongr
    refine h2.trans ?_
    rw [hnr, div_div, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have hlt : 4 * p * (1 - p / (N - 1)) < 4 * q * (1 - q / (N - 1)) := by
    have h1 : 4 * q * (1 - q / (N - 1)) - 4 * p * (1 - p / (N - 1)) =
        4 * (q - p) * (N - 1 - p - q) / (N - 1) := by field_simp; ring
    have : 0 < 4 * (q - p) * (N - 1 - p - q) / (N - 1) :=
      div_pos (mul_pos (by linarith) (by linarith)) hn
    linarith
  have hfin : (1 - e) * (4 * (1 - q / (N - 1))) ≤ (1 + r) ^ 2 := by
    have h1 : 1 - e ≤ (1 + r ^ 2) / 2 := by linarith
    have h2 : 4 * (1 - q / (N - 1)) ≤ 2 * (1 + r) ^ 2 / (1 + r ^ 2) := by
      have h3 : (1 - r ^ 2) / 2 / (1 + r) ^ 2 ≤ q := by rw [hq]; gcongr
      have h4 : (1 - r ^ 2) / 2 / (1 + r) ^ 2 / (N - 1) ≤ q / (N - 1) := by gcongr
      have h5 : 4 * (1 - (1 - r ^ 2) / 2 / (1 + r) ^ 2 / (N - 1)) = 2 * (1 + r) ^ 2 / (1 + r ^ 2) := by
        rw [hnr]; field_simp; ring
      linarith
    have h6 : 0 ≤ 4 * (1 - q / (N - 1)) := by
      have : q / (N - 1) ≤ 1 := by rw [div_le_one hn]; linarith
      linarith
    refine (mul_le_mul h1 h2 h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h7 : e ≤ (1 - e) * (4 * p * (1 - p / (N - 1))) := by linarith
  have h8 : (1 - e) * (4 * p * (1 - p / (N - 1))) < (1 - e) * (4 * q * (1 - q / (N - 1))) :=
    mul_lt_mul_of_pos_left hlt he2
  have h9 : (1 - e) * (4 * q * (1 - q / (N - 1))) ≤ e := by
    have : (1 - e) * (4 * q * (1 - q / (N - 1))) = (1 - e) * (4 * (1 - q / (N - 1))) * q := by ring
    rw [this]
    calc _ ≤ (1 + r) ^ 2 * q := by gcongr
      _ = e := by rw [hq]; field_simp
  linarith

/-- If the least error is at least `1 / N`, it is at most `(1 + √(1 - 2 / N))²` times the sum of the
pair errors. -/
theorem optError_le_simplexConst (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) (he : 1 / (Fintype.card ι : ℝ) ≤ optError A) :
    optError A ≤ simplexConst (Fintype.card ι) * pairSum A :=
  scalar_simplex (by exact_mod_cast hι) (pairSum_nonneg hA) (pairSum_le hA h1) he
    (optError_le_tradeoff hι hA h1)

end PairErrors
