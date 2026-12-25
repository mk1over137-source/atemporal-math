import PetalSpread

/-!
# The limit law for independent heights

The sum of an order kernel over all sets of loops among the first `n`, divided by `n ^ m`, converges
in law. It is approximated by the block sums, which have a limit law, with an error that is small in
mean square uniformly in `n`.
-/

namespace Petal

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {L M q m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

theorem tendsto_natCast_div_div (hM : 0 < M) :
    Tendsto (fun n : ℕ ↦ ((n / M : ℕ) : ℝ) / n) atTop (𝓝 (1 / M)) := by
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / M) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine this.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

/-- The scaled block sums converge in law. -/
theorem IsKernel.exists_tendsto_spreadSum (h : IsKernel m K φ) (L : ℕ) (hM : 0 < M) (t : ℝ) :
    ∃ z : ℂ, Tendsto (fun n : ℕ ↦ ∫ ω, Complex.exp (t *
      (spreadSum (fun S ω ↦ φ S (Petal.round L ω)) M (n / M) ω / (n : ℝ) ^ m : ℝ) * Complex.I) ∂law)
      atTop (𝓝 z) := by
  obtain ⟨μ₀, hμ₀⟩ := exists_tendsto_normCount L M
  let g (x : EuclideanSpace ℝ (Fin M × Cell L) × (ℝ × ℝ)) : ℝ :=
    x.2.2 ^ m * limitPoly φ m (freq L) x.2.1 fun b d ↦ x.1 (b, d)
  have hg : Continuous g := by
    refine (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin M × Cell L) × (ℝ × ℝ) ↦
      x.2.2 ^ m).mul ?_
    exact (continuous_limitPoly φ m (freq L)).comp (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin M × Cell L) × (ℝ × ℝ) ↦
        ((fun b d ↦ x.1 (b, d) : Fin M → Cell L → ℝ), x.2.1))
  have hdiv : Tendsto (fun n ↦ n / M) atTop atTop := Nat.tendsto_div_const_atTop hM.ne'
  have hX : TendstoInDistribution (fun n ↦ normCount L M (n / M)) atTop id (fun _ ↦ law)
      (μ₀ : Measure _) :=
    ⟨fun n ↦ hμ₀.forall_aemeasurable _, hμ₀.aemeasurable_limit, hμ₀.tendsto.comp hdiv⟩
  let c (n : ℕ) : ℝ × ℝ := ((√(n / M : ℕ))⁻¹, ((n / M : ℕ) : ℝ) / n)
  have hc : Tendsto c atTop (𝓝 (0, 1 / M)) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hdiv))).prodMk_nhds (tendsto_natCast_div_div hM)
  have hY : TendstoInMeasure law (fun n (_ : ℕ → ℝ) ↦ c n) atTop fun _ ↦ (0, 1 / M) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ hc)
  have hZ := hX.continuous_comp_prodMk_of_tendstoInMeasure_const hg hY fun _ ↦ aemeasurable_const
  have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hZ.tendsto) t
  refine ⟨_, h1.congr' ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  have hq : 0 < n / M := Nat.div_pos hn hM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hM.trans_le hn
  have e1 (ω) : g (normCount L M (n / M) ω, c n)
      = countPoly φ (n / M) (turnCount L M (n / M) ω) / (n : ℝ) ^ m := by
    rw [turnCount_eq_normCount hq, h.countPoly_eq (freq_swap L) hq]
    simp only [g, c, div_pow]
    ring
  let G (N : Fin M → Cell L → ℝ) : ℂ :=
    Complex.exp (t * (countPoly φ (n / M) N / (n : ℝ) ^ m : ℝ) * Complex.I)
  have hG : Measurable G := by
    refine Continuous.measurable ?_
    unfold G countPoly
    fun_prop
  have hm := hZ.forall_aemeasurable n
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_apply_real, integral_map hm (by fun_prop)]
  calc _ = ∫ ω, G (turnCount L M (n / M) ω) ∂law := by simp only [e1, G]
    _ = ∫ ω, G (blockCount L M (n / M) ω) ∂law := by
        rw [← integral_map measurable_turnCount.aemeasurable hG.aestronglyMeasurable,
          ← integral_map measurable_blockCount.aemeasurable hG.aestronglyMeasurable, map_blockCount]
    _ = _ := by simp only [G, h.spreadSum_round hq]

/-- The sum of a kernel over all sets of loops among the first `n`. -/
noncomputable def total (φ : Finset ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (range n).powerset, φ S ω

theorem IsKernel.measurable_total (h : IsKernel m K φ) (n : ℕ) : Measurable (total φ n) :=
  Finset.measurable_sum _ fun S _ ↦ h.measurable S

theorem IsKernel.abs_sum_le (h : IsKernel m K φ) (B : Finset (Finset ℕ)) (ω : ℕ → ℝ) :
    |∑ S ∈ B, φ S ω| ≤ B.card * K := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul B _ K fun S _ ↦ h.bound S ω

theorem IsKernel.abs_sum_div_le (h : IsKernel m K φ) (B : Finset (Finset ℕ)) (n k : ℕ)
    (ω : ℕ → ℝ) : |(∑ S ∈ B, φ S ω) / (n : ℝ) ^ k| ≤ B.card * K / (n : ℝ) ^ k := by
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ k)]
  exact div_le_div_of_nonneg_right (h.abs_sum_le B ω) (by positivity)

theorem IsKernel.measurable_spreadSum (h : IsKernel m K φ) (M q : ℕ) :
    Measurable (spreadSum φ M q) :=
  Finset.measurable_sum _ fun S _ ↦ h.measurable S

theorem integrable_sq_of_abs_le {X : (ℕ → ℝ) → ℝ} (hX : Measurable X) {C : ℝ}
    (hC : ∀ ω, |X ω| ≤ C) : Integrable (fun ω ↦ X ω ^ 2) law := by
  refine .of_bound (hX.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall fun ω ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2

theorem succ_pow_le {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((n : ℝ) + 1) ^ (2 * m) ≤ 4 ^ m * ((n : ℝ) ^ m) ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_mul, ← pow_mul (n : ℝ) m 2, mul_comm m 2, pow_mul (n : ℝ) 2 m, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) m

/-- The constant in the mean square estimates. -/
noncomputable def errConst (K : ℝ) (m : ℕ) : ℝ := 8 * K ^ 2 * (4 * m + 1) ^ 2 * 4 ^ (2 * m) * 4 ^ m

/-- The second moment of the scaled sum is bounded. -/
theorem IsKernel.integral_total_sq_le (h : IsKernel m K φ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (total φ n ω / (n : ℝ) ^ m) ^ 2 ∂law ≤ errConst K m := by
  have hn0 : (0 : ℝ) < ((n : ℝ) ^ m) ^ 2 := by positivity
  simp only [div_pow]
  rw [integral_div, div_le_iff₀ hn0]
  refine (h.integral_sum_sq_le h.nonneg h.integral_abs_le n).trans ?_
  have h1 : (1 : ℝ) ≤ 8 * (4 * m + 1) ^ 2 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  calc K * K * 4 ^ (2 * m) * ((n : ℝ) + 1) ^ (2 * m)
      ≤ K * K * 4 ^ (2 * m) * (4 ^ m * ((n : ℝ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_left (succ_pow_le hn m)
          (mul_nonneg (mul_self_nonneg K) (by positivity))
    _ = 1 * (K ^ 2 * 4 ^ (2 * m) * 4 ^ m * ((n : ℝ) ^ m) ^ 2) := by ring
    _ ≤ 8 * (4 * m + 1) ^ 2 * (K ^ 2 * 4 ^ (2 * m) * 4 ^ m * ((n : ℝ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = errConst K m * ((n : ℝ) ^ m) ^ 2 := by unfold errConst; ring

/-- The two errors together, in terms of `errConst`. -/
theorem errConst_bound (K : ℝ) (hM : 0 < M) {n : ℕ} (hn : M ≤ n) :
    2 * (2 * K * (2 * K * (4 * m + 1) ^ 2 / L) * 4 ^ (2 * m) * ((n : ℝ) + 1) ^ (2 * m))
        + 2 * (K * K * 4 ^ (2 * m) * ((M / (n + 1) + 1 / M) * ((n : ℝ) + 1) ^ (2 * m)))
      ≤ errConst K m * (1 / L + 1 / M + M / (n + 1)) * ((n : ℝ) ^ m) ^ 2 := by
  have hp := succ_pow_le (hM.trans_le hn) m
  have hm1 : (1 : ℝ) ≤ (4 * m + 1) ^ 2 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  set u : ℝ := M / (n + 1) + 1 / M with hu
  have hu0 : 0 ≤ u := by positivity
  calc _ = (8 * K ^ 2 * (4 * m + 1) ^ 2 * 4 ^ (2 * m) * (1 / L) + 2 * K ^ 2 * 4 ^ (2 * m) * u)
          * ((n : ℝ) + 1) ^ (2 * m) := by ring
    _ ≤ (8 * K ^ 2 * (4 * m + 1) ^ 2 * 4 ^ (2 * m) * (1 / L)
          + 8 * K ^ 2 * (4 * m + 1) ^ 2 * 4 ^ (2 * m) * u) * (4 ^ m * ((n : ℝ) ^ m) ^ 2) := by
        refine mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hu0)) hp
          (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.2 hm1), sq_nonneg K]
    _ = _ := by rw [hu]; unfold errConst; ring

/-- The block sums approximate the full sum in mean square. -/
theorem IsOrderKernel.integral_total_sub_sq_le (h : IsOrderKernel m K φ) (hL : 0 < L) (hM : 0 < M)
    {n : ℕ} (hn : M ≤ n) :
    ∫ ω, (total φ n ω - spreadSum (fun S ω ↦ φ S (Petal.round L ω)) M (n / M) ω) ^ 2 ∂law
      ≤ errConst K m * (1 / L + 1 / M + M / (n + 1)) * ((n : ℝ) ^ m) ^ 2 := by
  classical
  have hk := h.toIsKernel
  have hr := hk.round L
  have hψ := hk.sub hr
  have hK := h.nonneg
  let φ' (S : Finset ℕ) (ω : ℕ → ℝ) : ℝ := φ S (Petal.round L ω)
  let ψ (S : Finset ℕ) (ω : ℕ → ℝ) : ℝ := φ S ω - φ' S ω
  let A (ω : ℕ → ℝ) : ℝ := total ψ n ω
  let B (ω : ℕ → ℝ) : ℝ := total φ' n ω - spreadSum φ' M (n / M) ω
  have hA2 : Integrable (fun ω ↦ A ω ^ 2) law :=
    integrable_sq_of_abs_le (hψ.measurable_total n) (hψ.abs_sum_le _)
  have hB2 : Integrable (fun ω ↦ B ω ^ 2) law :=
    integrable_sq_of_abs_le ((hr.measurable_total n).sub (hr.measurable_spreadSum M _))
      fun ω ↦ (abs_sub _ _).trans (add_le_add (hr.abs_sum_le _ ω) (hr.abs_sum_le _ ω))
  have hA : ∫ ω, A ω ^ 2 ∂law
      ≤ 2 * K * (2 * K * (4 * m + 1) ^ 2 / L) * 4 ^ (2 * m) * (n + 1) ^ (2 * m) :=
    hψ.integral_sum_sq_le (by positivity) (fun S ↦ h.integral_abs_sub_round_le hL S) n
  have hB : ∫ ω, B ω ^ 2 ∂law
      ≤ K * K * 4 ^ (2 * m) * ((M / (n + 1) + 1 / M) * (n + 1) ^ (2 * m)) :=
    hr.integral_sub_spreadSum_sq_le hM hn
  have hsplit (ω) : (total φ n ω - spreadSum φ' M (n / M) ω) ^ 2 ≤ 2 * A ω ^ 2 + 2 * B ω ^ 2 := by
    have e : total φ n ω - spreadSum φ' M (n / M) ω = A ω + B ω := by
      simp only [A, B, total, ψ, sum_sub_distrib]
      ring
    rw [e]
    nlinarith [sq_nonneg (A ω - B ω)]
  have h1 : ∫ ω, (total φ n ω - spreadSum φ' M (n / M) ω) ^ 2 ∂law
      ≤ 2 * ∫ ω, A ω ^ 2 ∂law + 2 * ∫ ω, B ω ^ 2 ∂law := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hA2.const_mul 2) (hB2.const_mul 2)]
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((hA2.const_mul 2).add (hB2.const_mul 2)) (.of_forall hsplit)
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
    (mul_le_mul_of_nonneg_left hB (by norm_num))).trans ?_)
  exact errConst_bound K hM hn

/-- The scaled block sums approximate the scaled full sum. -/
theorem IsOrderKernel.integral_scaled_sub_sq_le (h : IsOrderKernel m K φ) {N n : ℕ} (hN : 0 < N)
    (hn : N * N ≤ n) :
    ∫ ω, (total φ n ω / (n : ℝ) ^ m
        - spreadSum (fun S ω ↦ φ S (Petal.round N ω)) N (n / N) ω / (n : ℝ) ^ m) ^ 2 ∂law
      ≤ 3 * errConst K m / N := by
  have hNn : N ≤ n := (Nat.le_mul_self N).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hNn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : 0 ≤ errConst K m := by unfold errConst; positivity
  simp only [← sub_div, div_pow]
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine (h.integral_total_sub_sq_le hN hN hNn).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h3 : (N : ℝ) / (n + 1) ≤ 1 / N := by
    rw [div_le_div_iff₀ (by positivity) hN']
    have : (N * N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc errConst K m * (1 / N + 1 / N + N / (n + 1))
      ≤ errConst K m * (1 / N + 1 / N + 1 / N) := by gcongr
    _ = 3 * errConst K m / N := by ring

/-- The characteristic functions of the scaled sums converge. -/
theorem IsOrderKernel.exists_tendsto_exp_total (h : IsOrderKernel m K φ) (t : ℝ) :
    ∃ z, Tendsto (fun n : ℕ ↦
      ∫ ω, Complex.exp (t * (total φ n ω / (n : ℝ) ^ m : ℝ) * Complex.I) ∂law) atTop (𝓝 z) := by
  have hk := h.toIsKernel
  refine exists_tendsto_of_approx fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, |t| * (2 * δ) ≤ ε := by
    refine ⟨ε / (2 * (|t| + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, mul_div_assoc',
      div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * errConst K m / δ ^ 2)
  have hC : 0 ≤ errConst K m := by unfold errConst; positivity
  have hN' : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  refine ⟨_, hk.exists_tendsto_spreadSum N hN0 t, ?_⟩
  filter_upwards [eventually_ge_atTop (N * N)] with n hn
  have hr := hk.round N
  have hTm := (hr.measurable_spreadSum N (n / N)).div_const ((n : ℝ) ^ m)
  have hint := integrable_sq_of_abs_le
    (((hk.measurable_total n).div_const ((n : ℝ) ^ m)).sub hTm)
    fun ω ↦ (abs_sub _ _).trans (add_le_add (hk.abs_sum_div_le _ n m ω) (hr.abs_sum_div_le _ n m ω))
  refine (norm_integral_exp_sub_le ((hk.measurable_total n).div_const _) hTm hint t hδ).trans
    (le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)) hδε)
  rw [two_mul]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ hδ, ← sq]
  refine (h.integral_scaled_sub_sq_le hN0 hn).trans ?_
  rw [div_le_iff₀ hN']
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith

/-- **The limit law for independent heights.** The scaled sum of an order kernel over all sets of
loops converges in law. -/
theorem IsOrderKernel.exists_tendsto_total (h : IsOrderKernel m K φ) :
    ∃ μ₀ : ProbabilityMeasure ℝ, TendstoInDistribution (fun (n : ℕ) ω ↦ total φ n ω / (n : ℝ) ^ m)
      atTop id (fun _ ↦ law) (μ₀ : Measure ℝ) := by
  have hk := h.toIsKernel
  refine exists_tendstoInDistribution_of_sq_le (fun n ↦ (hk.measurable_total n).div_const _)
    (fun n ↦ ?_) (C := errConst K m) ?_ h.exists_tendsto_exp_total
  · exact integrable_sq_of_abs_le ((hk.measurable_total n).div_const _) (hk.abs_sum_div_le _ n m)
  · filter_upwards [eventually_gt_atTop 0] with n hn using hk.integral_total_sq_le hn

end Petal
