import WritheVariance

/-!
# Means over links

The convergence in law of Theorem 1, the variances of Proposition 8 for uniform links and the
variance of `S` for uniform links (Theorem 10).
-/

namespace Writhe

open Filter Topology MeasureTheory ProbabilityTheory

theorem sum_reverse (f : ℤ → ℤ → ℤ → ℝ) (w : Word) (h : TwoComponents w) :
    ∑ s, f (selfSum w.reverse s) (average w.reverse) (linking w.reverse s)
      = ∑ s, f (selfSum w s) (average w) (linking w s) := by
  symm
  refine Finset.sum_nbij' (turn w) (turn w.reverse) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun s _ => turn_reverse w h s) (fun s _ => ?_) (fun s _ => ?_)
  · have := turn_reverse _ (twoComponents_reverse w h) s
    rwa [List.reverse_reverse] at this
  · rw [selfSum_reverse w h, average_reverse w h, linking_reverse w h]

/-- The average of a function of `(M, ξ, λ)` over the two relative orientations of a link. -/
noncomputable def TwoBridgeLink.mean {c : ℕ} (f : ℤ → ℤ → ℤ → ℝ) (L : TwoBridgeLink c) : ℝ :=
  Quotient.lift (fun w : {w // w ∈ W (c - 2)} =>
    (∑ s, f (selfSum w.1 s) (average w.1) (linking w.1 s)) / 2) (by
    intro w w' h
    have h' : Schubert (twoBridge w) (twoBridge w') := h
    rcases (schubert_iff _ _).1 h' with h1 | h1
    · simp only [h1]
    · simp only [h1, sum_reverse f w (mem_W.1 w.2).2]) L

/-- The mean of a function of `(M, ξ, λ)` for a uniform link in `L_c` and a uniform relative
orientation. -/
noncomputable def linkMean (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : ℝ :=
  (∑ L : TwoBridgeLink c, L.mean f) / Fintype.card (TwoBridgeLink c)

/-- The probabilities `linkProb` are the means of indicator functions. -/
theorem linkProb_eq_mean (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)] (c : ℕ) :
    linkProb P c = linkMean (fun m x l => if P m x l then 1 else 0) c := by
  have h (L : TwoBridgeLink c) :
      L.mean (fun m x l => if P m x l then 1 else 0) = (L.orientations P : ℝ) / 2 := by
    induction L using Quotient.inductionOn with
    | h w =>
    change (∑ s, if P (selfSum w.1 s) (average w.1) (linking w.1 s) then (1 : ℝ) else 0) / 2
      = (orientations P w.1 : ℝ) / 2
    rw [orientations, Finset.sum_boole]
  rw [linkMean, linkProb, Finset.sum_congr rfl fun L _ => h L, ← Finset.sum_div, div_div]
  push_cast
  rfl

/-- Means over links and over words are exponentially close. -/
theorem linkMean_close (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) (hc : c ≠ 3) (B : ℝ)
    (h : ∀ w ∈ W (c - 2), ∀ s, |f (selfSum w s) (average w) (linking w s)| ≤ B) :
    |linkMean f c - wordMean (c - 2) fun w s => f (selfSum w s) (average w) (linking w s)|
      ≤ 24 * B * (1 / 2) ^ (c / 2) := by
  have h1 := average_close c hc (fun L => L.mean f)
    (fun w => (∑ s, f (selfSum w s) (average w) (linking w s)) / 2) (fun _ => rfl) B (by
      intro w hw
      have a := abs_le.1 (h w hw true)
      have b := abs_le.1 (h w hw false)
      rw [Fintype.sum_bool, abs_le]
      constructor <;> linarith)
  rwa [← Finset.sum_div, div_div] at h1

/-! ### Convergence in law -/

/-- The three independent coordinates `(ξ, λ, M + ξ) / √c`. -/
noncomputable def rescaled (c : ℕ) (m x l : ℤ) : Fin 3 → ℝ :=
  ![x / √(c : ℝ), l / √(c : ℝ), (m + x) / √(c : ℝ)]

/-- The variances of the limit. -/
noncomputable def limitVariance : Fin 3 → NNReal := ![1 / 3, 2 / 3, 2 / 3]

/-- Three independent centred normal variables with variances `1/3`, `2/3` and `2/3`. -/
noncomputable def limitLaw : Measure (Fin 3 → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (limitVariance i)

instance : IsProbabilityMeasure limitLaw := by unfold limitLaw; infer_instance

/-- A uniform word in `W n` and a uniform orientation. -/
abbrev Sample (n : ℕ) : Type := {w // w ∈ W n} × Bool

instance (n : ℕ) : MeasurableSpace (Sample n) := ⊤

theorem W_nonempty (n : ℕ) : Nonempty (Sample (n + 2)) := by
  have h := card_W_pos (n := n + 2) (by omega)
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by exact_mod_cast h : 0 < (W (n + 2)).card)
  exact ⟨⟨⟨w, hw⟩, true⟩⟩

/-- The law of a vector for a uniform word in `W (n + 2)` and a uniform orientation. -/
noncomputable def law (n : ℕ) (g : Word → Bool → EuclideanSpace ℝ (Fin 3)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) :=
  haveI := W_nonempty n
  ⟨(PMF.uniformOfFintype (Sample (n + 2))).toMeasure.map fun x => g x.1 x.2,
    Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable⟩

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (g : Word → Bool → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → E) (hF : StronglyMeasurable F) :
    ∫ y, F y ∂(law n g : Measure (EuclideanSpace ℝ (Fin 3)))
      = (1 / (2 * (W (n + 2)).card) : ℝ) • ∑ w ∈ W (n + 2), ∑ s, F (g w s) := by
  have := W_nonempty n
  change ∫ y, F y ∂((PMF.uniformOfFintype (Sample (n + 2))).toMeasure.map fun x => g x.1 x.2) = _
  rw [integral_map (Measurable.of_discrete).aemeasurable hF.aestronglyMeasurable,
    PMF.integral_eq_sum, Finset.smul_sum, ← Finset.sum_coe_sort (W (n + 2)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  simp [Fintype.card_prod, mul_comm]

/-- The convergence in law of Theorem 1, for uniform words. -/
theorem law_words (F : BoundedContinuousFunction (Fin 3 → ℝ) ℝ) :
    Tendsto (fun c => wordMean (c - 2) fun w s =>
      F (rescaled c (selfSum w s) (average w) (linking w s))) atTop (𝓝 (∫ y, F y ∂limitLaw)) := by
  let g (n : ℕ) (w : Word) (s : Bool) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (rescaled (n + 4) (selfSum w s) (average w) (linking w s))
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) :=
    ⟨limitLaw.map (WithLp.toLp 2),
      Measure.isProbabilityMeasure_map (by fun_prop)⟩
  have key : Tendsto (fun n => law n (g n)) atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    have h1 := (tendsto_charFun ⟨t 2, t 0 + t 2, t 1⟩).comp (tendsto_add_atTop_nat 4)
    have h2 : MeasureTheory.charFun (ν : Measure (EuclideanSpace ℝ (Fin 3))) t
        = (Real.exp (-(⟨t 2, t 0 + t 2, t 1⟩ : Param).Q / 2) : ℝ) := by
      change MeasureTheory.charFun ((Measure.pi fun i => gaussianReal 0 (limitVariance i)).map
        (WithLp.toLp 2)) t = _
      rw [charFun_pi]
      simp only [charFun_gaussianReal, Fin.prod_univ_three, ← Complex.exp_add]
      rw [Complex.ofReal_exp]
      congr 1
      simp only [Param.Q, limitVariance, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast
      ring
    rw [h2]
    refine h1.congr fun n => ?_
    rw [charFun_apply, integral_law n (g n) _ (by fun_prop)]
    simp only [Function.comp_apply]
    rw [show n + 4 - 2 = n + 2 from rfl, charFun, charSum, div_eq_inv_mul, Complex.real_smul]
    congr 1
    · push_cast; rw [one_div]
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => ?_
      rw [cis]
      congr 2
      simp only [g, rescaled, Param.scale, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast
      ring
  let e : C(EuclideanSpace ℝ (Fin 3), Fin 3 → ℝ) := ⟨WithLp.ofLp, by fun_prop⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key (F.compContinuous e)
  have h3 : ∫ y, F.compContinuous e y ∂(ν : Measure (EuclideanSpace ℝ (Fin 3)))
      = ∫ y, F y ∂limitLaw := by
    change ∫ y, F.compContinuous e y ∂(limitLaw.map (WithLp.toLp 2)) = _
    rw [integral_map (by fun_prop) (F.compContinuous e).continuous.aestronglyMeasurable]
    rfl
  rw [h3] at h
  refine (tendsto_add_atTop_iff_nat 4).1 (h.congr fun n => ?_)
  rw [integral_law n (g n) _ (F.compContinuous e).continuous.stronglyMeasurable, wordMean,
    show n + 4 - 2 = n + 2 from rfl, smul_eq_mul, one_div, inv_mul_eq_div]
  rfl

/-- The second statement of Theorem 1. For a uniform link in `L_c` and a uniform relative
orientation, `(ξ, λ, M + ξ) / √c` converges in law to three independent centred normal variables
with variances `1/3`, `2/3` and `2/3`. -/
theorem joint_convergence (F : BoundedContinuousFunction (Fin 3 → ℝ) ℝ) :
    Tendsto (fun c => linkMean (fun m x l => F (rescaled c m x l)) c) atTop
      (𝓝 (∫ y, F y ∂limitLaw)) := by
  refine tendsto_of_tendsto_of_dist (law_words F) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := small_error 0 (ε / (‖F‖ + 1) / 2) (by positivity)
  refine ⟨max N 4, fun c hc => ?_⟩
  have h1 := linkMean_close (fun m x l => F (rescaled c m x l)) c
    (by have := le_of_max_le_right hc; omega) ‖F‖
    fun w _ s => F.norm_coe_le_norm _
  have h2 := hN c (le_of_max_le_left hc)
  rw [pow_zero, one_mul, div_div, le_div_iff₀ (by positivity)] at h2
  have h3 : (0 : ℝ) < 24 * (1 / 2) ^ (c / 2) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  nlinarith [norm_nonneg F]

/-! ### Variances for links -/

/-- The variance of a function of `(M, ξ, λ)` for a uniform link and orientation. -/
noncomputable def linkVar (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : ℝ :=
  linkMean (fun m x l => (f m x l - linkMean f c) ^ 2) c

theorem linkMean_square (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) (hc : 0 < Fintype.card (TwoBridgeLink c))
    (a : ℝ) : linkMean (fun m x l => (f m x l - a) ^ 2) c
      = linkMean (fun m x l => f m x l ^ 2) c - 2 * a * linkMean f c + a ^ 2 := by
  have h (L : TwoBridgeLink c) : L.mean (fun m x l => (f m x l - a) ^ 2)
      = L.mean (fun m x l => f m x l ^ 2) - 2 * a * L.mean f + a ^ 2 := by
    induction L using Quotient.inductionOn with
    | h w =>
    simp only [TwoBridgeLink.mean, Quotient.lift_mk, Fintype.sum_bool]
    ring
  have hc' : (0 : ℝ) < Fintype.card (TwoBridgeLink c) := by exact_mod_cast hc
  simp only [linkMean, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem total_le (f : Letter → St → ℤ) (hf : ∀ l x, |f l x| ≤ 1) (w : Word) (x : St) :
    |total f w x| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [total]
  | cons l w ih =>
    rw [total, List.length_cons]
    push_cast
    linarith [abs_add_le (f l x) (total f w (next l x)), hf l x, ih (next l x)]

theorem selfSum_le {n : ℕ} {w : Word} (hw : w ∈ W n) (s : Bool) : |selfSum w s| ≤ n := by
  obtain ⟨h1, h2⟩ := mem_W.1 hw
  rw [selfSum_eq w s h2, ← h1]
  exact total_le dM (by decide) w (.c, s)

theorem average_le {n : ℕ} {w : Word} (hw : w ∈ W n) : |average w| ≤ n := by
  obtain ⟨h1, h2⟩ := mem_W.1 hw
  have a1 := abs_le.1 (selfSum_le hw true)
  have a2 := total_le (fun l _ => dD l) (by decide) w (.c, true)
  rw [total_count, h1, abs_le] at a2
  have a3 := two_mul_average w true h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem linking_le {n : ℕ} {w : Word} (hw : w ∈ W n) (s : Bool) : |linking w s| ≤ n + 1 := by
  obtain ⟨h1, h2⟩ := mem_W.1 hw
  have a1 := total_le dT (by decide) w (.c, s)
  rw [h1, abs_le] at a1
  have a2 := two_mul_linking w s h2
  rw [mixedSum_eq w s h2] at a2
  have a3 : ∀ t, |sgn t| ≤ 1 := by decide
  have a4 := abs_le.1 (a3 s)
  have a5 := abs_le.1 (a3 (final w (.c, s)).2)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a4.1, a4.2, a5.1, a5.2]

/-- The three statistics are at most `c` in absolute value. -/
theorem stats_le {c : ℕ} (hc : 2 ≤ c) {w : Word} (hw : w ∈ W (c - 2)) (s : Bool) :
    |(selfSum w s : ℝ)| ≤ c ∧ |(average w : ℝ)| ≤ c ∧ |(linking w s : ℝ)| ≤ c := by
  have h1 := selfSum_le hw s
  have h2 := average_le hw
  have h3 := linking_le hw s
  have h4 : ((c - 2 : ℕ) : ℤ) = c - 2 := by omega
  rw [h4] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> linarith

theorem wordMean_congr {n : ℕ} {f g : Word → Bool → ℝ} (h : ∀ w ∈ W n, ∀ s, f w s = g w s) :
    wordMean n f = wordMean n g := by
  rw [wordMean, wordMean,
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun s _ => h w hw s]

theorem wordVar_congr {n : ℕ} {f g : Word → Bool → ℝ} (h : ∀ w ∈ W n, ∀ s, f w s = g w s) :
    wordVar n f = wordVar n g := by
  rw [wordVar, wordVar, wordMean_congr h]
  exact wordMean_congr fun w hw s => by rw [h w hw s]

/-- For a statistic of size at most `K c` with mean zero over words, the variances over links and
over words are exponentially close. -/
theorem linkVar_close (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) (hc : 4 ≤ c) (K : ℝ)
    (hb : ∀ w ∈ W (c - 2), ∀ s, |f (selfSum w s) (average w) (linking w s)| ≤ K * c)
    (h0 : wordMean (c - 2) (fun w s => f (selfSum w s) (average w) (linking w s)) = 0) :
    |linkVar f c - wordVar (c - 2) fun w s => f (selfSum w s) (average w) (linking w s)|
      ≤ 600 * K ^ 2 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  have b1 := linkMean_close f c (by omega) (K * c) hb
  have b2 := linkMean_close (fun m x l => f m x l ^ 2) c (by omega) ((K * c) ^ 2) (by
    intro w hw s
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb w hw s) 2)
  have card : 0 < Fintype.card (TwoBridgeLink c) := by
    have h1 := two_mul_card c
    have h2 := card_W_pos (n := c - 2) (by omega)
    have h3 : 0 < (W (c - 2)).card := by exact_mod_cast h2
    omega
  rw [h0, sub_zero] at b1
  rw [linkVar, linkMean_square f c card, wordVar, h0]
  simp only [sub_zero]
  set q : ℝ := (1 / 2) ^ (c / 2) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set a := linkMean f c
  have h1 : a ^ 2 ≤ 576 * K ^ 2 * c ^ 2 * q := by
    have h2 : q ^ 2 ≤ q := by nlinarith
    calc a ^ 2 ≤ (24 * (K * c) * q) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
      _ = 576 * K ^ 2 * c ^ 2 * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [abs_le] at b2 ⊢
  have p : 0 ≤ K ^ 2 * (c : ℝ) ^ 2 * q := by positivity
  constructor <;> nlinarith [sq_nonneg a]

theorem one_le_scale {c : ℕ} (hc : 2 ≤ c) : (1 : ℝ) ≤ (1 / 2) ^ (c / 2) * 2 ^ (c - 2) * 2 := by
  rw [one_div, inv_pow, mul_assoc, ← pow_succ, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The errors in Proposition 8 are small on the scale of the passage from words to links. -/
theorem error_le {c : ℕ} (hc : 4 ≤ c) :
    80 * ((c - 2 : ℕ) : ℝ) / 2 ^ (c - 2) ≤ 40 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  have hc1 : (4 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : ((c - 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast Nat.sub_le c 2
  have h2 := one_le_scale (c := c) (by omega)
  rw [div_le_iff₀ (by positivity)]
  calc 80 * ((c - 2 : ℕ) : ℝ) ≤ 20 * c ^ 2 * 1 := by nlinarith
    _ ≤ 20 * c ^ 2 * ((1 / 2) ^ (c / 2) * 2 ^ (c - 2) * 2) := by gcongr
    _ = _ := by ring

/-- Proposition 8 for links. The variances of `M`, `ξ`, `λ` and `σ = ξ - λ` for a uniform link
in `L_c` and a uniform relative orientation. -/
theorem variances_links (c : ℕ) (hc : 4 ≤ c) :
    |linkVar (fun m _ _ => m) c - (c - 14 / 3)| ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |linkVar (fun _ x _ => x) c - (c / 3 - 4 / 9)| ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |linkVar (fun _ _ l => l) c - (2 * c / 3 + 5 / 18 + 9 / 2 * (-1) ^ c)|
      ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) ∧
    |linkVar (fun _ x l => x - l) c - (c - 1 / 6 + 9 / 2 * (-1) ^ c)|
      ≤ 3000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  have hn : 2 ≤ c - 2 := by omega
  have hc' : ((c - 2 : ℕ) : ℝ) = c - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have sign : (-1 : ℝ) ^ (c - 2) = (-1) ^ c := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [show 4 + n - 2 = n + 2 by omega, pow_add, pow_add]; norm_num
  have bound := fun w (hw : w ∈ W (c - 2)) s => stats_le (by omega : 2 ≤ c) hw s
  obtain ⟨m1, m2, m3, m4⟩ := means (c - 2)
  have hs := fun w (hw : w ∈ W (c - 2)) s => signature_real hw s
  have e1 := linkVar_close (fun m _ _ => m) c hc 1
    (fun w hw s => by rw [one_mul]; exact (bound w hw s).1) m1
  have e2 := linkVar_close (fun _ x _ => x) c hc 1
    (fun w hw s => by rw [one_mul]; exact (bound w hw s).2.1) m2
  have e3 := linkVar_close (fun _ _ l => l) c hc 1
    (fun w hw s => by rw [one_mul]; exact (bound w hw s).2.2) m3
  have e4 := linkVar_close (fun _ x l => x - l) c hc 2
    (fun w hw s => (abs_sub _ _).trans (by linarith [(bound w hw s).2.1, (bound w hw s).2.2]))
    ((wordMean_congr hs).symm.trans m4)
  rw [← wordVar_congr hs] at e4
  have v1 := selfSum_variance (c - 2) hn
  have v2 := average_variance (c - 2) hn
  have v3 := linking_variance (c - 2) hn
  have v4 := signature_variance (c - 2) hn
  have err := error_le hc
  have p : 0 ≤ (c : ℝ) ^ 2 * (1 / 2) ^ (c / 2) := by positivity
  have half : 40 * ((c - 2 : ℕ) : ℝ) / 2 ^ (c - 2) = 80 * ((c - 2 : ℕ) : ℝ) / 2 ^ (c - 2) / 2 := by
    ring
  rw [half] at v1 v2 v3
  rw [sign] at v3 v4
  generalize 80 * ((c - 2 : ℕ) : ℝ) / 2 ^ (c - 2) = r at *
  rw [hc'] at v1 v2 v3 v4
  rw [abs_le] at e1 e2 e3 e4 v1 v2 v3 v4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The correction in formula (8) is exponentially small. -/
theorem correction_le {c : ℕ} (hc : 4 ≤ c) :
    |(48 + (120 - 72 * ((c : ℝ) - 2)) * (-1) ^ (c - 2)) / (2 ^ (c - 2) + 2 * (-1) ^ (c - 2))|
      ≤ 1000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  have hc1 : (4 : ℝ) ≤ c := by exact_mod_cast hc
  set q : ℝ := (1 / 2) ^ (c / 2) with hq
  obtain ⟨d1, d2⟩ := denominator (n := c - 2) (by omega)
  have e1 : (1 : ℝ) ≤ q * 2 ^ (c - 2) * 2 := one_le_scale (by omega)
  rw [abs_div, abs_of_pos d2, div_le_iff₀ d2]
  have e2 : |48 + (120 - 72 * ((c : ℝ) - 2)) * (-1) ^ (c - 2)| ≤ 72 * c + 168 := by
    rcases neg_one_pow_eq_or ℝ (c - 2) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  refine e2.trans ?_
  calc 72 * (c : ℝ) + 168 ≤ 1000 * c ^ 2 * (1 / 4) := by nlinarith
    _ ≤ 1000 * c ^ 2 * (q * 2 ^ (c - 2) * 2 / 4) := by gcongr
    _ = 1000 * c ^ 2 * q * (2 ^ (c - 2) / 2) := by ring
    _ ≤ _ := by gcongr

/-- Theorem 10 for links: `Var(S) = 44c - 144` up to an exponentially small error. Here
`S = 4M - 6ξ` by `score_eq`. -/
theorem score_variance_links (c : ℕ) (hc : 4 ≤ c) :
    |linkVar (fun m x _ => 4 * m - 6 * x) c - (44 * c - 144)|
      ≤ 100000 * c ^ 2 * (1 / 2) ^ (c / 2) := by
  have hs : ∀ w ∈ W (c - 2), ∀ s,
      (score w s : ℝ) = 4 * (selfSum w s : ℝ) - 6 * (average w : ℝ) := by
    intro w hw s
    rw [score_eq w s (mem_W.1 hw).2]; push_cast; ring
  have m : wordMean (c - 2) (fun w s => score w s) = 0 := by
    rw [wordMean, Finset.sum_comm, Finset.sum_eq_zero fun s _ => score_sum _ s, zero_div]
  have e := linkVar_close (fun m x _ => 4 * m - 6 * x) c hc 10 (fun w hw s => by
    obtain ⟨h1, h2, -⟩ := stats_le (by omega : 2 ≤ c) hw s
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) ((wordMean_congr hs).symm.trans m)
  rw [← wordVar_congr hs, score_variance _ (by omega),
    show ((c - 2 : ℕ) : ℝ) = c - 2 by rw [Nat.cast_sub (by omega)]; norm_num] at e
  have h := correction_le hc
  have p : 0 ≤ (c : ℝ) ^ 2 * (1 / 2) ^ (c / 2) := by positivity
  rw [abs_le] at e h ⊢
  constructor <;> linarith

end Writhe
