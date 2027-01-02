/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Average
public import LogGas.Law

@[expose] public section

/-!
# Reduction from an arbitrary law to the comonotone one, on the circle

`P` is any probability measure on `N`-point configurations in `(0, 2π]` with the same one-particle
density as the comonotone law.  Then `E_P ∑_{i ≠ j} -log |2 sin ((x i - x j) / 2)|` is at least the
energy of the comonotone law.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

/-! ### Counting -/

/-- The number of the points `τ, τ + 1, ..., τ + N - 1` in `(a, b]`. -/
theorem card_shifts {N : ℕ} {a b τ : ℝ} (ha : 0 ≤ a) (hb : b ≤ N) (hab : a ≤ b)
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ((Finset.univ.filter fun i : Fin N => a < τ + i ∧ τ + i ≤ b).card : ℤ) =
      ⌊b - τ⌋ - ⌊a - τ⌋ := by
  have h1 : (Finset.univ.filter fun i : Fin N => a < τ + i ∧ τ + i ≤ b).card =
      (Finset.Ioc ⌊a - τ⌋ ⌊b - τ⌋).card := by
    refine Finset.card_bij (fun i _ => ((i : ℕ) : ℤ)) (fun i hi => ?_) (fun i _ j _ hij => ?_)
      fun k hk => ?_
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
      refine Finset.mem_Ioc.2 ⟨Int.floor_lt.2 ?_, Int.le_floor.2 ?_⟩ <;> push_cast <;> linarith
    · exact Fin.ext (by exact_mod_cast hij)
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hk
      have h3 := Int.floor_lt.1 h1
      have h4 := Int.le_floor.1 h2
      have h5 : (-1 : ℤ) < k := by
        have : (-1 : ℝ) < k := by linarith [hτ.2]
        exact_mod_cast this
      have h6 : k < N := by
        have : (k : ℝ) < N := by linarith [hτ.1]
        exact_mod_cast this
      have h7 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have h8 : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast h7
      refine ⟨⟨k.toNat, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, h7⟩
      · simp only [h8]
        linarith
      · simp only [h8]
        linarith
  rw [h1, Int.card_Ioc, Int.toNat_of_nonneg]
  have := Int.floor_le_floor (show a - τ ≤ b - τ by linarith)
  omega

/-- This number is `⌊b - a⌋` or `⌊b - a⌋ + 1`. -/
theorem floor_sub_floor (a b τ : ℝ) :
    ((⌊b - τ⌋ - ⌊a - τ⌋ : ℤ) - ⌊b - a⌋ : ℤ) * ((⌊b - τ⌋ - ⌊a - τ⌋ : ℤ) - ⌊b - a⌋ - 1) = 0 := by
  have h1 := Int.floor_le (b - τ)
  have h2 := Int.lt_floor_add_one (b - τ)
  have h3 := Int.floor_le (a - τ)
  have h4 := Int.lt_floor_add_one (a - τ)
  have h5 := Int.floor_le (b - a)
  have h6 := Int.lt_floor_add_one (b - a)
  have e1 : ⌊b - a⌋ < ⌊b - τ⌋ - ⌊a - τ⌋ + 1 := by
    have : (⌊b - a⌋ : ℝ) < ⌊b - τ⌋ - ⌊a - τ⌋ + 1 := by linarith
    exact_mod_cast this
  have e2 : ⌊b - τ⌋ - ⌊a - τ⌋ < ⌊b - a⌋ + 2 := by
    have : (⌊b - τ⌋ - ⌊a - τ⌋ : ℝ) < ⌊b - a⌋ + 2 := by linarith
    exact_mod_cast this
  rcases (show ⌊b - τ⌋ - ⌊a - τ⌋ - ⌊b - a⌋ = 0 ∨ ⌊b - τ⌋ - ⌊a - τ⌋ - ⌊b - a⌋ - 1 = 0 by omega)
    with h | h
  · rw [h, zero_mul]
  · rw [h, mul_zero]

namespace IsInverseCDF

variable {N : ℕ} {X u : ℝ → ℝ}

theorem surjective (h : IsInverseCDF N X u) (hN : 0 < N) : Function.Surjective X := by
  obtain ⟨m, M, hm, -, hb⟩ := h.exists_bounds hN
  refine h.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (X 0) (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop 0] with p hp
    have := h.mul_le_sub (fun p => (hb p).1) hp
    simp only [id]
    linarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_right atBot (X 0) (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot 0] with p hp
    have := h.mul_le_sub (fun p => (hb p).1) hp
    simp only [id]
    linarith

/-- The distribution function. -/
noncomputable def cdf (h : IsInverseCDF N X u) (hN : 0 < N) : ℝ ≃o ℝ :=
  (h.strictMono.orderIsoOfSurjective X (h.surjective hN)).symm

theorem lt_iff (h : IsInverseCDF N X u) (hN : 0 < N) (x p : ℝ) : x < X p ↔ h.cdf hN x < p := by
  rw [cdf, OrderIso.symm_apply_lt]
  rfl

theorem le_iff (h : IsInverseCDF N X u) (hN : 0 < N) (x p : ℝ) : X p ≤ x ↔ p ≤ h.cdf hN x := by
  rw [cdf, OrderIso.le_symm_apply]
  rfl

theorem mem_Ioc_iff (h : IsInverseCDF N X u) (h0 : X 0 = 0) (p : ℝ) :
    X p ∈ Ioc 0 (2 * π) ↔ p ∈ Ioc (0 : ℝ) N := by
  have h1 : X N = 2 * π := by rw [← zero_add (N : ℝ), h.shift, h0, zero_add]
  rw [Set.mem_Ioc, Set.mem_Ioc, ← h1]
  nth_rewrite 1 [← h0]
  rw [h.strictMono.lt_iff_lt, h.strictMono.le_iff_le]

/-- The integer part of the mass of the window `(s, t]`. -/
noncomputable def massFloor (h : IsInverseCDF N X u) (hN : 0 < N) (z : ℝ × ℝ) : ℤ :=
  ⌊max (h.cdf hN z.2 - h.cdf hN z.1) 0⌋

theorem measurable_massFloor (h : IsInverseCDF N X u) (hN : 0 < N) :
    Measurable (h.massFloor hN) := by
  have h1 : Measurable (h.cdf hN) := (h.cdf hN).monotone.measurable
  exact Int.measurable_floor.comp (((h1.comp measurable_snd).sub (h1.comp measurable_fst)).max
    measurable_const)

theorem cdf_mem (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0) {x : ℝ}
    (hx : x ∈ Ioc 0 (2 * π)) : h.cdf hN x ∈ Ioc (0 : ℝ) N := by
  rw [← h.mem_Ioc_iff h0]
  have : X (h.cdf hN x) = x :=
    (h.strictMono.orderIsoOfSurjective X (h.surjective hN)).apply_symm_apply x
  rwa [this]

theorem abs_massFloor_le (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0) {z : ℝ × ℝ}
    (hz : z ∈ windows (2 * π)) : |(h.massFloor hN z : ℝ)| ≤ N := by
  have h1 := h.cdf_mem hN h0 hz.1
  have h2 := h.cdf_mem hN h0 hz.2
  have h3 : (0 : ℤ) ≤ h.massFloor hN z := Int.floor_nonneg.2 (le_max_right _ _)
  rw [abs_of_nonneg (by exact_mod_cast h3)]
  refine (Int.floor_le _).trans (max_le ?_ (Nat.cast_nonneg N))
  linarith [h1.1, h2.2]

/-- For the comonotone law the number of points in a window is the integer part of its mass, or one
more. -/
theorem window_count (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0) {z : ℝ × ℝ}
    (hz : z ∈ windows (2 * π)) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    (∑ i : Fin N, window z (X (τ + i)) - h.massFloor hN z) *
      (∑ i : Fin N, window z (X (τ + i)) - h.massFloor hN z - 1) = 0 := by
  have h1 := h.cdf_mem hN h0 hz.1
  have h2 := h.cdf_mem hN h0 hz.2
  have e1 : ∑ i : Fin N, window z (X (τ + i)) = ((Finset.univ.filter fun i : Fin N =>
      h.cdf hN z.1 < τ + i ∧ τ + i ≤ h.cdf hN z.2).card : ℝ) := by
    simp only [window, h.lt_iff hN, h.le_iff hN]
    simp
  rcases le_total (h.cdf hN z.1) (h.cdf hN z.2) with hle | hle
  · have e2 := card_shifts h1.1.le h2.2 hle hτ
    have e3 : h.massFloor hN z = ⌊h.cdf hN z.2 - h.cdf hN z.1⌋ := by
      rw [massFloor, max_eq_left (sub_nonneg.2 hle)]
    have e4 : ((Finset.univ.filter fun i : Fin N =>
        h.cdf hN z.1 < τ + i ∧ τ + i ≤ h.cdf hN z.2).card : ℝ) =
        ((⌊h.cdf hN z.2 - τ⌋ - ⌊h.cdf hN z.1 - τ⌋ : ℤ) : ℝ) := by
      rw [← e2]
      push_cast
      rfl
    rw [e1, e4, e3]
    exact_mod_cast floor_sub_floor (h.cdf hN z.1) (h.cdf hN z.2) τ
  · have e2 : (Finset.univ.filter fun i : Fin N =>
        h.cdf hN z.1 < τ + i ∧ τ + i ≤ h.cdf hN z.2) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ hi => by linarith [hi.1, hi.2]
    have e3 : h.massFloor hN z = 0 := by
      rw [massFloor, max_eq_right (sub_nonpos.2 hle), Int.floor_zero]
    rw [e1, e2, e3]
    simp

/-- The points of the comonotone law. -/
theorem comonotone_mem (h : IsInverseCDF N X u) (h0 : X 0 = 0) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (i : Fin N) : X (τ + i) ∈ Ioc 0 (2 * π) := by
  rw [h.mem_Ioc_iff h0]
  have h1 : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast i.2
  have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  push_cast at h1
  exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- A law with the density of the comonotone law lives on `(0, 2π]`. -/
theorem ae_mem (h : IsInverseCDF N X u) (h0 : X 0 = 0) {P : Measure (Fin N → ℝ)}
    (hP : ∑ i, P.map (fun x => x i) = (volume.restrict (Ioc (0 : ℝ) N)).map X) :
    ∀ᵐ x ∂P, ∀ i, x i ∈ Ioc 0 (2 * π) := by
  have hXm : Measurable X := h.continuous.measurable
  refine ae_all_iff.2 fun i => ?_
  have hν : ((volume.restrict (Ioc (0 : ℝ) N)).map X) (Ioc 0 (2 * π))ᶜ = 0 := by
    rw [Measure.map_apply hXm measurableSet_Ioc.compl, Measure.restrict_apply
      (hXm measurableSet_Ioc.compl)]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and, h.mem_Ioc_iff h0]
    exact fun h1 h2 => h1 h2
  have h3 : P.map (fun x => x i) (Ioc 0 (2 * π))ᶜ = 0 := by
    refine le_antisymm (le_trans ?_ hν.le) zero_le
    rw [← hP, _root_.sum_apply]
    exact Finset.single_le_sum (f := fun i => P.map (fun x => x i) (Ioc 0 (2 * π))ᶜ)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  rwa [Measure.map_apply (measurable_pi_apply i) measurableSet_Ioc.compl] at h3

/-- **Reduction for a smooth convex symmetric kernel.** -/
theorem comonotone_le_of_smooth (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0)
    {f f' k : ℝ → ℝ} (hf : Measurable f) (hk : Continuous k) (hk0 : ∀ t, 0 ≤ k t)
    (h1 : ∀ t ∈ Icc 0 (2 * π), HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Icc 0 (2 * π), HasDerivAt f' (k t) t)
    (hsymm : ∀ t ∈ Icc 0 (2 * π), f (2 * π - t) = f t)
    {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) = (volume.restrict (Ioc (0 : ℝ) N)).map X)
    {W : (Fin N → ℝ) → ℝ} (hW : Integrable W P)
    (hfW : ∀ᵐ x ∂P, ∑ i, ∑ j ∈ Finset.univ.erase i, f |x i - x j| ≤ W x) :
    ∫ τ in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f |X (τ + i) - X (τ + j)| ≤
      ∫ x, W x ∂P := by
  have hT : (0 : ℝ) ≤ 2 * π := two_pi_pos.le
  set q := h.massFloor hN with hq
  have hqm : Measurable q := h.measurable_massFloor hN
  have hqC : ∀ z ∈ windows (2 * π), |(q z : ℝ)| ≤ N := fun z hz => h.abs_massFloor_le hN h0 hz
  have hXm : Measurable X := h.continuous.measurable
  set Ψ := potential N f k (2 * π) q with hΨ
  set c := potentialConst N f k (2 * π) q with hc
  -- `Ψ` is measurable and bounded
  have hΨm : Measurable Ψ := by
    refine Measurable.add ?_ (hf.const_mul _)
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right (f := fun (x : ℝ) (z : ℝ × ℝ) =>
      k (z.2 - z.1) * (2 * q z * window z x)) (Measurable.stronglyMeasurable ?_)
    have m1 : Measurable fun p : ℝ × (ℝ × ℝ) => window p.2 p.1 :=
      measurable_window.comp measurable_swap
    have m2 : Measurable fun p : ℝ × (ℝ × ℝ) => (q p.2 : ℝ) :=
      measurable_from_top.comp (hqm.comp measurable_snd)
    have m3 : Measurable fun p : ℝ × (ℝ × ℝ) => k (p.2.2 - p.2.1) :=
      hk.measurable.comp (by fun_prop)
    exact m3.mul ((m2.const_mul 2).mul m1)
  have hfc : ContinuousOn f (Icc 0 (2 * π)) := fun t ht =>
    (h1 t ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨D, hD⟩ : ∃ D, ∀ x ∈ Ioc 0 (2 * π), ‖Ψ x‖ ≤ D := by
    refine ⟨(∫ z in windows (2 * π), k (z.2 - z.1) * (2 * N)) + |2 * ((N : ℝ) - 1)| * C,
      fun x hx => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ ((integrableOn_windows hk _).mul_const _)
        (measurableSet_windows _) fun z hz => ?_
      · refine Integrable.norm (integrableOn_windows_mul hk _ (C := 2 * N * 1) ?_ fun z hz => ?_)
        · exact ((measurable_from_top.comp hqm : Measurable fun z => (q z : ℝ)).const_mul 2).mul
            (measurable_window.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (z, x)))
        · rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (by linarith [hqC z hz]) (abs_window_le _ _) (abs_nonneg _) (by positivity)
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 _), Real.norm_eq_abs, abs_mul, abs_mul,
          abs_two]
        refine mul_le_mul_of_nonneg_left ?_ (hk0 _)
        rw [← mul_one (2 * (N : ℝ))]
        exact mul_le_mul (by linarith [hqC z hz]) (abs_window_le _ _) (abs_nonneg _) (by positivity)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
  -- integrability of `Ψ ∘ X`
  have hΨX : IntegrableOn (fun p => Ψ (X p)) (Ioc (0 : ℝ) N) := by
    refine Integrable.of_bound (hΨm.comp hXm).aestronglyMeasurable D ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    exact hD _ ((h.mem_Ioc_iff h0 p).2 hp)
  have hΨν : Integrable Ψ (∑ i, P.map (fun x => x i)) := by
    rw [hP, integrable_map_measure hΨm.aestronglyMeasurable hXm.aemeasurable]
    exact hΨX
  have hΨi : ∀ i, Integrable Ψ (P.map (fun x => x i)) := fun i =>
    (integrable_finsetSum_measure.1 hΨν) i (Finset.mem_univ i)
  have hΨP : ∀ i, Integrable (fun x : Fin N → ℝ => Ψ (x i)) P := fun i =>
    (integrable_map_measure hΨm.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 (hΨi i)
  have hmem := h.ae_mem h0 hP
  -- the comonotone energy is the integral of the potential
  have e1 : ∫ τ in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f |X (τ + i) - X (τ + j)| =
      ∫ τ in (0 : ℝ)..1, (∑ i ∈ Finset.range N, Ψ (X (i + τ)) + c) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le zero_le_one] at hτ
    rw [energy_eq_potential_add hk h1 h2 hsymm hqm hqC (h.comonotone_mem h0 hτ),
      ← Fin.sum_univ_eq_sum_range (fun i => Ψ (X (i + τ)))]
    simp only [add_comm _ τ]
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (measurableSet_windows _) fun z hz => ?_,
      MeasureTheory.integral_zero, add_zero]
    simp only
    rw [h.window_count hN h0 hz hτ, mul_zero]
  have hNN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨s1, s2⟩ := sum_integral_shift (N := N) (g := fun p => Ψ (X p))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hNN).2 hΨX)
  have e2 : ∫ τ in (0 : ℝ)..1, (∑ i ∈ Finset.range N, Ψ (X (i + τ)) + c) =
      (∫ p in (0 : ℝ)..N, Ψ (X p)) + c := by
    have s3 := IntervalIntegrable.sum _ s1
    simp only [Finset.sum_fn] at s3
    rw [intervalIntegral.integral_add s3 intervalIntegrable_const,
      intervalIntegral.integral_finsetSum s1, s2]
    simp
  have e3 : ∫ p in (0 : ℝ)..N, Ψ (X p) = ∑ i, ∫ x, Ψ (x i) ∂P := by
    rw [intervalIntegral.integral_of_le hNN,
      ← integral_map hXm.aemeasurable hΨm.aestronglyMeasurable, ← hP,
      integral_finsetSum_measure fun i _ => hΨi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_map (measurable_pi_apply i).aemeasurable hΨm.aestronglyMeasurable]
  rw [e1, e2, e3, ← integral_finsetSum _ fun i _ => hΨP i]
  have e4 : (∫ x, ∑ i, Ψ (x i) ∂P) + c = ∫ x, (∑ i, Ψ (x i) + c) ∂P := by
    rw [integral_add (integrable_finsetSum _ fun i _ => hΨP i) (integrable_const _)]
    simp
  rw [e4]
  refine integral_mono_ae ((integrable_finsetSum _ fun i _ => hΨP i).add (integrable_const _)) hW ?_
  filter_upwards [hfW, hmem] with x hx hx2
  exact (potential_le_energy hk hk0 h1 h2 hsymm hqm hqC hx2).trans hx

end IsInverseCDF

end LogGas

#print axioms LogGas.IsInverseCDF.comonotone_le_of_smooth
