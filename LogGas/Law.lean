/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import Mathlib

@[expose] public section

/-!
# Any law is at least as expensive as the comonotone one: the pointwise identity

For a kernel `f` on `[0, T]` with `f'' = h ≥ 0` and `f (T - t) = f t`, the energy of a configuration in
`(0, T]` is a sum of one-body terms that depend on the density only, plus
`∫∫ h (t - s) (n - q) (n - q - 1)`, where `n` is the number of points in `(s, t]` and `q` is any
integer-valued function.  The last term is nonnegative.
-/

open Set Filter Topology MeasureTheory intervalIntegral Finset

namespace LogGas

/-- The mixed second difference of `f` as a double integral of `f''`. -/
theorem integral_integral_second_deriv {f f' h : ℝ → ℝ} {T : ℝ} (hh : Continuous h)
    (h1 : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc 0 T, HasDerivAt f' (h t) t)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    ∫ s in (0 : ℝ)..x, ∫ t in y..T, h (t - s) = f (y - x) - f y - f (T - x) + f T := by
  have hf'c : ContinuousOn f' (Icc 0 T) := fun t ht => (h2 t ht).continuousAt.continuousWithinAt
  have e1 : ∀ s ∈ uIcc 0 x, ∫ t in y..T, h (t - s) = f' (T - s) - f' (y - s) := by
    intro s hs
    rw [uIcc_of_le hx] at hs
    refine integral_eq_sub_of_hasDerivAt (f := fun t => f' (t - s)) (fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [uIcc_of_le hy] at ht
    exact (h2 (t - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩).comp_sub_const t s
  rw [intervalIntegral.integral_congr e1,
    integral_eq_sub_of_hasDerivAt (f := fun s => f (y - s) - f (T - s)) (fun s hs => ?_) ?_]
  · simp only [sub_zero]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx]
    refine ContinuousOn.sub (hf'c.comp (by fun_prop) fun s hs => ?_)
      (hf'c.comp (by fun_prop) fun s hs => ?_)
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [uIcc_of_le hx] at hs
    have d1 := (h1 (y - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp_const_sub y s
    have d2 := (h1 (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp_const_sub T s
    exact (d1.sub d2).congr_deriv (by ring)

/-- `1` if the point `x` lies in the window `(z.1, z.2]`, and `0` otherwise. -/
noncomputable def window (z : ℝ × ℝ) (x : ℝ) : ℝ := if z.1 < x ∧ x ≤ z.2 then 1 else 0

theorem window_mul_self (z : ℝ × ℝ) (x : ℝ) : window z x * window z x = window z x := by
  unfold window
  split_ifs <;> simp

theorem abs_window_le (z : ℝ × ℝ) (x : ℝ) : |window z x| ≤ 1 := by
  unfold window
  split_ifs <;> simp

theorem measurable_window : Measurable fun p : (ℝ × ℝ) × ℝ => window p.1 p.2 := by
  unfold window
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))

/-- The set of windows. -/
def windows (T : ℝ) : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Ioc 0 T

theorem measurableSet_windows (T : ℝ) : MeasurableSet (windows T) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem integrableOn_windows {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => h (z.2 - z.1)) (windows T) := by
  have h1 : Continuous fun z : ℝ × ℝ => h (z.2 - z.1) := by fun_prop
  exact (h1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Multiplying `h (t - s)` by a bounded measurable function keeps it integrable. -/
theorem integrableOn_windows_mul {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z ∈ windows T, |g z| ≤ C) :
    IntegrableOn (fun z : ℝ × ℝ => h (z.2 - z.1) * g z) (windows T) := by
  refine Integrable.mul_bdd (c := C) (integrableOn_windows hh T) hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_windows T)] with z hz using hC z hz

/-- The two-body kernel as a superposition of windows. -/
theorem integral_window_mul_window {f f' h : ℝ → ℝ} {T : ℝ} (hh : Continuous h)
    (h1 : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc 0 T, HasDerivAt f' (h t) t)
    (hsymm : ∀ t ∈ Icc 0 T, f (T - t) = f t) {x y : ℝ} (hx : x ∈ Ioc 0 T) (hy : y ∈ Ioc 0 T) :
    ∫ z in windows T, h (z.2 - z.1) * (window z x * window z y) =
      f |x - y| - f x - f y + f T := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, ← sub_add_cancel (f |y - x|) (f y)]
    have := this hy hx (le_of_not_ge hxy)
    simp only [mul_comm (window _ x)]
    rw [this]
    ring
  have hset : ∀ z ∈ windows T, h (z.2 - z.1) * (window z x * window z y) =
      (Iio x ×ˢ Ici y).indicator (fun z : ℝ × ℝ => h (z.2 - z.1)) z := by
    intro z _
    by_cases hz : z ∈ Iio x ×ˢ Ici y
    · rw [indicator_of_mem hz]
      have hz1 : z.1 < x := hz.1
      have hz2 : y ≤ z.2 := hz.2
      simp [window, hz1, hz2, hz1.trans_le hxy, hxy.trans hz2]
    · rw [indicator_of_notMem hz]
      by_cases h3 : z.1 < x
      · have h4 : ¬ y ≤ z.2 := fun h4 => hz ⟨h3, h4⟩
        simp [window, h4]
      · simp [window, h3]
  rw [setIntegral_congr_fun (measurableSet_windows T) hset,
    setIntegral_indicator (measurableSet_Iio.prod measurableSet_Ici)]
  have hinter : windows T ∩ Iio x ×ˢ Ici y = Ioo 0 x ×ˢ Icc y T := by
    ext z
    simp only [windows, Set.mem_inter_iff, mem_prod, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ici,
      Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩
      exact ⟨⟨a1, a5⟩, a6, a4⟩
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      exact ⟨⟨⟨a1, a2.le.trans hx.2⟩, hy.1.trans_le a3, a4⟩, a2, a3⟩
  have hcont : Continuous fun z : ℝ × ℝ => h (z.2 - z.1) := by fun_prop
  rw [hinter, Measure.volume_eq_prod, setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl))]
  have key := integral_integral_second_deriv hh h1 h2 hx.1.le hxy hy.2
  rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo] at key
  have e : ∀ s, ∫ t in Icc y T, h (t - s) = ∫ t in y..T, h (t - s) := fun s => by
    rw [intervalIntegral.integral_of_le hy.2, integral_Icc_eq_integral_Ioc]
  simp only [e]
  rw [key, hsymm x ⟨hx.1.le, hx.2⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  ring

/-- The one-body potential of the configuration identity. -/
noncomputable def potential (N : ℕ) (f h : ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ → ℤ) (x : ℝ) : ℝ :=
  (∫ z in windows T, h (z.2 - z.1) * (2 * q z * window z x)) + 2 * (N - 1) * f x

/-- The constant of the configuration identity. -/
noncomputable def potentialConst (N : ℕ) (f h : ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ → ℤ) : ℝ :=
  -(∫ z in windows T, h (z.2 - z.1) * ((q z : ℝ) ^ 2 + q z)) - N * (N - 1) * f T

theorem sum_sum_erase_window {N : ℕ} (x : Fin N → ℝ) (z : ℝ × ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, window z (x i) * window z (x j) =
      (∑ i, window z (x i)) ^ 2 - ∑ i, window z (x i) := by
  have h : ∀ i, ∑ j ∈ univ.erase i, window z (x i) * window z (x j) =
      window z (x i) * ∑ j, window z (x j) - window z (x i) := fun i => by
    rw [mul_sum, ← sum_erase_add _ _ (mem_univ i), window_mul_self]
    ring
  simp only [h, sum_sub_distrib, ← sum_mul, sq]

/-- **Configuration identity.**  The energy of the configuration `x` is a sum of one-body terms, plus
a constant, plus the integral of `h (t - s) (n - q) (n - q - 1)`, where `n` is the number of points
in the window `(s, t]`. -/
theorem energy_eq_potential_add {N : ℕ} {f f' h : ℝ → ℝ} {T : ℝ} (hh : Continuous h)
    (h1 : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc 0 T, HasDerivAt f' (h t) t)
    (hsymm : ∀ t ∈ Icc 0 T, f (T - t) = f t) {q : ℝ × ℝ → ℤ} (hq : Measurable q) {C : ℝ}
    (hqC : ∀ z ∈ windows T, |(q z : ℝ)| ≤ C) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Ioc 0 T) :
    ∑ i, ∑ j ∈ univ.erase i, f |x i - x j| =
      ∑ i, potential N f h T q (x i) + potentialConst N f h T q +
      ∫ z in windows T, h (z.2 - z.1) *
        ((∑ i, window z (x i) - q z) * (∑ i, window z (x i) - q z - 1)) := by
  have hwm : ∀ i, Measurable fun z => window z (x i) := fun i =>
    measurable_window.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (z, x i))
  have hqm : Measurable fun z => (q z : ℝ) := measurable_from_top.comp hq
  have e1 : ∀ i, ∀ j, f |x i - x j| = (∫ z in windows T, h (z.2 - z.1) *
      (window z (x i) * window z (x j))) + f (x i) + f (x j) - f T := fun i j => by
    rw [integral_window_mul_window hh h1 h2 hsymm (hx i) (hx j)]
    ring
  have i1 : ∀ i j, IntegrableOn (fun z : ℝ × ℝ => h (z.2 - z.1) *
      (window z (x i) * window z (x j))) (windows T) := fun i j =>
    integrableOn_windows_mul hh T ((hwm i).mul (hwm j)) (C := 1 * 1) fun z _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_window_le _ _) (abs_window_le _ _) (abs_nonneg _) zero_le_one
  have i2 : ∀ i, IntegrableOn (fun z : ℝ × ℝ => h (z.2 - z.1) *
      (2 * q z * window z (x i))) (windows T) := fun i =>
    integrableOn_windows_mul hh T ((hqm.const_mul 2).mul (hwm i)) (C := 2 * C * 1) fun z hz => by
      rw [abs_mul, abs_mul, abs_two]
      have := hqC z hz
      have h0 := abs_nonneg (q z : ℝ)
      exact mul_le_mul (by linarith) (abs_window_le _ _) (abs_nonneg _) (by linarith)
  have i3 : IntegrableOn (fun z : ℝ × ℝ => h (z.2 - z.1) * ((q z : ℝ) ^ 2 + q z)) (windows T) :=
    integrableOn_windows_mul hh T ((hqm.pow_const 2).add hqm) (C := C ^ 2 + C) fun z hz => by
      have := hqC z hz
      refine (abs_add_le _ _).trans (add_le_add ?_ this)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have i4 : IntegrableOn (fun z : ℝ × ℝ => ∑ i, ∑ j ∈ univ.erase i, h (z.2 - z.1) *
      (window z (x i) * window z (x j))) (windows T) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j
  have i5 : IntegrableOn (fun z : ℝ × ℝ => ∑ i, h (z.2 - z.1) *
      (2 * q z * window z (x i))) (windows T) := integrable_finsetSum _ fun i _ => i2 i
  have e2 : ∑ i, ∑ j ∈ univ.erase i, ∫ z in windows T, h (z.2 - z.1) *
      (window z (x i) * window z (x j)) =
      ∑ i, (∫ z in windows T, h (z.2 - z.1) * (2 * q z * window z (x i))) -
      (∫ z in windows T, h (z.2 - z.1) * ((q z : ℝ) ^ 2 + q z)) +
      ∫ z in windows T, h (z.2 - z.1) *
        ((∑ i, window z (x i) - q z) * (∑ i, window z (x i) - q z - 1)) := by
    have e3 : ∀ z : ℝ × ℝ, h (z.2 - z.1) *
        ((∑ i, window z (x i) - q z) * (∑ i, window z (x i) - q z - 1)) =
        (∑ i, ∑ j ∈ univ.erase i, h (z.2 - z.1) * (window z (x i) * window z (x j)) -
          ∑ i, h (z.2 - z.1) * (2 * q z * window z (x i))) +
          h (z.2 - z.1) * ((q z : ℝ) ^ 2 + q z) := fun z => by
      have e6 : ∑ i, ∑ j ∈ univ.erase i, h (z.2 - z.1) * (window z (x i) * window z (x j)) =
          h (z.2 - z.1) * ((∑ i, window z (x i)) ^ 2 - ∑ i, window z (x i)) := by
        rw [← sum_sum_erase_window]
        simp only [mul_sum]
      rw [e6, ← mul_sum, ← mul_sum]
      ring
    simp only [e3]
    rw [integral_add (f := fun z : ℝ × ℝ => ∑ i, ∑ j ∈ univ.erase i, h (z.2 - z.1) *
      (window z (x i) * window z (x j)) - ∑ i, h (z.2 - z.1) * (2 * q z * window z (x i)))
      (i4.sub i5) i3, integral_sub i4 i5, integral_finsetSum _ fun i _ => i2 i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
    simp only [integral_finsetSum _ fun j _ => i1 _ j]
    ring
  have hcard : ∀ i : Fin N, ((univ.erase i).card : ℝ) = N - 1 := fun i => by
    have := card_erase_add_one (mem_univ i)
    rw [card_univ, Fintype.card_fin] at this
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have e4 : ∑ i, ∑ j ∈ univ.erase i, (f (x i) + f (x j) - f T) =
      2 * (N - 1) * ∑ i, f (x i) - N * (N - 1) * f T := by
    have e5 : ∀ i, ∑ j ∈ univ.erase i, (f (x i) + f (x j) - f T) =
        (N - 1) * f (x i) + (∑ j, f (x j) - f (x i)) - (N - 1) * f T := fun i => by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hcard, ← sum_erase_add univ (fun j => f (x j)) (mem_univ i)]
      ring
    simp only [e5, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    ring
  calc ∑ i, ∑ j ∈ univ.erase i, f |x i - x j| =
      ∑ i, ∑ j ∈ univ.erase i, (∫ z in windows T, h (z.2 - z.1) *
        (window z (x i) * window z (x j))) +
      ∑ i, ∑ j ∈ univ.erase i, (f (x i) + f (x j) - f T) := by
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [e1]; ring
    _ = _ := by
        rw [e2, e4]
        simp only [potential, potentialConst, sum_add_distrib, ← mul_sum]
        ring

/-- `n (n - 1) ≥ 0` for an integer `n`. -/
theorem int_mul_sub_one_nonneg (n : ℤ) : 0 ≤ (n : ℝ) * (n - 1) := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

theorem exists_int_sum_window {N : ℕ} (x : Fin N → ℝ) (z : ℝ × ℝ) :
    ∑ i, window z (x i) = ((#{i | z.1 < x i ∧ x i ≤ z.2} : ℤ) : ℝ) := by
  simp [window]

/-- The energy is bounded from below by the one-body terms. -/
theorem potential_le_energy {N : ℕ} {f f' h : ℝ → ℝ} {T : ℝ} (hh : Continuous h)
    (h0 : ∀ t, 0 ≤ h t)
    (h1 : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc 0 T, HasDerivAt f' (h t) t)
    (hsymm : ∀ t ∈ Icc 0 T, f (T - t) = f t) {q : ℝ × ℝ → ℤ} (hq : Measurable q) {C : ℝ}
    (hqC : ∀ z ∈ windows T, |(q z : ℝ)| ≤ C) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Ioc 0 T) :
    ∑ i, potential N f h T q (x i) + potentialConst N f h T q ≤
      ∑ i, ∑ j ∈ univ.erase i, f |x i - x j| := by
  rw [energy_eq_potential_add hh h1 h2 hsymm hq hqC hx, le_add_iff_nonneg_right]
  refine integral_nonneg fun z => mul_nonneg (h0 _) ?_
  rw [exists_int_sum_window]
  have := int_mul_sub_one_nonneg (#{i | z.1 < x i ∧ x i ≤ z.2} - q z)
  push_cast at this ⊢
  exact this

end LogGas

#print axioms LogGas.energy_eq_potential_add
#print axioms LogGas.potential_le_energy
