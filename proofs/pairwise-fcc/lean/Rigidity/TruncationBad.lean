/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.TruncationDefs

/-!
# Lipschitz truncation: measure of the bad set (Vitali covering with cubes)

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

/-- **Weak-type estimate for the bad set.** If `Ω ∩ cube x r` has volume at least `rⁿ` for all
`x ∈ Ω` and `r ∈ (0, r0]`, then `|{M g > t}| ≤ 10ⁿ/(t-s) ∫_{Ω ∩ {g > s}} g` for `0 ≤ s < t`.
Proof: Vitali covering (`Vitali.exists_disjoint_subfamily_covering_enlargement`, `τ = 2`) of the
bad set by the sets `Ω ∩ cube x r`; every bad point `a` lies in `cube b (3 r_b)` for a selected
`b` (only the centres need to be covered), and `6ⁿ ≤ 10ⁿ`. -/
theorem volume_badSet_le {Ω : Set (E n)} (hΩ : MeasurableSet Ω) {r0 : ℝ}
    (hdens : ∀ x ∈ Ω, ∀ r ∈ Ioc 0 r0, r ^ n ≤ volume.real (Ω ∩ cube x r))
    {g : E n → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : IntegrableOn g Ω) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    volume (badSet Ω g r0 t) ≤
      ENNReal.ofReal (10 ^ n / (t - s) * ∫ y in Ω ∩ {y | s < g y}, g y) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hc0 : (0 : ℝ) ≤ 10 ^ n / (t - s) := div_nonneg (by positivity) hts.le
  set S : Set (E n) := {y | s < g y} with hS
  set f : E n → ℝ := S.indicator g with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => Set.indicator_nonneg (fun y _ => hg0 y) y
  have hgf : ∀ y, g y ≤ s + f y := by
    intro y
    by_cases hy : s < g y
    · have : f y = g y := Set.indicator_of_mem (s := S) hy g
      linarith
    · have : f y = 0 := Set.indicator_of_notMem (s := S) hy g
      push Not at hy
      linarith
  have hSm : NullMeasurableSet S (volume.restrict Ω) :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hg.aestronglyMeasurable
  have hfint : IntegrableOn f Ω := by
    refine hg.mono' (hg.aestronglyMeasurable.indicator₀ hSm) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    exact Set.indicator_le_self' (fun y _ => hg0 y) y
  have hfS : ∫ y in Ω, f y = ∫ y in Ω ∩ S, g y := by
    rw [integral_indicator₀ hSm, Measure.restrict_restrict' hΩ, inter_comm]
  -- choose radii
  have hex : ∀ x, ∃ r : ℝ, x ∈ badSet Ω g r0 t →
      r ∈ Ioc 0 r0 ∧ t * volume.real (Ω ∩ cube x r) < ∫ y in Ω ∩ cube x r, g y := by
    intro x
    by_cases hx : x ∈ badSet Ω g r0 t
    · obtain ⟨r, hr, h⟩ := hx.2
      exact ⟨r, fun _ => ⟨hr, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hex
  set T := badSet Ω g r0 t with hT
  set B : E n → Set (E n) := fun x => Ω ∩ cube x (r x) with hB
  have hBm : ∀ x, MeasurableSet (B x) := fun x => hΩ.inter (measurableSet_cube _ _)
  have hcube_mem : ∀ x ∈ T, x ∈ cube x (r x) := fun x hx i => by simp [(hr x hx).1.1]
  have hBfin : ∀ x, volume (B x) ≠ ⊤ := fun x =>
    ((measure_mono inter_subset_right).trans_lt (by
      rw [volume_cube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne
  -- key estimate per point
  have hkey : ∀ x ∈ T, (t - s) * volume.real (B x) < ∫ y in B x, f y := by
    intro x hx
    have h1 := (hr x hx).2
    have hint : IntegrableOn g (B x) := hg.mono_set inter_subset_left
    have hintf : IntegrableOn f (B x) := hfint.mono_set inter_subset_left
    have hconst : IntegrableOn (fun _ => s) (B x) := integrableOn_const (hBfin x)
    have h2 : ∫ y in B x, g y ≤ ∫ y in B x, (s + f y) :=
      setIntegral_mono hint (hconst.add hintf) hgf
    rw [integral_add hconst hintf, setIntegral_const, smul_eq_mul] at h2
    linarith
  obtain ⟨u, huT, hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement B T r 2 one_lt_two
      (fun a ha => (hr a ha).1.1.le) r0 (fun a ha => (hr a ha).1.2)
      (fun a ha => ⟨a, ha.1, hcube_mem a ha⟩)
  have hpos : ∀ x ∈ T, 0 < volume (B x) := by
    intro x hx
    have h1 := hdens x hx.1 (r x) (hr x hx).1
    have h2 : 0 < r x ^ n := pow_pos (hr x hx).1.1 n
    have h3 : 0 < volume.real (B x) := lt_of_lt_of_le h2 h1
    refine pos_iff_ne_zero.2 fun h => ?_
    simp [Measure.real, B, h] at h3
  have hudisj' : Pairwise (Function.onFun Disjoint fun i : u => B i) :=
    fun i j hij => hudisj i.2 j.2 (Subtype.coe_injective.ne hij)
  have hu_count : u.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume)
      (As := fun i : u => B i) (fun i => hBm i) hudisj'
    have heq : {i : u | 0 < volume (B i)} = univ :=
      eq_univ_of_forall fun i => hpos i (huT i.2)
    rw [heq, countable_univ_iff] at this
    exact countable_coe_iff.1 this
  have := hu_count.to_subtype
  have hcov : T ⊆ ⋃ b ∈ u, cube b (3 * r b) := by
    intro a ha
    obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hab⟩ := hucov a ha
    refine mem_biUnion hbu fun i => ?_
    have h1 := hza.2 i
    have h2 := hzb.2 i
    calc |a i - b i| = |(z i - b i) - (z i - a i)| := by ring_nf
      _ ≤ |z i - b i| + |z i - a i| := abs_sub _ _
      _ < r b + r a := by linarith
      _ ≤ 3 * r b := by linarith
  have hb : ∀ b ∈ T, volume (cube b (3 * r b)) ≤
      ENNReal.ofReal (10 ^ n / (t - s)) * ∫⁻ y in B b, ENNReal.ofReal (f y) := by
    intro b hb
    have hrb := (hr b hb).1.1
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint.mono_set inter_subset_left)
      (Filter.Eventually.of_forall hf0), ← ENNReal.ofReal_mul hc0, volume_cube,
      ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hd := hdens b hb.1 (r b) (hr b hb).1
    have hk := hkey b hb
    have hk' := mul_le_mul_of_nonneg_left hk.le (by positivity : (0 : ℝ) ≤ 10 ^ n)
    calc (2 * (3 * r b)) ^ n = 6 ^ n * r b ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ 10 ^ n * r b ^ n := by gcongr; norm_num
      _ ≤ 10 ^ n * volume.real (B b) := by gcongr
      _ ≤ 10 ^ n / (t - s) * ∫ y in B b, f y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hts]
          linarith
  calc volume T ≤ volume (⋃ b ∈ u, cube b (3 * r b)) := measure_mono hcov
    _ ≤ ∑' b : u, volume (cube (b : E n) (3 * r b)) := measure_biUnion_le _ hu_count _
    _ ≤ ∑' b : u, ENNReal.ofReal (10 ^ n / (t - s)) *
          ∫⁻ y in B b, ENNReal.ofReal (f y) := tsum_le_tsum fun b => hb b (huT b.2)
    _ = ENNReal.ofReal (10 ^ n / (t - s)) *
          ∫⁻ y in ⋃ b : u, B b, ENNReal.ofReal (f y) := by
        rw [ENNReal.tsum_mul_left,
          lintegral_iUnion (s := fun b : u => B b) (fun b => hBm b) hudisj']
    _ ≤ ENNReal.ofReal (10 ^ n / (t - s)) * ∫⁻ y in Ω, ENNReal.ofReal (f y) := by
        gcongr
        exact iUnion_subset fun b => inter_subset_left
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hf0), hfS,
          ← ENNReal.ofReal_mul hc0]

end Rigidity.Truncation
