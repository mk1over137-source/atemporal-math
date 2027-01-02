/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabTangent
public import Thermal.StabTangentKL
public import Thermal.StabTangentWeak

@[expose] public section

/-!
# The error in the product-marginal Gibbs comparison

All terms of degree one disappear by the uniform projections of the reference
ensemble. In each term of higher degree, scale exactly two factors by the
square root of the marginal entropy. The resulting tensor integrals tend to zero
as soon as every scaled moment tends to zero.
-/

open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem linear_vanish (hν : ν.real univ = 2 * π) (hγ : 0 ≤ γ)
    (i : Fin n) {u : Circle → ℝ} (hu : Measurable u) (hz : ∫ z, u z ∂ν = 0) :
    (∫ x, Sharp.P n γ x * u (x i) ∂Measure.pi (fun _ => ν)) = 0 := by
  let L := ensemble ν (chordProduct (n := n)) γ (angleCost n γ)
  have he : (∫ x, u (x i) ∂L) = 0 := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hu.aestronglyMeasurable,
      Sharp.projection ν hν hγ, integral_smul_measure, hz, smul_zero]
  change (∫ x, u (x i) ∂(Measure.pi fun _ => ν).withDensity
    (fun x => ENNReal.ofReal (Sharp.P n γ x))) = 0 at he
  rw [integral_withDensity_eq_integral_toReal_smul
    (Sharp.P_continuous n hγ).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [ENNReal.toReal_ofReal (Sharp.P_nonneg _ _ _), smul_eq_mul] using he

private theorem restricted_product {ν : Measure Circle} [IsFiniteMeasure ν]
    (s : Finset (Fin n)) {u : Circle → ℝ}
    (hu : Integrable u ν) (hγ : 0 ≤ γ) :
    Integrable (fun x => Sharp.P n γ x * ∏ i ∈ s, u (x i)) (Measure.pi fun _ => ν) := by
  let v (i : Fin n) (z : Circle) := if i ∈ s then u z else 1
  have hi (i : Fin n) : Integrable (v i) ν := by
    by_cases h : i ∈ s
    · simpa [v, h] using hu
    · simp [v, h]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.P_continuous n hγ).continuousOn
  have hj := (Integrable.fintype_prod (f := v) (μ := fun _ => ν) hi).bdd_mul
    (Sharp.P_continuous n hγ).aestronglyMeasurable (ae_of_all _ fun x => hB x (mem_univ _))
  simp only [v, Finset.prod_ite_mem, Finset.univ_inter] at hj
  exact hj

private def term (ν : Measure Circle) (γ : ℝ) (u : Circle → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∫ x, Sharp.P n γ x * ∏ i ∈ s, u (x i) ∂Measure.pi (fun _ => ν)

private theorem decomposition (hν : ν.real univ = 2 * π) (hγ : 0 ≤ γ)
    (hn : 0 < n) {ρ : Circle → ℝ} (hi : Integrable ρ ν) :
    let c := (n : ℝ) / (2 * π)
    let u z := (ρ z - c) / c
    (∫ x, comparison n γ ρ x ∂Measure.pi (fun _ => ν)) - 1 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, term ν γ u s := by
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  let u z := (ρ z - c) / c
  have hu : Integrable u ν := (hi.sub' (integrable_const c)).div_const _
  have he (x : Fin n → Circle) : comparison n γ ρ x =
      ∑ s ∈ Finset.univ.powerset, Sharp.P n γ x * ∏ i ∈ s, u (x i) := by
    rw [← Finset.mul_sum, ← Finset.prod_one_add]
    unfold comparison
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change ρ (x i) / c = 1 + (ρ (x i) - c) / c
    rw [sub_div, div_self hc.ne']; ring
  have hE : term ν γ u (∅ : Finset (Fin n)) = 1 := by
    simp [term, Sharp.P_mass ν hν n hγ]
  change _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, term ν γ u s
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => restricted_product s hu hγ),
    Finset.sum_erase_eq_sub (by simp), hE]
  rfl

private theorem tensor_term {ν : Measure Circle} [IsFiniteMeasure ν]
    {u : ℕ → Circle → ℝ} {t : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hu : ∀ j, Integrable (u j) ν)
    {B C : ℝ} (hb : ∀ j, ∫ z, |u j z| ∂ν ≤ B)
    (hc : ∀ j, ∫ z, |u j z / t j| ∂ν ≤ C)
    (hz : ∀ j, ∫ z, u j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (fun z => u j z / t j) k) atTop (𝓝 0))
    (s : Finset (Fin n)) (h : 1 < s.card) :
    Tendsto (fun j => term ν γ (u j) s / (t j)^2) atTop (𝓝 0) := by
  obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.mp h
  let p : Finset (Fin n) := {a, b}
  have hcard : p.card = 2 := by simp [p, hab]
  have hps : p ⊆ s := by
    intro i hi'
    simp only [p, Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl
    · exact ha
    · exact hb'
  let v (j : ℕ) (i : Fin n) (z : Circle) :=
    (if i ∈ s then u j z else 1) / (if i ∈ p then t j else 1)
  have hi (j i) : Integrable (v j i) ν := by
    unfold v
    refine Integrable.div_const ?_ _
    by_cases h : i ∈ s <;> simp [h, hu]
  have hd (j i) : ∫ z, |v j i z| ∂ν ≤ max (max B C) (ν.real univ) := by
    by_cases h : i ∈ p
    · simp only [v, ite_eq_left h, ite_eq_left (hps h)]
      exact le_max_of_le_left (le_max_of_le_right (hc j))
    simp only [v, ite_eq_right h, div_one]
    by_cases h' : i ∈ s
    · simp only [ite_eq_left h']
      exact le_max_of_le_left (le_max_of_le_left (hb j))
    simp [h', integral_const]
  have hz' (j) : ∫ z, v j a z ∂ν = 0 := by simp [v, p, ha, integral_div, hz]
  have hm' (k) : Tendsto (fun j => circleModes ν (v j a) k) atTop (𝓝 0) := by
    simpa only [v, ha, p, Finset.mem_insert, true_or, ite_true] using hm k
  have ht := tensor_limit ν hi hd a hz' hm' (Sharp.P_continuous n hγ)
  refine ht.congr fun j => ?_
  unfold term
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [v, Finset.prod_div_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hcard, ← mul_div_assoc]

private theorem product_limit {u : ℕ → Circle → ℝ} {t : ℕ → ℝ}
    (hν : ν.real univ = 2 * π) (hγ : 0 ≤ γ)
    (hu : ∀ j, Integrable (u j) ν) (hm' : ∀ j, Measurable (u j))
    {B C : ℝ} (hb : ∀ j, ∫ z, |u j z| ∂ν ≤ B)
    (hc : ∀ j, ∫ z, |u j z / t j| ∂ν ≤ C)
    (hz : ∀ j, ∫ z, u j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (fun z => u j z / t j) k) atTop (𝓝 0)) :
    let I := (Finset.univ : Finset (Fin n)).powerset.erase ∅
    Tendsto (fun j => (∑ s ∈ I, term ν γ (u j) s) / (t j)^2) atTop (𝓝 0) := by
  let I := (Finset.univ : Finset (Fin n)).powerset.erase ∅
  have ht (s) (hs : s ∈ I) :
      Tendsto (fun j => term ν γ (u j) s / (t j)^2) atTop (𝓝 0) := by
    have hs' : 0 < s.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp
      (Finset.mem_erase.mp hs).1)
    rcases eq_or_lt_of_le (show 1 ≤ s.card from hs') with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h.symm
      have hl (j) := linear_vanish hν hγ a (hm' j) (hz j)
      simp only [term, Finset.prod_singleton, hl, zero_div]
      exact tendsto_const_nhds
    exact tensor_term hγ hu hb hc hz hm s h
  dsimp only
  simpa only [I, Finset.sum_const_zero, Finset.sum_div] using tendsto_finsetSum I ht

/-- The relative fluctuation and its entropy rescaling are both bounded in L¹. -/
theorem scaled_bound {ν : Measure Circle} [IsFiniteMeasure ν]
    (hν : ν.real univ = 2 * π) (hn : 0 < n) {ρ : Circle → ℝ}
    (h0 : ∀ z, 0 ≤ ρ z) (hm : ∫ z, ρ z ∂ν = n)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν)
    (T : ℝ) (hT : marginal ν n ρ ≤ T) :
    let M := marginal ν n ρ
    let c := (n : ℝ) / (2 * π)
    let u z := (ρ z - c) / c
    0 ≤ M ∧ (∫ z, u z ∂ν) = 0 ∧ (∫ z, |u z| ∂ν) ≤ 2 * n / c ∧
      (∫ z, |u z / √T| ∂ν) ≤ √(4 * n) / c := by
  let M := marginal ν n ρ
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  have hc' : 2 * π * c = n := by unfold c; field_simp
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hk := marginal_pinsker ν hν hn h0 hm hS
  have hm' : 0 ≤ M := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hk) (by positivity)
  refine ⟨hm', ?_, ?_, ?_⟩
  · dsimp only
    rw [integral_div, integral_sub hi (integrable_const c), hm, integral_const, hν, smul_eq_mul,
      hc', sub_self, zero_div]
  · have ha : Integrable (fun z => ρ z + c) ν := hi.add (integrable_const c)
    have hb := integral_mono ((hi.sub' (integrable_const c)).abs) ha fun z => by
      dsimp only
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h0 z), abs_of_pos hc])
    rw [integral_add hi (integrable_const c), hm, integral_const, hν, smul_eq_mul, hc'] at hb
    change (∫ z, |(ρ z - c) / c| ∂ν) ≤ 2 * n / c
    simp_rw [abs_div, abs_of_pos hc, integral_div, two_mul]
    exact div_le_div_of_nonneg_right hb hc.le
  · change (∫ z, |(ρ z - c) / c / √T| ∂ν) ≤ √(4 * n) / c
    simp_rw [abs_div, abs_of_pos hc, abs_of_nonneg (sqrt_nonneg _), integral_div]
    rcases (sqrt_nonneg T).eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    rw [div_le_iff₀ h, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (hk.trans (mul_le_mul_of_nonneg_left hT (by positivity)))

/-- Nonconstant modes are unchanged by the shift before rescaling. -/
theorem scaled_mode {ρ : Circle → ℝ} (hi : Integrable ρ ν)
    (c t : ℝ) (k : ℕ) :
    circleModes ν (fun z => (ρ z - c) / c / t) k =
      circleModes ν ρ k / (t : ℂ) / (c : ℂ) := by
  have hz : ∫ z, (z : ℂ) ^ (k + 1) ∂ν = 0 := by
    simpa using Dyson.mixed_moment ν 0 (k + 1)
  have hm : Integrable (fun z : Circle => (z : ℂ) ^ (k + 1)) ν :=
    (show Continuous (fun z : Circle => (z : ℂ) ^ (k + 1)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun z => (ρ z : ℂ) * (z : ℂ) ^ (k + 1)) ν :=
    (hi.ofReal (𝕜 := ℂ)).mul_bdd hm.aestronglyMeasurable (c := 1) (ae_of_all _ fun z => by
      simp [norm_pow, Circle.norm_coe])
  simp only [circleModes, Complex.ofReal_div, Complex.ofReal_sub, div_mul_eq_mul_div,
    sub_mul, integral_div, integral_sub hi' (hm.const_mul _), integral_const_mul, hz, mul_zero,
    sub_zero, map_div₀, Complex.conj_ofReal]
  simp only [div_eq_mul_inv]
  ring

/-- The product-marginal mass differs from one by little-o of the marginal
entropy upper bound along sequences whose scaled Fourier coefficients all vanish. -/
theorem marginal_comparison_limit (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 0 < n)
    {ρ : ℕ → Circle → ℝ} (hρ : ∀ j, Measurable (ρ j))
    (h0 : ∀ j z, 0 ≤ ρ j z) (h1 : ∀ j, ∫ z, ρ j z ∂ν = n)
    (hS : ∀ j, Integrable (fun y => ρ j y * log (ρ j y)) ν)
    {T : ℕ → ℝ} (hMT : ∀ j, marginal ν n (ρ j) ≤ T j)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k /
      (Real.sqrt (T j) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun j => ((∫ x, comparison n γ (ρ j) x ∂Measure.pi (fun _ => ν)) - 1) /
      T j) atTop (𝓝 0) := by
  let c := (n : ℝ) / (2 * π)
  let u j z := (ρ j z - c) / c
  let t j := √(T j)
  have hi (j) := Integrable.of_integral_ne_zero ((h1 j).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hu (j) : Integrable (u j) ν := ((hi j).sub' (integrable_const c)).div_const _
  have hm' (j) : Measurable (u j) := ((hρ j).sub measurable_const).div_const c
  have hs (j) := scaled_bound hν hn (h0 j) (h1 j) (hS j) (T j) (hMT j)
  have hmod (k) : Tendsto (fun j => circleModes ν (fun z => u j z / t j) k) atTop (𝓝 0) := by
    simp only [u, scaled_mode (hi _)]
    simpa only [zero_div] using (hm k).div_const (c : ℂ)
  have ht := product_limit (n := n) (t := t) hν hγ hu hm' (fun j => (hs j).2.2.1)
    (fun j => (hs j).2.2.2) (fun j => (hs j).2.1) hmod
  refine ht.congr fun j => ?_
  dsimp only [t]
  rw [decomposition hν hγ hn (hi j), Real.sq_sqrt ((hs j).1.trans (hMT j))]

end Thermal.Stability
