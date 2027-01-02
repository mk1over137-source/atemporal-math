/-
Copyright (c) 2026–2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTensor

@[expose] public section

/-!
# Product comparison for a convergent sequence of temperatures
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/- This adapts the private expansion of StabTangentLimit. All linear terms
vanish exactly at the current parameter. Only the higher terms use the
moving-weight tensor test. -/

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
    {γ : ℕ → ℝ} {g : ℝ} (hp : ∀ j, 0 < γ j)
    (hg : 0 < g) (hlim : Tendsto γ atTop (𝓝 g)) (hu : ∀ j, Integrable (u j) ν)
    {B C : ℝ} (hb : ∀ j, ∫ z, |u j z| ∂ν ≤ B)
    (hc : ∀ j, ∫ z, |u j z / t j| ∂ν ≤ C)
    (hz : ∀ j, ∫ z, u j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (fun z => u j z / t j) k) atTop (𝓝 0))
    (s : Finset (Fin n)) (h : 1 < s.card) :
    Tendsto (fun j => term ν (γ j) (u j) s / (t j)^2) atTop (𝓝 0) := by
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
  have ht := tensor_limit_moving hi hd a hz' hm' hp hg hlim
  refine ht.congr fun j => ?_
  unfold term
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [v, Finset.prod_div_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hcard, ← mul_div_assoc]

private theorem product_limit {u : ℕ → Circle → ℝ} {t : ℕ → ℝ}
    (hν : ν.real univ = 2 * π) {γ : ℕ → ℝ} {g : ℝ} (hp : ∀ j, 0 < γ j)
    (hg : 0 < g) (hlim : Tendsto γ atTop (𝓝 g))
    (hu : ∀ j, Integrable (u j) ν) (hm' : ∀ j, Measurable (u j))
    {B C : ℝ} (hb : ∀ j, ∫ z, |u j z| ∂ν ≤ B)
    (hc : ∀ j, ∫ z, |u j z / t j| ∂ν ≤ C)
    (hz : ∀ j, ∫ z, u j z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (fun z => u j z / t j) k) atTop (𝓝 0)) :
    let I := (Finset.univ : Finset (Fin n)).powerset.erase ∅
    Tendsto (fun j => (∑ s ∈ I, term ν (γ j) (u j) s) / (t j)^2) atTop (𝓝 0) := by
  let I := (Finset.univ : Finset (Fin n)).powerset.erase ∅
  have ht (s) (hs : s ∈ I) :
      Tendsto (fun j => term ν (γ j) (u j) s / (t j)^2) atTop (𝓝 0) := by
    have hs' : 0 < s.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp
      (Finset.mem_erase.mp hs).1)
    rcases eq_or_lt_of_le (show 1 ≤ s.card from hs') with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h.symm
      have hl (j) := linear_vanish hν (hp j).le a (hm' j) (hz j)
      simp only [term, Finset.prod_singleton, hl, zero_div]
      exact tendsto_const_nhds
    exact tensor_term hp hg hlim hu hb hc hz hm s h
  dsimp only
  simpa only [I, Finset.sum_const_zero, Finset.sum_div] using tendsto_finsetSum I ht

/-- The product-marginal mass differs from one by little-o of the marginal
entropy upper bound along sequences whose scaled Fourier coefficients all vanish. -/
theorem marginal_comparison_moving (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) {γ : ℕ → ℝ} {g : ℝ}
    (hp : ∀ j, 0 < γ j) (hg : 0 < g) (hlim : Tendsto γ atTop (𝓝 g))
    {n : ℕ} (hn : 0 < n)
    {ρ : ℕ → Circle → ℝ} (hρ : ∀ j, Measurable (ρ j))
    (h0 : ∀ j z, 0 ≤ ρ j z) (h1 : ∀ j, ∫ z, ρ j z ∂ν = n)
    (hS : ∀ j, Integrable (fun y => ρ j y * log (ρ j y)) ν)
    {T : ℕ → ℝ} (hMT : ∀ j, marginal ν n (ρ j) ≤ T j)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k /
      (Real.sqrt (T j) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun j => ((∫ x, comparison n (γ j) (ρ j) x ∂Measure.pi (fun _ => ν)) - 1) /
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
  have ht := product_limit (n := n) (t := t) hν hp hg hlim hu hm' (fun j => (hs j).2.2.1)
    (fun j => (hs j).2.2.2) (fun j => (hs j).2.1) hmod
  refine ht.congr fun j => ?_
  dsimp only [t]
  rw [decomposition hν (hp j).le hn (hi j), Real.sq_sqrt ((hs j).1.trans (hMT j))]

end Thermal.Stability.Rate.Leading
