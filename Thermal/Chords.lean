/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Thermal.FreeEnergy

@[expose] public section

/-!
# Collision sets and the logarithmic interaction

For a diffuse reference measure, the product measure gives full mass to
distinct points. The real logarithm can thus be used without assigning
a finite physical cost to collisions.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal

variable {X : Type*} {n : ℕ}

private theorem prod_ae_ne [MeasurableSpace X] [MeasurableEq X] (ν : Measure X)
    [SigmaFinite ν] [NullSingletonClass ν] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (i : ι) (j : κ) :
    ∀ᵐ z ∂(Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : κ => ν)), z.1 i ≠ z.2 j := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · exact ae_of_all _ fun x =>
      (Measure.ae_eval_ne (fun _ => ν) j (x i)).mono fun _ h => Ne.symm h
  · exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).compl

private theorem split_ne [MeasurableSpace X] [MeasurableEq X] (ν : Measure X)
    [SigmaFinite ν] [NullSingletonClass ν] (p : Fin n → Prop) [DecidablePred p]
    (u : Subtype p) (v : {r // ¬ p r}) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), x u ≠ x v := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => ν) p
  have ht := h.quasiMeasurePreserving.ae (p := fun z => z.1 u ≠ z.2 v) (prod_ae_ne ν u v)
  exact ht

/-- Split off a single coordinate, then apply the null-singleton
property to a coordinate of the complementary product. -/
theorem distinct_ae [MeasurableSpace X] [MeasurableEq X] (ν : Measure X)
    [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), Function.Injective x := by
  suffices h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), ∀ i j, i ≠ j → x i ≠ x j by
    exact h.mono fun _ hx _ _ he => Classical.byContradiction fun hne => hx _ _ hne he
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => False.elim (h hij)
  let u : {r : Fin n // r = i} := ⟨i, rfl⟩
  let v : {r : Fin n // ¬r = i} := ⟨j, Ne.symm hij⟩
  exact (split_ne ν (fun r => r = i) u v).mono fun _ hx _ => hx

variable [MetricSpace X]

/-- On the circle with chordal distance this is the absolute Vandermonde. -/
def chordProduct (x : Fin n → X) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, dist (x i) (x j)

/-- One contribution per unordered pair. -/
def pairSum (x : Fin n → X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, -log (dist (x i) (x j))

theorem chordProduct_nonneg (x : Fin n → X) : 0 ≤ chordProduct x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => dist_nonneg

theorem chordProduct_pos {x : Fin n → X} (hx : Function.Injective x) : 0 < chordProduct x :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ h =>
    dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp h).ne)

theorem pairSum_eq {x : Fin n → X} (hx : Function.Injective x) :
    pairSum x = -log (chordProduct x) := by
  have hp (i : Fin n) (j : Fin n) (hj : j ∈ Finset.Ioi i) :
      dist (x i) (x j) ≠ 0 := (dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)).ne'
  unfold pairSum chordProduct
  rw [log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (hp i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [log_prod (hp i), Finset.sum_neg_distrib]

open scoped ComplexConjugate Topology

/-- Logarithmic potential of a density with respect to angle measure. -/
def circlePotential (ν : Measure Circle) (ρ : Circle → ℝ) (x : Circle) : ℝ :=
  ∫ y, ρ y * -log (dist x y) ∂ν

/-- Positive analytic coefficients of the potential in the convention of Section 5. -/
def circleModes (ν : Measure Circle) (ρ : Circle → ℝ) (k : ℕ) : ℂ :=
  conj (∫ x, (ρ x : ℂ) * (x : ℂ) ^ (k + 1) ∂ν) / ((k : ℂ) + 1)

theorem circle_moment (ν : Measure Circle) (ρ : Circle → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) • conj (circleModes ν ρ k) = ∫ x, (ρ x : ℂ) * (x : ℂ) ^ (k + 1) ∂ν := by
  have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  simp [circleModes, Complex.real_smul, hn, mul_div_cancel₀]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ L : ℝ} {ω ν : Measure Circle}
  [IsFiniteMeasure ν] [NullSingletonClass ν] {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- The actual circle energy and cost. This is conditional on the realisation
of the analytic input and on the specified Abel expansion at positive times. -/
theorem circle_of_model (a : Evolution n γ Circle (circleModes ν ρ)) (model : a.Model E F ω)
    (bd : BoundaryInputs ν a.ref γ chordProduct ρ (circlePotential ν ρ) a.V a.p (angleCost n γ))
    (hγ : 0 < γ) (hn : 0 < n)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have hd := distinct_ae (n := n) ν
  have he := hd.mono fun x hx => congrArg (fun r => P x * r) (pairSum_eq hx)
  have hU : Integrable (fun y => ρ y * circlePotential ν ρ y) ν := by
    obtain ⟨A, _, hu⟩ := bd.potentialBound
    refine (bd.finite.norm.mul_const (|L| + |A|)).mono'
      (bd.density.mul bd.potential).aestronglyMeasurable ?_
    filter_upwards [bd.potentialLimit] with y hy
    have hly : L ≤ circlePotential ν ρ y :=
      ge_of_tendsto hy (eventually_mem_nhdsWithin.mono fun s hs => hl s hs y)
    rw [norm_mul, Real.norm_eq_abs (circlePotential ν ρ y)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_le_abs L, abs_nonneg A], by linarith [hu y, le_abs_self A, abs_nonneg L]⟩)
      (norm_nonneg _)
  dsimp only
  rw [integral_congr_ae he]
  exact (freeEnergy_of_evolution a model bd hγ Circle.measurable_coe Circle.norm_coe
    hl hex (circle_moment ν ρ) hn hP hp hm chordProduct_nonneg
    (hd.mono fun _ hx _ => chordProduct_pos hx) h1 hE (hH.congr he) hU hS).1

end Thermal
