/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import PlaneNullCross

/-! # Null-set conventions for the straight polygon kernel

The vertices of two closed triangular paths are six labelled points. Set the
integrand to zero unless those points are in general position. This convention
leaves the integral operator unchanged under the plane-null hypothesis. -/

namespace PlaneNull

open MeasureTheory InfiniteRank KernelRank

noncomputable section

/-- Six vertices, grouped into two directed edges and their closing vertices. -/
def six (e f z : Point × Point) : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → Point :=
  Sum.elim (Sum.elim ![e.1,e.2] ![f.1,f.2]) ![z.1,z.2]

/-- The directed overcrossing sum, zero off general position. -/
def triangleLink (e f z : Point × Point) : ℝ := by
  classical
  exact if GeneralPosition (six e f z) then integrand signed e f z else 0

variable {μ : Measure Point}

private theorem measurable_position {ι : Type*} [Finite ι] :
    MeasurableSet {x : ι → Point | GeneralPosition x} := by
  unfold GeneralPosition
  simp_rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => ?_
  have he : Measurable (fun x : ι → Point => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  exact he isOpen_setOfPred_affineIndependent.measurableSet

private theorem iid_six (μ : Measure Point) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : ((Point × Point) × (Point × Point)) × (Point × Point) =>
      six p.1.1 p.1.2 p.2)
      (((μ.prod μ).prod (μ.prod μ)).prod (μ.prod μ)) (Measure.pi fun _ => μ) := by
  have h₂ := (measurePreserving_finTwoArrow μ).symm
  have h₄ := (measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ)).symm.comp
    (h₂.prod h₂)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 => μ)).symm.comp
    (h₄.prod h₂)

theorem measurable_triangleLink :
    Measurable (fun p : ((Point × Point) × (Point × Point)) × (Point × Point) =>
      triangleLink p.1.1 p.1.2 p.2) := by
  classical
  exact Measurable.ite ((iid_six (Measure.dirac 0)).measurable measurable_position)
    (measurable_integrand signed_measurable) measurable_const

theorem triangleLink_bound (e f z : Point × Point) : ‖triangleLink e f z‖ ≤ 9 := by
  unfold triangleLink
  split
  · exact integrand_bound signed_bound e f z
  · norm_num

/-- The six-vertex convention changes the integrand on a null set. -/
theorem PlanesNull.ae_triangleLink [IsProbabilityMeasure μ] (h : PlanesNull μ) :
    ∀ᵐ p ∂((μ.prod μ).prod (μ.prod μ)).prod (μ.prod μ),
      triangleLink p.1.1 p.1.2 p.2 = integrand signed p.1.1 p.1.2 p.2 := by
  filter_upwards [(iid_six μ).quasiMeasurePreserving.ae (h.ae_generalPosition _)] with p hp
  exact ite_eq_left hp

/-- Integral operator with kernel given by the expected triangle crossing sum. -/
def linkOperator (μ : Measure Point) [IsProbabilityMeasure μ] :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  averageOperator triangleLink measurable_triangleLink
    (C := 9) (fun e f => ae_of_all _ (triangleLink_bound e f))

/-- The expected directed crossing sum acts on real L² by row integration. -/
theorem linkOperator_acts (μ : Measure Point) [IsProbabilityMeasure μ] :
    Acts (average μ triangleLink) (linkOperator μ) := by
  unfold linkOperator averageOperator
  apply operator_acts

/-- The two crossing-sum operators agree, including on L² equivalence classes. -/
theorem PlanesNull.operator_eq [IsProbabilityMeasure μ] (h : PlanesNull μ) :
    linkOperator μ = signedOperator μ := by
  have hs : Acts (average μ (integrand signed)) (signedOperator μ) := by
    unfold signedOperator averageOperator
    apply operator_acts
  have he : ∀ᵐ z ∂(μ.prod μ).prod (μ.prod μ),
      average μ triangleLink z.1 z.2 = average μ (integrand signed) z.1 z.2 := by
    filter_upwards [Measure.ae_ae_of_ae_prod h.ae_triangleLink] with z hz
    exact integral_congr_ae hz
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [linkOperator_acts μ f, hs f, Measure.ae_ae_of_ae_prod he] with x hx hy he'
  rw [hx,hy]
  apply integral_congr_ae
  filter_upwards [he'] with y hxy
  rw [hxy]

/-- Infinite rank for every probability law on vertices giving each plane mass zero. -/
theorem PlanesNull.infinite_rank [IsProbabilityMeasure μ] (h : PlanesNull μ) :
    ¬FiniteDimensional ℝ (LinearMap.range (linkOperator μ).toLinearMap) := by
  rw [h.operator_eq]
  exact h.signed_infinite_rank

end
end PlaneNull
