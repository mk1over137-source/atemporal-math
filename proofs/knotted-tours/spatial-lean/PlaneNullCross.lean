/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import PlaneNullProjection
import PlaneNullChains
import LinkParityEuclid

/-! # The signed straight-edge kernel

Count directed crossings with the first edge over the second. The horizontal
directions of the two edges and the difference of the graph slopes determine
the crossing sign. Zero is used on ties in width, slope, or depth. -/

namespace PlaneNull
open MeasureTheory LinkParity

noncomputable section

private abbrev Edge := Point × Point

private def depthSlope (e : Edge) : ℝ := (e.2 2 - e.1 2) / (e.2 0 - e.1 0)

private def offset (e : Edge) : ℝ := e.1 1 - slope e * e.1 0

private def cut (e f : Edge) : ℝ := (offset f - offset e) / (slope e - slope f)

private def depth (e : Edge) (t : ℝ) : ℝ :=
  depthSlope e * t + (e.1 2 - depthSlope e * e.1 0)

private def left (e : Edge) := min (e.1 0) (e.2 0)

private def right (e : Edge) := max (e.1 0) (e.2 0)

private def over (e f : Edge) : Prop :=
  max (left e) (left f) < cut e f ∧ cut e f < min (right e) (right f) ∧
    depth f (cut e f) < depth e (cut e f)

private def sign (a b : ℝ) : ℤ := if a < b then 1 else -1

private def good (e f : Edge) : Prop :=
  e.1 0 ≠ e.2 0 ∧ f.1 0 ≠ f.2 0 ∧ slope e ≠ slope f

/-- Contribution of an oriented overcrossing, set to zero on projection ties. -/
def signed (e f : Point × Point) : ℤ := by
  classical
  exact if good e f ∧ over e f then
    sign (e.1 0) (e.2 0) * sign (f.1 0) (f.2 0) * sign (slope e) (slope f)
    else 0

private theorem over_piece {e f : Edge} (he : e.1 0 ≠ e.2 0) (hf : f.1 0 ≠ f.2 0)
    (h : slope e ≠ slope f) : over e f ↔ (piece e he).Over (piece f hf) := by
  have eq (u : ℝ) : ((piece e he).atX u).y = ((piece f hf).atX u).y ↔ u = cut e f := by
    change slope e * u + offset e = slope f * u + offset f ↔ u = _
    rw [cut, eq_div_iff (sub_ne_zero.mpr h)]
    constructor <;> intro hh <;> linarith
  constructor
  · rintro ⟨hl,hr,hz⟩
    exact ⟨cut e f, ⟨hl,hr⟩, (eq _).mpr rfl, hz⟩
  · rintro ⟨u,⟨hl,hr⟩,hy,hz⟩
    obtain rfl := (eq _).mp hy
    exact ⟨hl,hr,hz⟩

private theorem sign_rev {a b : ℝ} (h : a ≠ b) : sign b a = - sign a b := by
  rcases h.lt_or_gt with hl|hl <;> simp [sign,hl,hl.not_gt]

private theorem slope_swap (e : Edge) : slope e.swap = slope e := by
  simp only [slope, Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub (e.2 1), ← neg_sub (e.2 0), neg_div_neg_eq]

private theorem swap_piece (e : Edge) (he : e.1 0 ≠ e.2 0) :
    piece e.swap (Ne.symm he) = piece e he := (piece_symm he).symm

private theorem signed_good {e f : Edge} (he : e.1 0 ≠ e.2 0) (hf : f.1 0 ≠ f.2 0)
    (hs : slope e ≠ slope f) :
    signed e f = sign (e.1 0) (e.2 0) * sign (f.1 0) (f.2 0) * sign (slope e) (slope f) *
      (by classical exact if (piece e he).Over (piece f hf) then 1 else 0 : ℤ) := by
  classical
  have h : good e f := ⟨he,hf,hs⟩
  simp [signed, h, over_piece he hf hs]

private theorem signed_zero {e f : Edge} (h : ¬good e f) : signed e f = 0 := by
  simp [signed,h]

theorem signed_skew : Skew signed := by
  constructor
  · intro e f
    by_cases h : good e f
    · obtain ⟨he,hf,hs⟩ := h
      have hs' : slope e.swap ≠ slope f := by rwa [slope_swap]
      rw [signed_good (e := e.swap) he.symm hf hs', signed_good he hf hs,
        swap_piece e he, slope_swap, Prod.fst_swap, Prod.snd_swap, sign_rev he]
      ring
    · rw [signed_zero h, signed_zero, neg_zero]
      simpa only [good, slope_swap, Prod.fst_swap, Prod.snd_swap, ne_comm (a := e.2 0)] using h
  · intro e f
    by_cases h : good e f
    · obtain ⟨he,hf,hs⟩ := h
      have hs' : slope e ≠ slope f.swap := by rwa [slope_swap]
      rw [signed_good (f := f.swap) he hf.symm hs', signed_good he hf hs,
        swap_piece f hf, slope_swap, Prod.fst_swap, Prod.snd_swap, sign_rev hf]
      ring
    · rw [signed_zero h, signed_zero, neg_zero]
      simpa only [good, slope_swap, Prod.fst_swap, Prod.snd_swap, ne_comm (a := f.2 0)] using h

theorem signed_bound (e f : Point × Point) : ‖(signed e f : ℝ)‖ ≤ 1 := by
  have hu (x y : ℝ) : ‖(sign x y : ℝ)‖ = 1 := by
    unfold sign
    split <;> norm_num
  unfold signed
  split <;> simp [norm_mul,hu]

private theorem signed_mod {e f : Edge} (he : e.1 0 ≠ e.2 0) (hf : f.1 0 ≠ f.2 0)
    (hs : slope e ≠ slope f) : (signed e f : ZMod 2) = (piece e he).cross (piece f hf) := by
  classical
  have hu (x y : ℝ) : (sign x y : ZMod 2) = 1 := by
    unfold sign
    split <;> norm_num
    decide
  rw [signed_good he hf hs]
  simp [Piece.cross, hu]

theorem projected_diagram {m : ℕ} {x : Fin m → Point} (hp : Projected x)
    (hg : GeneralPosition x) : HasDiagram signed x := by
  obtain ⟨D,W,C,hD,hC⟩ := euclidean_diagram x hp.distinct hp.noncollinear hg
  refine ⟨D,W,C,hD,fun a b c d h => ?_⟩
  have hab : x a 0 ≠ x b 0 := hp.distinct.ne (by simp at h; grind)
  have hcd : x c 0 ≠ x d 0 := hp.distinct.ne (by simp at h; grind)
  exact (hC a b c d h hab hcd).trans (signed_mod hab hcd (hp.nonparallel _ _ _ _ h)).symm

private theorem slope_measurable : Measurable slope :=
  (((coord_measurable 1).comp measurable_snd).sub ((coord_measurable 1).comp measurable_fst)).div
    (((coord_measurable 0).comp measurable_snd).sub ((coord_measurable 0).comp measurable_fst))

private theorem measurable_good : MeasurableSet {p : Edge × Edge | good p.1 p.2} := by
  have hw : MeasurableSet {e : Edge | e.1 0 ≠ e.2 0} :=
    (measurableSet_eq_fun ((coord_measurable 0).comp measurable_fst)
      ((coord_measurable 0).comp measurable_snd)).compl
  have hs : MeasurableSet {p : Edge × Edge | slope p.1 ≠ slope p.2} :=
    (measurableSet_eq_fun (slope_measurable.comp measurable_fst)
      (slope_measurable.comp measurable_snd)).compl
  exact (measurable_fst hw).inter ((measurable_snd hw).inter hs)

private theorem cut_measurable : Measurable (Function.uncurry cut) := by
  have ho : Measurable offset :=
    ((coord_measurable 1).comp measurable_fst).sub
      (slope_measurable.mul ((coord_measurable 0).comp measurable_fst))
  exact ((ho.comp measurable_snd).sub (ho.comp measurable_fst)).div
    ((slope_measurable.comp measurable_fst).sub (slope_measurable.comp measurable_snd))

private theorem depth_measurable : Measurable (Function.uncurry depth) := by
  have hs : Measurable depthSlope :=
    (((coord_measurable 2).comp measurable_snd).sub ((coord_measurable 2).comp measurable_fst)).div
      (((coord_measurable 0).comp measurable_snd).sub ((coord_measurable 0).comp measurable_fst))
  have hb := ((coord_measurable 2).comp measurable_fst).sub
    (hs.mul ((coord_measurable 0).comp measurable_fst))
  exact ((hs.comp measurable_fst).mul measurable_snd).add (hb.comp measurable_fst)

private theorem over_measurable : MeasurableSet {p : Edge × Edge | over p.1 p.2} := by
  have hl : Measurable left :=
    ((coord_measurable 0).comp measurable_fst).min ((coord_measurable 0).comp measurable_snd)
  have hr : Measurable right :=
    ((coord_measurable 0).comp measurable_fst).max ((coord_measurable 0).comp measurable_snd)
  have h₁ := measurableSet_lt
    ((hl.comp measurable_fst).max (hl.comp measurable_snd)) cut_measurable
  have h₂ := measurableSet_lt cut_measurable
    ((hr.comp measurable_fst).min (hr.comp measurable_snd))
  have h₃ := measurableSet_lt (depth_measurable.comp (measurable_snd.prodMk cut_measurable))
    (depth_measurable.comp (measurable_fst.prodMk cut_measurable))
  exact h₁.inter (h₂.inter h₃)

theorem signed_measurable :
    Measurable (fun p : (Point × Point) × (Point × Point) => (signed p.1 p.2 : ℝ)) := by
  classical
  have hs : Measurable (Function.uncurry sign) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const
  have ho : Measurable (fun e : Edge => sign (e.1 0) (e.2 0)) :=
    hs.comp (((coord_measurable 0).comp measurable_fst).prodMk
      ((coord_measurable 0).comp measurable_snd))
  have h : Measurable (Function.uncurry signed) := by
    apply Measurable.ite (measurable_good.inter over_measurable) _ measurable_const
    exact ((ho.comp measurable_fst).mul (ho.comp measurable_snd)).mul
      (hs.comp ((slope_measurable.comp measurable_fst).prodMk
        (slope_measurable.comp measurable_snd)))
  exact (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp h

/-- The signed crossing sum has the finite chain properties for almost every
sample. The two auxiliary vertices use the same measure as the sample. -/
theorem PlanesNull.ae_signed {μ : Measure Point} [IsProbabilityMeasure μ] (h : PlanesNull μ)
    (m : ℕ) (hm : 0 < m) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ), KernelRank.ChainSample μ (integrand signed) x := by
  filter_upwards [h.ae_projected m, h.ae_generalPosition (Fin m)] with x hp hg
  exact (projected_diagram hp hg).chainSample hm μ signed_skew

/-- The integral operator obtained by averaging the nine signed overcrossing
contributions over an independent pair of closing vertices. -/
def signedOperator (μ : Measure Point) [IsProbabilityMeasure μ] :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  KernelRank.averageOperator (integrand signed) (measurable_integrand signed_measurable)
    (C := 9) (fun e f => ae_of_all _ (integrand_bound signed_bound e f))

/-- Infinite rank from the plane-null law alone for the crossing-sum definition. -/
theorem PlanesNull.signed_infinite_rank {μ : Measure Point} [IsProbabilityMeasure μ]
    (h : PlanesNull μ) :
    ¬FiniteDimensional ℝ (LinearMap.range (signedOperator μ).toLinearMap) :=
  KernelRank.average_infinite_rank (integrand signed) (measurable_integrand signed_measurable)
    (C := 9) (fun e f => ae_of_all _ (integrand_bound signed_bound e f)) h.ae_signed

end
end PlaneNull
