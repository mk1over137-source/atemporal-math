/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import KernelRank
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite general position under a plane-null vertex law

In three dimensions an affine plane is a level set of a nonzero linear form.
Every subfamily on at most four distinct labels is affinely independent almost
surely, including subfamilies involving either of the two auxiliary vertices. -/

namespace PlaneNull

open MeasureTheory Module

noncomputable section

/-- The ambient space for straight polygons. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Every affine plane has mass zero. -/
def PlanesNull (μ : Measure Point) : Prop :=
  ∀ f : Point →ₗ[ℝ] ℝ, f ≠ 0 → ∀ b : ℝ, μ {x | f x = b} = 0

/-- General position includes distinctness and the lower-cardinality cases. -/
def GeneralPosition {ι : Type*} (x : ι → Point) : Prop :=
  ∀ k : ℕ, k ≤ 4 → ∀ e : Fin k → ι, Function.Injective e → AffineIndependent ℝ (x ∘ e)

variable {μ : Measure Point}

/-- Every proper affine subspace is contained in a level plane. -/
theorem PlanesNull.null_subspace (h : PlanesNull μ) (S : AffineSubspace ℝ Point)
    (hs : S.direction < ⊤) : μ S = 0 := by
  rcases Set.eq_empty_or_nonempty (S : Set Point) with hE | ⟨p, hp⟩
  · simp [hE]
  obtain ⟨f, hf, hn⟩ := S.direction.exists_le_ker_of_lt_top hs
  apply measure_mono_null _ (h f hf (f p))
  intro x hx
  have hz := hn (AffineSubspace.vsub_mem_direction hx hp)
  change f (x - p) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- One more vertex avoids the affine span of up to three fixed vertices. -/
theorem PlanesNull.ae_avoids (h : PlanesNull μ) {n : ℕ} (hn : n ≤ 3) (x : Fin n → Point) :
    ∀ᵐ p ∂μ, p ∉ affineSpan ℝ (Set.range x) := by
  rw [ae_iff]
  simp only [not_not]
  apply h.null_subspace
  apply Submodule.lt_top_of_finrank_lt_finrank
  rw [direction_affineSpan]
  cases n with
  | zero =>
    rw [Set.range_eq_empty, vectorSpan_empty]
    simp [Point]
  | succ n =>
    have hd := finrank_vectorSpan_range_le ℝ x (Fintype.card_fin (n+1))
    rw [show finrank ℝ Point = 3 by simp [Point]]
    omega

private theorem insert_fresh {n : ℕ} (p : Fin (n+1) → Point) (i : Fin (n+1))
    (h : AffineIndependent ℝ (p ∘ i.succAbove))
    (hi : p i ∉ affineSpan ℝ (Set.range (p ∘ i.succAbove))) :
    AffineIndependent ℝ p := by
  have hs : AffineIndepOn ℝ p (Set.range i.succAbove) :=
    (affineIndependent_equiv (Equiv.ofInjective i.succAbove Fin.succAbove_right_injective)).mp h
  rw [Set.range_comp] at hi
  have hu := hs.insert hi
  have hiu : insert i ({i}ᶜ : Set _) = Set.univ := by ext; simp; tauto
  rw [Fin.range_succAbove, hiu, affineIndepOn_univ_iff] at hu
  exact hu

/-- Up to four independent draws are affinely independent with probability one. -/
theorem PlanesNull.ae_independent [SigmaFinite μ] (h : PlanesNull μ) {n : ℕ} (hn : n ≤ 4) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin n => μ), AffineIndependent ℝ p := by
  induction n with
  | zero => exact ae_of_all _ (affineIndependent_of_subsingleton ℝ)
  | succ n ih =>
    let i : Fin (n+1) := 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point) i
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
    have hm : MeasurableSet {z | AffineIndependent ℝ (e.symm z)} :=
      e.symm.measurable isOpen_setOfPred_affineIndependent.measurableSet
    have hu : ∀ᵐ z ∂μ.prod (Measure.pi (fun _ : Fin n => μ)),
        AffineIndependent ℝ (e.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply (Measure.ae_ae_comm (p := fun q x => AffineIndependent ℝ (e.symm (q,x))) hm).mpr
      filter_upwards [ih (by omega)] with x hx
      filter_upwards [h.ae_avoids (by omega) x] with q hq
      have he : e.symm (q,x) ∘ i.succAbove = x :=
        funext (Fin.insertNth_apply_succAbove (α := fun _ => Point) i q x)
      apply insert_fresh _ i
      · rwa [he]
      · rw [he, show e.symm (q,x) i = q from
        Fin.insertNth_apply_same (α := fun _ => Point) i q x]
        exact hq
    filter_upwards [hp.quasiMeasurePreserving.ae hu] with p hp'
    change AffineIndependent ℝ (e.symm (e p)) at hp'
    rwa [e.symm_apply_apply] at hp'

/-- Simultaneous general position of arbitrarily many independent labelled draws. -/
theorem PlanesNull.ae_generalPosition [IsProbabilityMeasure μ] (h : PlanesNull μ)
    (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), GeneralPosition x := by
  unfold GeneralPosition
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ae_all_iff.mpr fun e => ?_
  refine ae_all_iff.mpr fun he => ?_
  exact (InfiniteRank.select μ e he).quasiMeasurePreserving.ae (h.ae_independent hn)

theorem GeneralPosition.injective {ι : Type*} {x : ι → Point} (h : GeneralPosition x) :
    Function.Injective x := by
  intro i j he
  by_contra hij
  have hi : Function.Injective ![i,j] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij] at e ⊢
  exact zero_ne_one ((h 2 (by decide) _ hi).injective (show
    (x ∘ ![i,j]) 0 = (x ∘ ![i,j]) 1 from he))

/-- Adjoin the two vertices used in the linking-kernel average. -/
def augment {m : ℕ} (x : Fin m → Point) (z : Point × Point) : Fin m ⊕ Fin 2 → Point :=
  Sum.elim x ![z.1, z.2]

/-- The two auxiliary vertices can be sampled together, with one common
exceptional set for all the triangles and edges of the finite sample. -/
theorem PlanesNull.ae_augmented [IsProbabilityMeasure μ] (h : PlanesNull μ) (m : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ), ∀ᵐ z ∂μ.prod μ,
      GeneralPosition (augment x z) := by
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin 2 => μ)
  have h₂ := (MeasurePreserving.id (Measure.pi (fun _ : Fin m => μ))).prod
    (measurePreserving_finTwoArrow μ).symm
  have h₃ := (h₁.symm.comp h₂).quasiMeasurePreserving.ae (h.ae_generalPosition (Fin m ⊕ Fin 2))
  exact Measure.ae_ae_of_ae_prod (p := fun xz => GeneralPosition (augment xz.1 xz.2)) h₃

open InfiniteRank TriangleRank

/-- Purely geometric input at fixed vertices in general position.
The integer links are chosen before the two auxiliary vertices. -/
def GeometricChains (J : Point × Point → Point × Point → Point × Point → ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x : Fin m → Point, GeneralPosition x →
    ∃ (L : Finset (Fin m) → Finset (Fin m) → ℤ)
      (edge : Finset (Fin m) → Fin 3 → Fin m × Fin m),
      Tetra (reduced L) ∧ Tetra (flip (reduced L)) ∧ Parity (reduced L) ∧ Endpoints edge ∧
      ∀ T U, T.card = 3 → U.card = 3 → Disjoint T U → ∀ z, GeneralPosition (augment x z) →
        (∑ j, ∑ k, J (x (edge T j).1, x (edge T j).2)
          (x (edge U k).1, x (edge U k).2) z) = (L T U : ℝ)

/-- A deterministic link identity on general-position configurations transfers to
the almost-sure sample condition for the averaged kernel. -/
theorem PlanesNull.ae_chains [IsProbabilityMeasure μ] (h : PlanesNull μ)
    {J : Point × Point → Point × Point → Point × Point → ℝ}
    (hj : GeometricChains J) (m : ℕ) (hm : 0 < m) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ), KernelRank.ChainSample μ J x := by
  filter_upwards [h.ae_generalPosition (Fin m), h.ae_augmented m] with x hx hz
  obtain ⟨L, e, hl, hr, hp, he, hc⟩ := hj m hm x hx
  exact ⟨L, e, hl, hr, hp, he, fun T U ht hu hd => hz.mono (hc T U ht hu hd)⟩

/-- General-position geometry suffices for infinite rank for every plane-null law. -/
theorem PlanesNull.average_infinite_rank [IsProbabilityMeasure μ] (h : PlanesNull μ)
    (J : Point × Point → Point × Point → Point × Point → ℝ)
    (hm : Measurable (fun p : ((Point × Point) × (Point × Point)) × (Point × Point) =>
      J p.1.1 p.1.2 p.2))
    {C : ℝ} (hc : ∀ e f, ∀ᵐ z ∂μ.prod μ, ‖J e f z‖ ≤ C) (hj : GeometricChains J) :
    ¬FiniteDimensional ℝ (LinearMap.range (KernelRank.averageOperator J hm hc).toLinearMap) :=
  KernelRank.average_infinite_rank J hm hc (h.ae_chains hj)

end
end PlaneNull
