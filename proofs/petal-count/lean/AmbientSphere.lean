/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Ambient isotopies on the Euclidean unit three-sphere

A homogeneous motion of the two coordinate planes takes each positive ray to a
positive ray. Normalize to unit length after applying each level homeomorphism.
Joint continuity holds for this construction and its inverse. -/

namespace PetalAmbient

open NormedSpace

noncomputable section

/-- The unit sphere in the four Euclidean coordinates of the join. -/
abbrev Sphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private abbrev Four := EuclideanSpace ℝ (Fin 4)

/-- Split the Euclidean coordinates into the binding and page coordinates. -/
def axes : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ((x 0, x 1), x 2, x 3)
    invFun := fun z => WithLp.toLp 2 ![z.1.1, z.1.2, z.2.1, z.2.2]
    left_inv := by
      intro x
      ext i
      fin_cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Intersection of a subset in the two-plane coordinates with the Euclidean sphere. -/
def onSphere (S : Set Space) : Set Sphere := {x | axes x.val ∈ S}

/-- The reference circle in the coordinate plane spanned by axes 1 and 3. -/
def greatCircle : Set Sphere := {x | x.val 0 = 0 ∧ x.val 2 = 0}

theorem onSphere_standard : onSphere standard = greatCircle := rfl

/-- Ambient isotopy of subsets through homeomorphisms of the entire sphere.
Both maps are jointly continuous with the parameter. -/
def AmbientIsotopic (X Y : Set Sphere) : Prop :=
  ∃ h : unitInterval → Sphere ≃ₜ Sphere,
    Continuous (fun z : unitInterval × Sphere => h z.1 z.2) ∧
    Continuous (fun z : unitInterval × Sphere => (h z.1).symm z.2) ∧
    (∀ x, h 0 x = x) ∧ h 1 '' X = Y

private def homogeneous (f : Space ≃ₜ Space) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z

private theorem homogeneous.symm {f : Space ≃ₜ Space}
    (hf : homogeneous f) : homogeneous f.symm := by
  intro r hr z
  apply f.injective
  rw [f.apply_symm_apply, hf r hr, f.apply_symm_apply]

private theorem unit_norm (x : Sphere) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private def transport (f : Space ≃ₜ Space) (x : Sphere) : Four :=
  axes.symm (f (axes x.val))

private theorem transport_ne_zero {f : Space ≃ₜ Space}
    (hf : homogeneous f) (x : Sphere) : transport f x ≠ 0 := by
  have h0 : f 0 = 0 := by simpa using hf 0 le_rfl 0
  intro h
  have hx : x.val = 0 := by
    apply axes.injective
    apply f.injective
    simpa [transport, h0] using congrArg axes h
  have h1 := unit_norm x
  simp [hx] at h1

private def radial (f : Space ≃ₜ Space) (hf : homogeneous f) (x : Sphere) : Sphere :=
  ⟨normalize (transport f x), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_normalize (transport_ne_zero hf x)⟩

private theorem radial_left_inv {f : Space ≃ₜ Space} (hf : homogeneous f) (x : Sphere) :
    radial f.symm hf.symm (radial f hf x) = x := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (transport_ne_zero hf x))
  apply Subtype.ext
  change normalize (axes.symm (f.symm (axes (‖transport f x‖⁻¹ • transport f x)))) = x.val
  rw [map_smul, hf.symm _ hp.le, map_smul, normalize_smul_of_pos hp]
  simp [transport, normalize_eq_self_of_norm_eq_one (unit_norm x)]

private theorem radial_cont {A : Type*} [TopologicalSpace A]
    {f : A → Space ≃ₜ Space} (hf : ∀ t, homogeneous (f t))
    (hc : Continuous (fun z : A × Space => f z.1 z.2)) :
    Continuous (fun z : A × Sphere => radial (f z.1) (hf z.1) z.2) := by
  have ht : Continuous (fun z : A × Sphere => transport (f z.1) z.2) :=
    axes.symm.continuous.comp <| hc.comp <|
      continuous_fst.prodMk (axes.continuous.comp (continuous_subtypeVal.comp continuous_snd))
  exact ((ht.norm.inv₀ fun z => norm_ne_zero_iff.mpr
    (transport_ne_zero (hf z.1) z.2)).smul ht).subtype_mk _

private theorem radial_fixed_cont {f : Space ≃ₜ Space} (hf : homogeneous f) :
    Continuous (radial f hf) := by
  have hc := radial_cont (f := fun _ : Unit => f) (fun _ => hf)
    (f.continuous.comp continuous_snd)
  have h := hc.comp (show Continuous (fun x : Sphere => ((), x)) from
    continuous_const.prodMk continuous_id)
  exact h

private def level (H : Motion) (t : unitInterval) : Sphere ≃ₜ Sphere where
  toFun := radial (H.map t) (H.hom t)
  invFun := radial (H.map t).symm (homogeneous.symm (H.hom t))
  left_inv := radial_left_inv (H.hom t)
  right_inv := radial_left_inv (homogeneous.symm (H.hom t))
  continuous_toFun := radial_fixed_cont (H.hom t)
  continuous_invFun := radial_fixed_cont (homogeneous.symm (H.hom t))

private theorem level_start (H : Motion) (x : Sphere) : level H 0 x = x := by
  apply Subtype.ext
  change normalize (transport (H.map 0) x) = x.val
  simp [transport, H.start, normalize_eq_self_of_norm_eq_one (unit_norm x)]

private theorem radial_mem {S : Set Space}
    (hS : ∀ (r : ℝ), 0 < r → ∀ z ∈ S, r • z ∈ S)
    {f : Space ≃ₜ Space} (hf : homogeneous f) (x : Sphere) :
    radial f hf x ∈ onSphere S ↔ f (axes x.val) ∈ S := by
  have hp := norm_pos_iff.mpr (transport_ne_zero hf x)
  change axes (normalize (transport f x)) ∈ S ↔ _
  constructor
  · intro h
    have h' := hS _ hp _ h
    rw [← map_smul, norm_smul_normalize] at h'
    simpa only [transport, ContinuousLinearEquiv.apply_symm_apply] using h'
  · intro h
    rw [NormedSpace.normalize, map_smul, transport, axes.apply_symm_apply]
    exact hS _ (inv_pos.mpr hp) _ h

/-- Homogeneous ambient motion descends to an ambient isotopy on the Euclidean
three-sphere whenever the source is invariant under positive rescaling. -/
theorem Moves.onSphere {S T : Set Space} (h : Moves S T)
    (hS : ∀ (r : ℝ), 0 < r → ∀ z ∈ S, r • z ∈ S) :
    AmbientIsotopic (onSphere S) (onSphere T) := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨level H, radial_cont (f := H.map) H.hom H.cont, ?_, level_start H, ?_⟩
  · exact radial_cont (f := fun t => (H.map t).symm)
      (fun s => homogeneous.symm (H.hom s)) H.invCont
  · rw [(level H 1).image_eq_preimage_symm, (H.map 1).image_eq_preimage_symm]
    ext x
    exact radial_mem hS (homogeneous.symm (H.hom 1)) x

/-- A homogeneous reduction of a join polygon to the coordinate plane
gives an ambient isotopy of its spherical realization to the great circle. -/
theorem Moves.toGreatCircle {E : Set (ℕ × ℕ)} (h : Moves (carrier E) standard) :
    AmbientIsotopic (PetalAmbient.onSphere (carrier E)) greatCircle := by
  rw [← onSphere_standard]
  apply h.onSphere
  rintro r hr _ ⟨a, p, he, t, u, ht, hu, rfl⟩
  refine ⟨a, p, he, r*t, r*u, mul_nonneg hr.le ht, mul_nonneg hr.le hu, ?_⟩
  rw [Prod.smul_mk, smul_smul, smul_smul]

end
end PetalAmbient
