/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import CameraClear

/-! # Ambient transport to a regular projection

Interpolate both shears from the identity. In the inverse direction undo
the viewing shear first, then the depth shear. At every time the map
preserves line parameters, simultaneously on every edge of every tour.
-/

open PlaneNull LinkParity

namespace TourObservable

noncomputable section

/-- The inverse frame has a correction in the first coordinate because
the second coordinate was itself sheared by depth. -/
private def undo (t : Parameters) : Parameters :=
  ![-t 0,t 0*t 2 - t 1,-t 2]

private theorem undo_left (t : Parameters) (p : Point) :
    onPoint (undo t) (onPoint t p) = p := by
  ext i
  fin_cases i <;> simp [onPoint,Frame.apply,undo]
  ring

private theorem undo_right (t : Parameters) (p : Point) :
    onPoint t (onPoint (undo t) p) = p := by
  ext i
  fin_cases i <;> simp [onPoint,Frame.apply,undo]
  ring

private theorem undo_cont : Continuous undo := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [undo] <;> fun_prop

private theorem onPoint_cont : Continuous (fun z : Parameters × Point => onPoint z.1 z.2) := by
  let f : Parameters × Point → Parameters × (Fin 1 → Point) := fun z => (z.1,fun _ => z.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)
  exact (continuous_apply (0 : Fin 1)).comp (view_continuous.comp hf)

private theorem depth_cont :
    Continuous (fun z : (ℝ × ℝ) × Point => depth z.1.1 z.1.2 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private def forward (a b : ℝ) (t : Parameters) (s : unitInterval) (p : Point) : Point :=
  onPoint (s.val • t) (depth (s.val * a) (s.val * b) p)

private def backward (a b : ℝ) (t : Parameters) (s : unitInterval) (p : Point) : Point :=
  depth (-(s.val * a)) (-(s.val * b)) (onPoint (undo (s.val • t)) p)

private theorem forward_cont (a b : ℝ) (t : Parameters) :
    Continuous (fun z : unitInterval × Point => forward a b t z.1 z.2) := by
  have h₁ : Continuous (fun z : unitInterval × Point => z.1.val • t) := by fun_prop
  have h₂ : Continuous (fun z : unitInterval × Point => ((z.1.val*a,z.1.val*b),z.2)) := by
    fun_prop
  exact onPoint_cont.comp (h₁.prodMk (depth_cont.comp h₂))

private theorem backward_cont (a b : ℝ) (t : Parameters) :
    Continuous (fun z : unitInterval × Point => backward a b t z.1 z.2) := by
  have h₁ : Continuous (fun z : unitInterval × Point => z.1.val • t) := by fun_prop
  have h₂ : Continuous (fun z : unitInterval × Point => (-(z.1.val*a),-(z.1.val*b))) := by
    fun_prop
  have h₃ := onPoint_cont.comp ((undo_cont.comp h₁).prodMk continuous_snd)
  have h := depth_cont.comp (h₂.prodMk h₃)
  exact h.congr (fun _ => rfl)

/-- Ambient homeomorphism at time s for a depth shear followed by a view shear. -/
def cameraMotion (a b : ℝ) (t : Parameters) (s : unitInterval) : Point ≃ₜ Point where
  toFun := forward a b t s
  invFun := backward a b t s
  left_inv := by
    intro p
    rw [forward,backward,undo_left]
    exact depth_inverse _ _ p
  right_inv := by
    intro p
    have hi := depth_inverse (-(s.val * a)) (-(s.val * b)) (onPoint (undo (s.val • t)) p)
    rw [neg_neg,neg_neg] at hi
    rw [forward,backward,hi,undo_right]
  continuous_toFun := by
    have h : Continuous (fun p : Point => (s,p)) := by fun_prop
    exact ((forward_cont a b t).comp h).congr (fun _ => rfl)
  continuous_invFun := by
    have h : Continuous (fun p : Point => (s,p)) := by fun_prop
    exact ((backward_cont a b t).comp h).congr (fun _ => rfl)

/-- Every level preserves the parameter on each oriented line. -/
theorem cameraMotion_line (a b : ℝ) (t : Parameters) (s : unitInterval)
    (p q : Point) (r : ℝ) :
    cameraMotion a b t s (AffineMap.lineMap p q r) =
      AffineMap.lineMap (cameraMotion a b t s p) (cameraMotion a b t s q) r := by
  let L := depth (s.val*a) (s.val*b)
  let u := s.val • t
  let F := Frame.mk (u 0) (u 1) (u 2)
  change F.apply (L (AffineMap.lineMap p q r)) =
    AffineMap.lineMap (F.apply (L p)) (F.apply (L q)) r
  have he : L (AffineMap.lineMap p q r) = AffineMap.lineMap (L p) (L q) r :=
    DFunLike.congr_fun (L.toAffineMap.comp_lineMap p q) r
  rw [he,F.line]

theorem cameraMotion_segment (a b : ℝ) (t : Parameters) (s : unitInterval) (p q : Point) :
    cameraMotion a b t s '' segment ℝ p q =
      segment ℝ (cameraMotion a b t s p) (cameraMotion a b t s q) := by
  rw [segment_eq_image_lineMap,segment_eq_image_lineMap,Set.image_image]
  simp only [cameraMotion_line]

theorem cameraMotion_zero (a b : ℝ) (t : Parameters) (p : Point) :
    cameraMotion a b t 0 p = p := by
  change forward a b t 0 p = p
  ext i
  fin_cases i <;> simp [forward,onPoint,Frame.apply,depth]

theorem cameraMotion_one (a b : ℝ) (t : Parameters) (p : Point) :
    cameraMotion a b t 1 p = onPoint t (depth a b p) := by
  change forward a b t 1 p = _
  simp [forward]

/-- Isotopy through ambient homeomorphisms to the composite shear. -/
theorem camera_isotopy (a b : ℝ) (t : Parameters) :
    ∃ M : unitInterval → Point ≃ₜ Point,
      Continuous (fun z : unitInterval × Point => M z.1 z.2) ∧
      Continuous (fun z : unitInterval × Point => (M z.1).symm z.2) ∧
      (∀ p, M 0 p = p) ∧
      (∀ p, M 1 p = onPoint t (depth a b p)) ∧
      ∀ s p q, M s '' segment ℝ p q = segment ℝ (M s p) (M s q) :=
  ⟨cameraMotion a b t,forward_cont a b t,backward_cont a b t,
    cameraMotion_zero a b t,cameraMotion_one a b t,cameraMotion_segment a b t⟩

/-- Every general-position configuration can be taken to a regular view
by one ambient isotopy transporting all its straight edges. -/
theorem regular_isotopy {n : ℕ} {x : Fin n → Point} (hg : GeneralPosition x) :
    ∃ M : unitInterval → Point ≃ₜ Point,
      Continuous (fun z : unitInterval × Point => M z.1 z.2) ∧
      Continuous (fun z : unitInterval × Point => (M z.1).symm z.2) ∧
      (∀ p, M 0 p = p) ∧ Regular (M 1 ∘ x) ∧
      ∀ s p q, M s '' segment ℝ p q = segment ℝ (M s p) (M s q) := by
  obtain ⟨a,b,t,hr⟩ := clear_exists hg
  obtain ⟨M,hf,hb,h₀,h₁,hs⟩ := camera_isotopy a b t
  refine ⟨M,hf,hb,h₀,?_,hs⟩
  have he : M 1 ∘ x = view t (depth a b ∘ x) := funext fun i => h₁ (x i)
  rw [he]
  exact hr

end
end TourObservable
