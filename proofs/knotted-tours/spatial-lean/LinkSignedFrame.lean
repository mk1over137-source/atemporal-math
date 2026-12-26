/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedShift
import EightTrialsSpatial

/-! # Projection independence of signed linking for disjoint closed chains

A spatial chain evaluates additive weights on oriented spatial segments.
The closedness condition says that every endpoint difference sums to zero.
It works for paths with multiplicities and for formal differences of paths.
-/

open LinkParity PlaneNull EightTrials

namespace LinkOriented

noncomputable section

/-- Integer-valued evaluation on side weights. -/
abbrev Chain := (Side → ℤ) →+ ℤ

/-- Only values on the indicated support affect the evaluation. -/
def Supported (T : Chain) (A : Set Side) : Prop :=
  ∀ u v : Side → ℤ, (∀ e ∈ A, u e = v e) → T u = T v

/-- The integer boundary vanishes. -/
def Cycle (T : Chain) : Prop := ∀ P : Point → ℤ, T (fun e => P e.p - P e.q) = 0

/-- Evaluate the signed crossing table against two directed chains. -/
def pairing (F : Frame) (T U : Chain) : ℤ := T (fun e => U (weight F e))

variable {F G : Frame} {S : Set Point} {T U : Chain} {A B : Set Side}

private theorem compare_values {X : Type*} (L : Frame → X)
    (vert : ∀ (H : Frame) r, H.Good S → (H.raise r).Good S → L H = L (H.raise r))
    (horiz : ∀ (H : Frame) r, H.Good S → (H.shift r).Good S → L H = L (H.shift r))
    (hs : S.Finite) (hF : F.Good S) (hG : G.Good S) : L F = L G := by
  classical
  let bit (H : Frame) : ZMod 2 := if L F = L H then 1 else 0
  have h := Frame.compare bit
    (fun H r h h' => by unfold bit; rw [vert H r h h'])
    (fun H r h h' => by unfold bit; rw [horiz H r h h']) hs hF hG
  by_contra hn
  simp [bit,hn] at h

private theorem raise_inner (hU : Supported U B) (hu : Cycle U)
    (r : ℝ) (h : F.Good S) (h' : (F.raise r).Good S)
    {e : Side} (he : e.On S) (hf : ∀ f ∈ B, f.On S)
    (hd : ∀ f ∈ B, Disjoint e.image f.image) :
    U (weight F e) - U (weight (F.raise r) e) =
      U (fun f => contribution F (upper r) f e.p) -
      U (fun f => contribution F (upper r) f e.q) := by
  rw [← map_sub,← map_sub]
  let P := contribution F (lower r) e
  trans U ((fun f => contribution F (upper r) f e.p - contribution F (upper r) f e.q) +
    fun f => P f.p - P f.q)
  · exact hU _ _ fun f h₁ => weight_raise r h h' he (hf _ h₁) (hd _ h₁)
  rw [map_add,hu P,add_zero]
  rfl

/-- The same integer is obtained in any two good frames for the support
corners. The required intermediate frames are constructed in the proof. -/
theorem independent (hs : S.Finite) (hF : F.Good S) (hG : G.Good S)
    (hT : Supported T A) (hU : Supported U B) (ht : Cycle T) (hu : Cycle U)
    (he : ∀ e ∈ A, e.On S) (hf : ∀ f ∈ B, f.On S)
    (hd : ∀ e ∈ A, ∀ f ∈ B, Disjoint e.image f.image) :
    pairing F T U = pairing G T U := by
  refine compare_values (fun H => pairing H T U) ?_ ?_ hs hF hG
  · intro H r h h'
    unfold pairing
    rw [← sub_eq_zero,← map_sub,← ht (fun p => U (fun f => contribution H (upper r) f p))]
    exact hT _ _ fun e ha => raise_inner hU hu r h h' (he _ ha) hf (hd _ ha)
  intro H r h h'
  exact hT _ _ fun e ha => hU _ _ fun f hb => weight_shift r h h' (he _ ha) (hf _ hb)
    (hd _ ha _ hb)

/-- Evaluate projected weights with traversal signs inherited from the spatial chain. -/
def project (F : Frame) (T : Chain) : Eval :=
  T.comp {
    toFun := fun g e => direction F e * g (F.render e)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [mul_add] }

theorem project_apply (F : Frame) (T : Chain) (g : Piece → ℤ) :
    project F T g = T (fun e => direction F e * g (F.render e)) := rfl

theorem pairing_project (F : Frame) (T U : Chain) :
    pairing F T U = project F T (fun e => project F U (signedOver e)) := by
  rw [pairing,project_apply]
  apply congrArg T
  funext e
  have eq : weight F e = direction F e •
      (fun f => direction F f * signedOver (F.render e) (F.render f)) := by
    funext f
    simp [weight,mul_assoc]
  rw [eq,map_zsmul,project_apply,zsmul_eq_mul,Int.cast_id]

end
end LinkOriented
