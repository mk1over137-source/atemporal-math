/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParityEuclid

/-! # Simultaneous choice of a projection for finitely many segments

Three linear shears give a coordinate system in which the vertices all
have distinct first coordinates. Every vertex whose projection lies on a
projected segment is then already on that segment in space. Collinearities
among the original spatial vertices are allowed.
-/

namespace LinkParity

open PlaneNull Filter

noncomputable section

/-- Coefficients of three coordinate shears, with the first coordinate fixed
before choosing the second one. -/
structure Frame where
  /-- First coordinate shear by the second coordinate. -/
  a : ℝ
  /-- First coordinate shear by depth. -/
  b : ℝ
  /-- Second coordinate shear by depth. -/
  c : ℝ

namespace Frame

/-- Coordinates in the new frame. -/
def apply (F : Frame) (p : Point) : Point :=
  WithLp.toLp 2 ![p 0 + F.a * p 1 + F.b * p 2, p 1 + F.c * p 2, p 2]

/-- First coordinate, used to parametrize every edge. -/
def X (F : Frame) (p : Point) : ℝ := F.apply p 0

/-- A projection which introduces no vertex on a segment and no tie in x. -/
def Good (F : Frame) (S : Set Point) : Prop :=
  S.InjOn F.X ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ S, ∀ w ∈ segment ℝ p q,
    F.X w = F.X r → F.apply w 1 = F.apply r 1 → w = r

theorem injective (F : Frame) : Function.Injective F.apply := by
  intro p q h
  have h₀ : p 0 + F.a * p 1 + F.b * p 2 = q 0 + F.a * q 1 + F.b * q 2 :=
    congrArg (fun z : Point => z 0) h
  have h₁ : p 1 + F.c * p 2 = q 1 + F.c * q 2 := congrArg (fun z : Point => z 1) h
  have h₂ : p 2 = q 2 := by exact (congrArg (fun z : Point => z 2) h : F.apply p 2 = F.apply q 2)
  simp [h₂] at h₁
  simp [h₁,h₂] at h₀
  ext i
  fin_cases i <;> simp [h₀,h₁,h₂]

theorem line (F : Frame) (p q : Point) (s : ℝ) :
    F.apply (AffineMap.lineMap p q s) = AffineMap.lineMap (F.apply p) (F.apply q) s := by
  ext i
  fin_cases i <;> simp [apply, AffineMap.lineMap_apply_module] <;> ring

theorem separate (a b c d : ℝ) :
    ∀ᶠ t : ℝ in atTop, a + t * b = c + t * d → a = c ∧ b = d := by
  filter_upwards [eventually_ne_atTop ((c-a)/(b-d))] with t ht
  intro eq
  by_cases h : b = d
  · exact ⟨by rw [h] at eq; exact add_right_cancel eq,h⟩
  exact (ht ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith))).elim

private theorem horizontal (S : Set Point) (hS : S.Finite) :
    ∃ a b : ℝ, S.InjOn (Frame.mk a b 0).X := by
  obtain ⟨a,ha⟩ := (eventually_all_finite hS |>.mpr fun p _ =>
    (eventually_all_finite hS).mpr fun q _ => separate (p 0) (p 1) (q 0) (q 1)).exists
  obtain ⟨b,hb⟩ := (eventually_all_finite hS |>.mpr fun p _ =>
    (eventually_all_finite hS).mpr fun q _ =>
      separate (p 0 + a*p 1) (p 2) (q 0 + a*q 1) (q 2)).exists
  refine ⟨a,b,?_⟩
  intro p hp q hq h
  obtain ⟨eq,h₂⟩ := hb p hp q hq h
  obtain ⟨h₀,h₁⟩ := ha p hp q hq eq
  ext i
  fin_cases i <;> simp [h₀,h₁,h₂]

theorem vertical (F : Frame) (p q r : Point) :
    ∀ᶠ c : ℝ in atTop, F.X p ≠ F.X q → ∀ w ∈ segment ℝ p q,
      F.X w = F.X r → w 1 + c * w 2 = r 1 + c * r 2 → w = r := by
  let s := (F.X r - F.X p)/(F.X q - F.X p)
  let z := AffineMap.lineMap p q s
  filter_upwards [separate (z 1) (z 2) (r 1) (r 2)] with c hc
  intro hpq w hw heq hy
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t,_,rfl⟩ := hw
  have eq : t = s := by
    apply (eq_div_iff (sub_ne_zero.mpr hpq.symm)).mpr
    unfold X at heq ⊢
    rw [F.line, AffineMap.lineMap_apply_module'] at heq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at heq
    linarith
  subst t
  obtain ⟨h₁,h₂⟩ := hc hy
  apply F.injective
  ext i
  fin_cases i
  · exact heq
  · change z 1 + F.c * z 2 = r 1 + F.c * r 2
    rw [h₁, h₂]
  · exact h₂

/-- The same projection works for all vertices and all segments between them. -/
theorem exists_good (S : Set Point) (hS : S.Finite) : ∃ F : Frame, F.Good S := by
  obtain ⟨a,b,hx⟩ := horizontal S hS
  have he := (eventually_all_finite hS).mpr fun p _ =>
    (eventually_all_finite hS).mpr fun q _ =>
      (eventually_all_finite hS).mpr fun r _ => vertical ⟨a,b,0⟩ p q r
  obtain ⟨c,hc⟩ := he.exists
  exact ⟨⟨a,b,c⟩, hx, fun p hp q hq h r hr => hc p hp q hq r hr (hx.ne hp hq h)⟩

end Frame
end
end LinkParity
