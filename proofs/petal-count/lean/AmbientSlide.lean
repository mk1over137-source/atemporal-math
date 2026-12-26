/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientMotion
import Mathlib.Tactic.Linarith

/-! # Invertible slides with a finite family of barriers

Transporting a threshold through a slide gives the continuous inverse.
Minimum and maximum preserve both threshold comparisons.
-/
namespace PetalAmbient
noncomputable section

/-- Transport of open and closed sublevels along v. -/
structure Slide (v : Space) (f : Space → ℝ) : Prop where
  /-- Continuous displacement. -/
  cont : Continuous f
  /-- Respect positive scaling. -/
  hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r * f x
  /-- A continuous threshold in the new coordinates. -/
  test : ∃ g : unitInterval × Space → ℝ, Continuous g ∧ ∀ (t : unitInterval) x (a : ℝ),
    (a ≤ f x ↔ a ≤ g (t,x + (t.val*a) • v)) ∧
    (a < f x ↔ a < g (t,x + (t.val*a) • v))

variable {v : Space} {f h : Space → ℝ}

theorem Slide.of_slope (hc : Continuous f)
    (hh : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r * f x)
    {k : ℝ} (hk : k < 1) (hf : ∀ x (u : ℝ), f (x + u • v) = f x - u*k) :
    Slide v f := by
  have hp (t : unitInterval) : 0 < 1 - t.val * k := by
    rcases le_or_gt k 0 with h|h
    · linarith [mul_nonpos_of_nonneg_of_nonpos t.property.1 h]
    · linarith [mul_le_mul_of_nonneg_right t.property.2 h.le]
  refine ⟨hc,hh,fun z => f z.2 / (1 - z.1.val*k), ?_, ?_⟩
  · exact (hc.comp continuous_snd).div (by fun_prop) (fun z => (hp z.1).ne')
  intro t x a
  dsimp only
  rw [hf,le_div_iff₀ (hp t),lt_div_iff₀ (hp t)]
  constructor <;> constructor <;> intro <;> linarith

theorem Slide.zero (v : Space) : Slide v (fun _ => 0) :=
  of_slope continuous_const (by simp) zero_lt_one (by simp)

theorem Slide.minimum (hf : Slide v f) (hh : Slide v h) :
    Slide v (fun x => min (f x) (h x)) := by
  obtain ⟨g,hg,u⟩ := hf.test
  obtain ⟨j,hj,w⟩ := hh.test
  refine ⟨hf.cont.min hh.cont, ?_, fun z => min (g z) (j z), hg.min hj, ?_⟩
  · intro r hr x
    rw [hf.hom r hr,hh.hom r hr,mul_min_of_nonneg _ _ hr]
  intro t x a
  simp only [le_min_iff,lt_min_iff,(u t x a).1,(u t x a).2,(w t x a).1,(w t x a).2, and_true]

theorem Slide.maximum (hf : Slide v f) (hh : Slide v h) :
    Slide v (fun x => max (f x) (h x)) := by
  obtain ⟨g,hg,u⟩ := hf.test
  obtain ⟨j,hj,w⟩ := hh.test
  refine ⟨hf.cont.max hh.cont, ?_, fun z => max (g z) (j z), hg.max hj, ?_⟩
  · intro r hr x
    rw [hf.hom r hr,hh.hom r hr,mul_max_of_nonneg _ _ hr]
  intro t x a
  simp only [le_max_iff,lt_max_iff,(u t x a).1,(u t x a).2,(w t x a).1,(w t x a).2, and_true]

/-- The terminal map has exactly the prescribed displacement. -/
theorem Slide.motion (hf : Slide v f) :
    ∃ H : Motion, ∀ x, H.map 1 x = x + f x • v := by
  obtain ⟨g,hg,u⟩ := hf.test
  have eq (t : unitInterval) (x : Space) (a : ℝ) :
      a = f x ↔ a = g (t,x + (t.val*a) • v) := by
    rw [le_antisymm_iff, le_antisymm_iff]
    exact and_congr (u t x a).1 (by rw [← not_lt, ← not_lt, (u t x a).2])
  let F (t : unitInterval) (x : Space) := x + (t.val * f x) • v
  let G (t : unitInterval) (x : Space) := x - (t.val * g (t,x)) • v
  have hc := hf.cont
  have left (t : unitInterval) : Function.LeftInverse (G t) (F t) := by
    intro x
    unfold G F
    rw [← (eq t x _).mp rfl,add_sub_cancel_right]
  have right (t : unitInterval) : Function.RightInverse (G t) (F t) := by
    intro x
    have e : g (t,x) = f (G t x) := (eq t _ _).mpr (by simp [G])
    unfold F
    rw [← e]
    simp [G]
  refine ⟨⟨fun t => ⟨⟨F t,G t,left t,right t⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold F
    fun_prop
  · unfold G
    fun_prop
  · change Continuous (fun z : unitInterval × Space => F z.1 z.2)
    unfold F
    fun_prop
  · change Continuous (fun z : unitInterval × Space => G z.1 z.2)
    unfold G
    fun_prop
  · intro z
    change F 0 z = z
    simp [F]
  · intro t r hr z
    change F t (r • z) = r • F t z
    simp only [F, hf.hom r hr, smul_add, smul_smul, mul_left_comm t.val r]
  · intro z
    change F 1 z = _
    simp [F]

end
end PetalAmbient
