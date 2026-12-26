/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCore
import PetalCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinates for one marked ray or a vacant sector

A shear makes the marked slopes symmetric about zero. A second shear, broken
along the horizontal axis, can stretch either of the two complementary arcs
into the negative quadrant. Taking a negative scale handles an arc through
the cut in the cyclic order.
-/

namespace PetalAmbient

open PetalCyclic

private noncomputable def bend (c d k : ℝ) (hd : d ≠ 0) : Plane ≃ₜ Plane where
  toFun z := (d * z.1 + k * |z.2 - c * z.1|, z.2 - c * z.1)
  invFun z := ((z.1 - k * |z.2|) / d, z.2 + c * ((z.1 - k * |z.2|) / d))
  left_inv z := by
    simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ hd, sub_add_cancel]
  right_inv z := by
    simp only [add_sub_cancel_right, mul_div_cancel₀ _ hd, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem bend_hom (c d k : ℝ) (hd : d ≠ 0) (r : ℝ) (hr : 0 ≤ r) (z : Plane) :
    bend c d k hd (r • z) = r • bend c d k hd z := by
  change (d * (r * z.1) + k * |r * z.2 - c * (r * z.1)|, r * z.2 - c * (r * z.1)) =
    (r * (d * z.1 + k * |z.2 - c * z.1|), r * (z.2 - c * z.1))
  rw [show r * z.2 - c * (r * z.1) = r * (z.2 - c * z.1) by ring, abs_mul,
    abs_of_nonneg hr]
  exact Prod.ext (by dsimp; ring) rfl

private noncomputable def fan : Plane ≃ₜ Plane where
  toFun z := (z.1 - z.2, z.1 + z.2)
  invFun z := ((z.1 + z.2) / 2, (z.2 - z.1) / 2)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem offset {i a : ℕ} (h : i < a) : (i : ℝ) + 1 ≤ (a : ℝ) := by
  exact_mod_cast h

/-- Isolate one ray from every other marked ray. -/
theorem single_chart (a : ℕ) :
    ∃ f : Plane ≃ₜ Plane, (∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z) ∧
      f (dir a) = (1,0) ∧ ∀ i : ℕ, i ≠ a → (f (dir i)).1 ≤ 0 := by
  refine ⟨bend a 1 (-1) one_ne_zero, bend_hom _ _ _ _, ?_, ?_⟩
  · change (1 * 1 + -1 * |(a : ℝ) - a * 1|, (a : ℝ) - a * 1) = (1,0)
    simp
  intro i hi
  change 1 * 1 + -1 * |(i : ℝ) - a * 1| ≤ 0
  rcases hi.lt_or_gt with h|h
  · linarith [offset h, neg_le_abs ((i : ℝ) - a * 1)]
  · linarith [offset h, le_abs_self ((i : ℝ) - a * 1)]

private def scale (rev : Bool) (d : ℝ) : ℝ :=
  if rev then -2 * d else 2 * (d + 1)

private theorem scale_ne (rev : Bool) {d : ℝ} (hd : 0 < d) : scale rev d * d ≠ 0 := by
  apply mul_ne_zero _ hd.ne'
  unfold scale
  split <;> linarith

private theorem outside {a b i : ℕ} (ha : i ≠ a) (hb : i ≠ b) (rev : Bool)
    (h : ¬ (if rev then turn b i a else turn a i b))
    (d c : ℝ) (hd : d = ((b : ℝ) - a) / 2) (hc : c = ((a : ℝ) + b) / 2)
    (hp : 0 < d) :
    scale rev d * d + (1 - scale rev d) * |(i : ℝ) - c| + |(i : ℝ) - c| ≤ 0 := by
  unfold turn at h
  unfold scale
  by_cases hrev : rev = true <;> simp [hrev] at h ⊢
  · have hab : a < b := by exact_mod_cast (show (a : ℝ) < b by linarith)
    have hl := offset (show a < i by omega)
    have hu := offset (show i < b by omega)
    have hs : |(i : ℝ) - c| ≤ d - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  · have hs : d + 1 ≤ |(i : ℝ) - c| := by
      rcases show i < a ∨ b < i by omega with h'|h'
      · linarith [offset h', neg_le_abs ((i : ℝ) - c)]
      · linarith [offset h', le_abs_self ((i : ℝ) - c)]
    nlinarith

private theorem ordered_chart (a b : ℕ) (hab : a < b) (rev : Bool) :
    ∃ f : Plane ≃ₜ Plane, (∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z) ∧
      (∃ r : ℝ, 0 < r ∧ f (dir a) = (r,0)) ∧ (∃ r : ℝ, 0 < r ∧ f (dir b) = (0,r)) ∧
      ∀ i : ℕ, i ≠ a → i ≠ b → ¬ (if rev then turn b i a else turn a i b) →
        (f (dir i)).1 ≤ 0 ∧ (f (dir i)).2 ≤ 0 := by
  let c := ((a : ℝ) + b) / 2
  let d := ((b : ℝ) - a) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (by exact_mod_cast hab))
  let k := scale rev d
  let f := (bend c (k * d) (1-k) (scale_ne rev hd)).trans fan
  have form (i : ℕ) : f (dir i) =
      (k * d + (1-k) * |(i : ℝ) - c| - (i - c), k * d + (1-k) * |(i : ℝ) - c| + (i - c)) := by
    simp [f, bend, fan, dir]
  refine ⟨f, ?_, ⟨2*d, by linarith, ?_⟩, ⟨2*d, by linarith, ?_⟩, ?_⟩
  · intro r hr z
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, bend_hom _ _ _ _ r hr]
    generalize bend _ _ _ _ z = u
    change (r * u.1 - r * u.2, r * u.1 + r * u.2) = (r * (u.1 - u.2), r * (u.1 + u.2))
    rw [mul_sub, mul_add]
  · rw [form, show (a : ℝ) - c = -d by unfold c d; ring, abs_neg, abs_of_pos hd]
    ext <;> dsimp <;> ring
  · rw [form, show (b : ℝ) - c = d by unfold c d; ring, abs_of_pos hd]
    ext <;> dsimp <;> ring
  intro i ha hb h
  have hle := outside ha hb rev h d c rfl rfl hd
  rw [form]
  dsimp only [k]
  constructor
  · linarith [neg_le_abs ((i : ℝ) - c)]
  · linarith [le_abs_self ((i : ℝ) - c)]

/-- Isolate both ends of a designated arc. The other marked rays outside
that arc lie in the opposite closed quadrant, even if the arc wraps. -/
theorem pair_chart (a b : ℕ) (hab : a ≠ b) (rev : Bool) :
    ∃ f : Plane ≃ₜ Plane, (∀ (r : ℝ), 0 ≤ r → ∀ z, f (r • z) = r • f z) ∧
      (∃ r : ℝ, 0 < r ∧ f (dir a) = (r,0)) ∧ (∃ r : ℝ, 0 < r ∧ f (dir b) = (0,r)) ∧
      ∀ i : ℕ, i ≠ a → i ≠ b → ¬ (if rev then turn b i a else turn a i b) →
        (f (dir i)).1 ≤ 0 ∧ (f (dir i)).2 ≤ 0 := by
  rcases hab.lt_or_gt with h|h
  · exact ordered_chart a b h rev
  obtain ⟨g, hg, ⟨s,hs,hb⟩, ⟨r,hr,ha⟩, ho⟩ := ordered_chart b a h (!rev)
  refine ⟨g.trans (Homeomorph.prodComm ℝ ℝ), ?_, ⟨r,hr,?_⟩, ⟨s,hs,?_⟩, ?_⟩
  · intro t ht z
    rw [Homeomorph.trans_apply, hg t ht]
    rfl
  · rw [Homeomorph.trans_apply, ha]
    rfl
  · rw [Homeomorph.trans_apply, hb]
    rfl
  intro i ia ib hi
  exact (ho i ib ia (by cases rev <;> simpa using hi)).symm

end PetalAmbient
