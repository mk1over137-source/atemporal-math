module

public import FccRingAxes
public import FccRingChoice
public import FccFourGaps

/-!
# From two gap lengths to a great hexagon

An edge is paired if each common neighbour has a distinct companion.
Use paired edges whenever any exist, and otherwise use all edges.
The opposite edge in the projected link preserves this selection rule.
-/

@[expose] public section

noncomputable section

open Real
namespace Fcc.Goel.Ring

variable {S : Set E3} {v u n p q r : E3} {a b c d : ℝ}

/-- The two possible lengths after applying the supplied gap law. -/
private def GapValue (x : ℝ) : Prop := x = alpha ∨ x = ordinary

/-- Distinct gap lengths are supplementary. -/
private theorem mixedSum (ha : GapValue a) (hb : GapValue b) (hne : a ≠ b) : a + b = π := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · unfold ordinary
    ring
  · unfold ordinary
    ring
  · exact (hne rfl).elim

/-- Three copies of one length and a fourth admissible length cannot fill the circle. -/
private theorem noTriple (ha : GapValue a) (hc : GapValue c) : 3 * a + c ≠ 2 * π := by
  have ho : ordinary = π - alpha := rfl
  intro eq
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    linarith only [ho, eq, alpha_lt_pi_div_two]

/-- Consecutive neighbours touch exactly across a gap of length alpha. -/
private theorem adjacent (f : Axes v u n) (ha : GapValue a) (x y : ℝ) (diff : x - y = a) :
    inner ℝ (turn v u n x) (turn v u n y) = 1/2 ↔ a = alpha := by
  rw [turnDot f, diff]
  rcases ha with rfl | rfl
  · rw [cos_alpha]
    norm_num
  · have h : ordinary ≠ alpha := by unfold ordinary; linarith [alpha_lt_pi_div_two]
    rw [cos_ordinary]
    norm_num [h]

/-- A two-gap separation makes the endpoints distinct and rules out contact. -/
private theorem diagonal (f : Axes v u n) (ha : GapValue a) (hb : GapValue b)
    (x y : ℝ) (diff : x - y = a + b) :
    inner ℝ (turn v u n x) (turn v u n y) < 0 := by
  rw [turnDot f, diff]
  by_cases eq : a = b
  · rw [eq, ← two_mul, cos_two_mul]
    rcases hb with rfl | rfl
    · rw [cos_alpha]
      norm_num
    · rw [cos_ordinary]
      norm_num
  · rw [mixedSum ha hb eq, cos_pi]
    norm_num

/-- Each common neighbour of the two endpoints has a distinct companion. -/
private def Paired (S : Set E3) (v u : E3) : Prop :=
  ∀ w ∈ link S v, w ∈ link S u → ∃ z ∈ link S v, z ∈ link S u ∧ w ≠ z

/-- Pairing depends only on the unordered edge. -/
private theorem Paired.swap (h : Paired S v u) : Paired S u v := by
  intro w hwu hwv
  obtain ⟨z, hzv, hzu, hne⟩ := h w hwv hwu
  exact ⟨z, hzu, hzv, hne⟩

/-- Among two possible common neighbours, both are present or both are absent. -/
private theorem pairedCandidates (hp : p ∈ link S v) (hr : r ∈ link S v) (hne : p ≠ r)
    (only : ∀ w ∈ link S v, w ∈ link S u → w = p ∨ w = r) :
    Paired S v u ↔ (inner ℝ p u = 1/2 ↔ inner ℝ r u = 1/2) := by
  constructor
  · intro h
    constructor
    · intro e
      obtain ⟨z, hzv, hzu, hn⟩ := h p hp ⟨hp.1, e⟩
      exact ((only z hzv hzu).resolve_left hn.symm) ▸ hzu.2
    · intro e
      obtain ⟨z, hzv, hzu, hn⟩ := h r hr ⟨hr.1, e⟩
      exact ((only z hzv hzu).resolve_right hn.symm) ▸ hzu.2
  · intro h w hwv hwu
    rcases only w hwv hwu with rfl | rfl
    · exact ⟨r, hr, ⟨hr.1, h.mp hwu.2⟩, hne⟩
    · exact ⟨p, hp, ⟨hp.1, h.mpr hwu.2⟩, hne.symm⟩

/-- The incident gaps have equal lengths exactly at a paired edge. -/
private theorem pairedAt (h : Shell S) (hu : u ∈ link S v) (hp : p ∈ link S v)
    (hr : r ∈ link S v) (ha : GapValue a) (hb : GapValue b)
    (qu : inner ℝ q u < 0) (rp : inner ℝ r p < 0)
    (pu : inner ℝ p u = 1/2 ↔ a = alpha) (ru : inner ℝ r u = 1/2 ↔ b = alpha)
    (cover : ∀ w ∈ link S v, (w = u ∨ w = q) ∨ (w = p ∨ w = r)) :
    Paired S v u ↔ a = b := by
  have hne : p ≠ r := by
    intro e
    rw [← e, h.self hp.1] at rp
    linarith
  have only : ∀ w ∈ link S v, w ∈ link S u → w = p ∨ w = r := by
    intro w hwv hwu
    have dot := hwu.2
    apply (cover w hwv).resolve_left
    rintro (rfl | rfl)
    · linarith only [dot, h.self hu.1]
    · linarith only [dot, qu]
  rw [pairedCandidates hp hr hne only, pu, ru]
  constructor
  · intro e
    rcases ha with ha | ha
    · exact ha.trans (e.mp ha).symm
    rcases hb with hb | hb
    · exact (e.mpr hb).trans hb.symm
    exact ha.trans hb.symm
  · rintro rfl
    rfl

/-- Read the first three edge types from one list, including the wraparound gap. -/
private theorem listTypes (h : Shell S) (l : ListFour S v u n a b c d)
    (ha : GapValue a) (hb : GapValue b) (hc : GapValue c) (hd : GapValue d) :
    (Paired S v u ↔ a = d) ∧ (Paired S v (turn v u n a) ↔ a = b) ∧
      (Paired S v (turn v u n (a+b)) ↔ b = c) := by
  let p := turn v u n a
  let q := turn v u n (a+b)
  let r := turn v u n (a+b+c)
  have hu := l.first.start
  have hp : p ∈ link S v := l.second.start
  have hq : q ∈ link S v := l.third.start
  have hr : r ∈ link S v := l.fourth.start
  have f := l.first.axes
  have pu := adjacent f ha a 0 (sub_zero a)
  have qp := adjacent f hb (a+b) a (by ring)
  have rq := adjacent f hc (a+b+c) (a+b) (by ring)
  have ur := adjacent f hd (2 * π) (a+b+c) (by linarith only [l.total])
  have qu := diagonal f ha hb (a+b) 0 (sub_zero _)
  have rp := diagonal f hb hc (a+b+c) a (by ring)
  rw [turnZero] at pu qu
  rw [turnPeriod] at ur
  have cover : ∀ w ∈ link S v, (w = u ∨ w = q) ∨ (w = p ∨ w = r) := by
    intro w hw
    rw [or_assoc]
    exact (l.covers w hw).imp id (fun e => or_left_comm.mp e)
  refine ⟨pairedAt h hu hp hr ha hd qu rp pu ?_ cover,
    pairedAt h hp hu hq ha hb rp qu ?_ qp (fun w hw => (cover w hw).symm),
    pairedAt h hq hp hr hb hc ?_ rp ?_ rq (fun w hw => (cover w hw).imp Or.symm id)⟩
  · rw [real_inner_comm u r]
    exact ur
  · rw [real_inner_comm p u]
    exact pu
  · rw [real_inner_comm q u]
    exact qu
  · rw [real_inner_comm q p]
    exact qp

/-- A global test determines whether to restrict the choice of starting edge. -/
private def HasPaired (S : Set E3) : Prop := ∃ v ∈ S, ∃ u ∈ link S v, Paired S v u

/-- Travel from u to v on a paired edge whenever the shell has one. -/
private def Selected (S : Set E3) (v u : E3) : Prop :=
  v ∈ S ∧ u ∈ link S v ∧ (HasPaired S → Paired S v u)

/-- The shell has at least one edge satisfying the selection rule. -/
private theorem startEdge (h : Shell S) : ∃ v u, Selected S v u := by
  by_cases ex : HasPaired S
  · obtain ⟨v, hv, u, hu, hu'⟩ := ex
    exact ⟨v, u, hv, hu, fun _ => hu'⟩
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by rw [h.card]; decide)
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := link S v) (by
    have := h.many v hv
    omega)
  exact ⟨v, u, hv, hu, fun he => (ex he).elim⟩

/-- The projected opposite of u at v is the difference v − u. -/
private theorem turnHalf (v u n : E3) : turn v u n π = v - u := by
  ext i
  simp [turn, cos_pi, sin_pi]
  ring

/-- A selected edge always has a selected continuation through its terminal vertex. -/
private theorem continueEdge (h : Shell S) (edge : Selected S v u)
    (l : ListFour S v u n a b c d) (ha : GapValue a) (hb : GapValue b)
    (hc : GapValue c) (hd : GapValue d) : Selected S (v-u) v := by
  obtain ⟨ad, ab, bc⟩ := listTypes h l ha hb hc hd
  have hne : a ≠ b := by
    intro e
    have ex : HasPaired S := ⟨v, edge.1, _, l.first.last, ab.mpr e⟩
    have eq := ad.mp (edge.2.2 ex)
    exact noTriple ha hc (by linarith only [l.total, e, eq])
  have half := mixedSum ha hb hne
  have pair : HasPaired S → Paired S v (turn v u n (a+b)) := by
    intro ex
    have eq := ad.mp (edge.2.2 ex)
    exact bc.mpr (by linarith only [l.total, half, eq])
  have hq := l.third.start
  rw [half, turnHalf] at hq pair
  exact ⟨hq.1, reverseLink edge.1 hq, fun ex => (pair ex).swap⟩

/-- Four consecutive differences give the remaining vertices of the great hexagon. -/
private theorem followEdges (start : ∃ v u, Selected S v u)
    (step : ∀ {v u : E3}, Selected S v u → Selected S (v-u) v) : hasHexagon S := by
  obtain ⟨v, u, edge⟩ := start
  have e₁ := step edge
  have e₂ := step e₁
  rw [sub_sub_cancel_left] at e₂
  have e₃ := step e₂
  rw [show -u - (v-u) = -v by abel] at e₃
  have e₄ := step e₃
  rw [neg_sub_neg] at e₄
  exact ⟨u, edge.2.1.1, v, edge.1, edge.2.1.2, e₁.1, e₂.1, e₃.1, e₄.1⟩

/-- A shell with the stated based lists and two possible arc lengths contains a hexagon. -/
theorem ringByEdges {S : Set E3} (h : Shell S)
    (lists : ∀ {v u n : E3}, v ∈ S → u ∈ link S v → Axes v u n →
      ∃ a b c d : ℝ, ListFour S v u n a b c d)
    (law : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → x = alpha ∨ x = ordinary) :
    hasHexagon S := by
  apply followEdges (startEdge h)
  intro v u edge
  have hv := edge.1
  have hu := edge.2.1
  obtain ⟨n, f⟩ := makeAxes (h.self hv) (h.self hu.1) (reverseLink hv hu).2
  obtain ⟨a, b, c, d, l⟩ := lists hv hu f
  exact continueEdge h edge l (law l.first) (law l.second) (law l.third) (law l.fourth)

end Fcc.Goel.Ring
