module

public import FccRingChoice
public import FccRingAxes
public import FccFourGaps

/-! Order any four neighbours of a specified shell point, starting with a given
contact. A fifth contact in any of the four arcs would split a permitted angle
into two permitted angles, which the strict gap forbids. -/

@[expose] public section

noncomputable section
open Real
namespace Fcc.Goel.Ring

variable {S : Set E3} {v u n : E3}

private theorem positiveTurn (h : Shell S) (f : Axes v u n) {p : E3}
    (hp : p ∈ link S v \ {u}) :
    ∃ x : ℝ, (0 < x ∧ x < 2 * π ∧ turn v u n x ∈ link S v) ∧ turn v u n x = p := by
  obtain ⟨x, hx, hlt, he⟩ := angleExists f (h.self hp.1.1) ((real_inner_comm _ _).trans hp.1.2)
  have hn : 0 < x := by
    refine hx.lt_of_ne fun heq => hp.2 ?_
    rw [← he, ← heq, turnZero]
    exact Set.mem_singleton _
  exact ⟨x, ⟨hn, hlt, he.symm ▸ hp.1⟩, he⟩

private theorem consecutive (h : Shell S) (hv : v ∈ S) (hu : u ∈ link S v)
    (f : Axes v u n) :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 2 * π ∧
      turn v u n x ∈ link S v ∧ turn v u n y ∈ link S v ∧ turn v u n z ∈ link S v := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := threeMore h hv hu
  obtain ⟨x,hx,rfl⟩ := positiveTurn h f hp
  obtain ⟨y,hy,rfl⟩ := positiveTurn h f hq
  obtain ⟨z,hz,rfl⟩ := positiveTurn h f hr
  have xy : x ≠ y := fun e => hpq (congrArg (turn v u n) e)
  have xz : x ≠ z := fun e => hpr (congrArg (turn v u n) e)
  have yz : y ≠ z := fun e => hqr (congrArg (turn v u n) e)
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc⟩ :=
    chooseOrder (P := fun t => 0 < t ∧ t < 2 * π ∧ turn v u n t ∈ link S v) hx hy hz xy xz yz
  exact ⟨a,b,c,ha.1,hab,hbc,hc.2.1,ha.2.2,hb.2.2,hc.2.2⟩

private theorem distinctTurns (f : Axes v u n) {a b : ℝ} (hab : a < b)
    (hg : b - a < 2 * π) : turn v u n b ≠ turn v u n a := by
  intro he
  have hd := turnDot f b a
  rw [he, (turnAxes f a).uu] at hd
  have hp := sub_pos.mpr hab
  have hc : cos (b - a) = 1 := by linarith only [hd]
  exact hp.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith only [hp, pi_pos]) hg).mp hc)

private theorem separatedTurns (h : Shell S) (f : Axes v u n) {a b : ℝ}
    (ha : turn v u n a ∈ link S v) (hb : turn v u n b ∈ link S v)
    (hab : a < b) (hg : b - a < 2 * π) : Separated (b - a) := by
  have hsep := h.sep hb.1 ha.1 (distinctTurns f hab hg)
  dsimp only at hsep
  rw [turnDot f] at hsep
  apply angleBound (sub_pos.mpr hab)
  rcases hsep with e | e
  · left
    linarith only [e]
  · right
    linarith only [e]

theorem Arc.separated (h : Shell S) {x : ℝ} (g : Arc S v u n x) : Separated x := by
  have hzero : turn v u n 0 ∈ link S v := by rw [turnZero]; exact g.start
  simpa only [sub_zero] using
    separatedTurns h g.axes hzero g.last g.pos (by linarith only [g.small, pi_pos])

private theorem makeArc (h : Shell S) (hv : v ∈ S) (hu : u ∈ link S v)
    (f : Axes v u n) {a b c d : ℝ} (hs : a+b+c+d = 2 * π)
    (ha : Separated a) (hb : Separated b) (hc : Separated c) (hd : Separated d)
    (endpt : turn v u n a ∈ link S v) : Arc S v u n a := by
  obtain ⟨hp,hlt,_⟩ := gapBound hs ha hb hc hd
  refine ⟨hv,hu,f,hp,hlt,endpt,?_⟩
  intro t ht hta hmem
  have hzero : turn v u n 0 ∈ link S v := by rw [turnZero]; exact hu
  have h₁ := separatedTurns h f hzero hmem ht (by linarith only [hta, hlt, pi_pos])
  have h₂ := separatedTurns h f hmem endpt hta (by linarith only [ht,hlt,pi_pos])
  exact noSplit hs ha hb hc hd h₁ h₂ (by ring)

private theorem firstOrAfter {x y : ℝ} (g : Arc S v u n x)
    (hp : turn v u n y ∈ link S v) (h : 0 ≤ y) (h' : y < x) :
    turn v u n y = u := by
  rcases h.eq_or_lt with he | ht
  · rw [← he, turnZero]
  exact (g.empty y ht h' hp).elim

private theorem atBase {a x y : ℝ} (g : Arc S v (turn v u n a) (turnN v u n a) x)
    (hp : turn v u n y ∈ link S v) (h : a ≤ y) (h' : y < a+x) :
    turn v u n y = turn v u n a := by
  have he : turn v (turn v u n a) (turnN v u n a) (y-a) = turn v u n y := by
    rw [turnAdd, show a + (y-a) = y by ring]
  rw [← he]
  exact firstOrAfter g (he.symm ▸ hp) (sub_nonneg.mpr h) (by linarith only [h'])

private theorem closeList (h : Shell S) {a b c d : ℝ}
    (s : a+b+c+d = 2 * π) (g₁ : Arc S v u n a)
    (g₂ : Arc S v (turn v u n a) (turnN v u n a) b)
    (g₃ : Arc S v (turn v u n (a+b)) (turnN v u n (a+b)) c)
    (g₄ : Arc S v (turn v u n (a+b+c)) (turnN v u n (a+b+c)) d) :
    ListFour S v u n a b c d := by
  refine ⟨s,g₁,g₂,g₃,g₄,?_⟩
  intro p hp
  obtain ⟨t,ht,ht',rfl⟩ := angleExists g₁.axes (h.self hp.1) ((real_inner_comm _ _).trans hp.2)
  rcases lt_or_ge t a with h₁ | h₁
  · exact Or.inl (firstOrAfter g₁ hp ht h₁)
  right
  rcases lt_or_ge t (a+b) with h₂ | h₂
  · exact Or.inl (atBase g₂ hp h₁ h₂)
  right
  rcases lt_or_ge t (a+b+c) with h₃ | h₃
  · exact Or.inl (atBase g₃ hp h₂ h₃)
  rw [← s] at ht'
  exact Or.inr (atBase g₄ hp h₃ ht')

private theorem closeFour (h : Shell S) (hv : v ∈ S) (hu : u ∈ link S v)
    (f : Axes v u n) {a b c d : ℝ} (s : a+b+c+d = 2 * π)
    (ha : Separated a) (hb : Separated b) (hc : Separated c) (hd : Separated d)
    (pa : turn v u n a ∈ link S v) (pb : turn v u n (a+b) ∈ link S v)
    (pc : turn v u n (a+b+c) ∈ link S v) : ListFour S v u n a b c d := by
  refine closeList h s (makeArc h hv hu f s ha hb hc hd pa) ?_ ?_ ?_
  · apply makeArc h hv pa (turnAxes f a) (by linarith only [s]) hb hc hd ha
    rwa [turnAdd]
  · apply makeArc h hv pb (turnAxes f (a+b)) (by linarith only [s]) hc hd ha hb
    rwa [turnAdd]
  · apply makeArc h hv pc (turnAxes f (a+b+c)) (by linarith only [s]) hd ha hb hc
    rwa [turnAdd, s, turnPeriod]

theorem listFour {S : Set E3} (h : Shell S) {v u n : E3}
    (hv : v ∈ S) (hu : u ∈ link S v) (f : Axes v u n) :
    ∃ a b c d : ℝ, ListFour S v u n a b c d := by
  obtain ⟨x,y,z,hx,hxy,hyz,hz,px,py,pz⟩ := consecutive h hv hu f
  have hzero : turn v u n 0 ∈ link S v := by rw [turnZero]; exact hu
  have hfull : turn v u n (2 * π) ∈ link S v := by rw [turnPeriod]; exact hu
  have ha := separatedTurns h f hzero px hx (by linarith only [hxy,hyz,hz])
  rw [sub_zero] at ha
  have hb := separatedTurns h f px py hxy (by linarith only [hx,hyz,hz])
  have hc := separatedTurns h f py pz hyz (by linarith only [hx,hxy,hz])
  have hd := separatedTurns h f pz hfull hz (by linarith only [hx,hxy,hyz])
  refine ⟨x,y-x,z-y,2*π-z,closeFour h hv hu f (by ring) ha hb hc hd px ?_ ?_⟩
  · rwa [show x+(y-x) = y by ring]
  · rwa [show x+(y-x)+(z-y) = z by ring]

theorem arcKinds {S : Set E3} (h : Shell S) {v u n : E3} {x : ℝ} (g : Arc S v u n x) :
    x = alpha ∨ (beta < x ∧ x < 2 * π / 3) ∨ x = exceptional := by
  obtain ⟨a,b,c,d,L⟩ := listFour h g.mem g.start g.axes
  have hx : x = a := by
    rcases lt_trichotomy x a with e | e | e
    · exact (L.first.empty x g.pos e g.last).elim
    · exact e
    exact (g.empty a L.first.pos e L.first.last).elim
  rw [hx]
  exact (gapBound L.total (L.first.separated h) (L.second.separated h)
    (L.third.separated h) (L.fourth.separated h)).2.2

end Fcc.Goel.Ring

