module

public import FccRingAxes
public import FccRingChoice
public import FccFourGaps

/-!
# Ordinary gaps on contact circles

Maximize the lengths of actual empty arcs above the threshold. Swapping the
two contacts gives another arc whose partner is bounded by this maximum.
The half-angle equality case determines the maximum, then all such gaps.
-/

@[expose] public section

open Real

namespace Fcc.Goel.Ring

/-- The inner product with the initial contact determines the cosine of the arc. -/
private theorem fromBase {v u n : E3} (f : Axes v u n) (x : ℝ) :
    inner ℝ (turn v u n x) u = (1 + 3 * cos x) / 4 := by
  have e := turnDot f x 0
  rwa [turnZero, sub_zero] at e

/-- Lengths above the threshold realized in some frame of the shell. -/
private def realized (S : Set E3) : Set ℝ :=
  {x | beta < x ∧ ∃ v u n, Arc S v u n x}

/-- Each arc length is recovered from a pair of shell points on the principal branch. -/
private theorem finiteRealized {S : Set E3} (h : Shell S) : (realized S).Finite := by
  let angle : E3 × E3 → ℝ := fun p => arccos ((4 * inner ℝ p.1 p.2 - 1) / 3)
  apply ((h.finite.prod h.finite).image angle).subset
  rintro x ⟨_, v, u, n, g⟩
  refine ⟨(turn v u n x, u), ⟨g.last.1, g.start.1⟩, ?_⟩
  change arccos ((4 * inner ℝ (turn v u n x) u - 1) / 3) = x
  rw [fromBase g.axes, show (4 * ((1 + 3 * cos x) / 4) - 1) / 3 = cos x by ring]
  exact arccos_cos g.pos.le g.small.le

/-- An empty arc has a unique length in a fixed based and oriented frame. -/
private theorem sameLength {S : Set E3} {v u n : E3} {x y : ℝ}
    (g : Arc S v u n x) (k : Arc S v u n y) : x = y :=
  le_antisymm (le_of_not_gt fun lt => g.empty y k.pos lt k.last)
    (le_of_not_gt fun lt => k.empty x g.pos lt g.last)

/-- A partner in a based list is itself an arc, including when both lengths coincide. -/
private theorem partnerLength {S : Set E3}
    (lists : ∀ {v u n : E3}, v ∈ S → u ∈ link S v → Axes v u n →
      ∃ a b c d : ℝ, ListFour S v u n a b c d)
    (sep : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → Separated x)
    (noExc : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → x ≠ exceptional)
    (x : ℝ) (hx : x ∈ realized S) : ∃ y ∈ realized S, x + y = 2 * ordinary := by
  obtain ⟨xl, v, u, n, g⟩ := hx
  obtain ⟨a, b, c, d, l⟩ := lists g.mem g.start g.axes
  have e := sameLength l.first g
  subst a
  rcases pairGaps l.total xl (sep l.second) (sep l.third) (sep l.fourth) (noExc g) with
    ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩
  · exact ⟨b, ⟨h, _, _, _, l.second⟩, s⟩
  · exact ⟨c, ⟨h, _, _, _, l.third⟩, s⟩
  · exact ⟨d, ⟨h, _, _, _, l.fourth⟩, s⟩

/-- Inner product of the two endpoints reached in the same normal direction. -/
private theorem acrossDot {v u n : E3} (f : Axes v u n) (x y : ℝ) :
    8 * inner ℝ (turn v u n x) (turn u v n y) =
      1 + 3 * (cos x + cos y) - 3 * cos x * cos y + 6 * sin x * sin y := by
  simp only [turn, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u, real_inner_comm v n, real_inner_comm u n,
    f.uu, f.vv, f.nn, f.vu, f.vn, f.un]
  ring

/-- The strict ordinary ranges give an inner product above the noncontact threshold. -/
private theorem acrossEstimate {x y : ℝ} (xl : beta < x) (xu : x < 2 * π / 3)
    (yl : beta < y) (yu : y < 2 * π / 3) :
    7 / 4 < 1 + 3 * (cos x + cos y) - 3 * cos x * cos y + 6 * sin x * sin y := by
  have cx := cos_of_ordinary_range xl xu
  have cy := cos_of_ordinary_range yl yu
  have sx := (sin_of_ordinary_range xl xu).1
  have sy := (sin_of_ordinary_range yl yu).1
  have hc : cos x * cos y < 1 / 4 := by
    calc
      _ < (-1 / 2) * cos y := mul_lt_mul_of_neg_right cx.1 (by linarith only [cy.2])
      _ < (-1 / 2) * (-1 / 2) := mul_lt_mul_of_neg_left cy.1 (by norm_num)
      _ = _ := by norm_num
  have hs : 3 / 4 < sin x * sin y := by
    calc
      3 / 4 = √3 / 2 * (√3 / 2) := by
        rw [← sq, div_pow, sq_sqrt (by norm_num)]
        norm_num
      _ < _ := mul_lt_mul sx sy.le (by positivity) ((show 0 < √3 / 2 by positivity).trans sx).le
  linarith only [cx.1, cy.1, hc, hs]

/-- The endpoints are distinct by their products with the base vector.
The shell law then forces contact and hence the trigonometric identity. -/
private theorem acrossRelation {S : Set E3} (h : Shell S) {v u n : E3} {x y : ℝ}
    (g : Arc S v u n x) (k : Arc S u v n y) (xl : beta < x) (xu : x < 2 * π / 3)
    (yl : beta < y) (yu : y < 2 * π / 3) :
    (1 - cos x) * (1 - cos y) = 2 * sin x * sin y := by
  have ne : turn v u n x ≠ turn u v n y := by
    intro eq
    have e := fromBase g.axes x
    rw [eq, k.last.2] at e
    linarith only [e, (cos_of_ordinary_range xl xu).2]
  have d := acrossDot g.axes x y
  have p : inner ℝ (turn v u n x) (turn u v n y) = 1 / 2 :=
    (h.sep g.last.1 k.last.1 ne).resolve_right (by
      linarith only [d, acrossEstimate xl xu yl yu])
  linear_combination d / 3 - 8 * p / 3

/-- At the greatest realized length, the swapped arc's partner supplies
the lower bound needed for equality of the two half-angle estimates. -/
private theorem greatestLength {S : Set E3} (h : Shell S)
    (lists : ∀ {v u n : E3}, v ∈ S → u ∈ link S v → Axes v u n →
      ∃ a b c d : ℝ, ListFour S v u n a b c d)
    (law : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → x = alpha ∨ (beta < x ∧ x < 2 * π / 3))
    (opp : ∀ {v u n : E3} {x y : ℝ}, Arc S v u n x → beta < x → Arc S u v n y → y ≠ alpha)
    (pair : ∀ x ∈ realized S, ∃ y ∈ realized S, x + y = 2 * ordinary)
    {x : ℝ} (hm : IsGreatest (realized S) x) : x = ordinary := by
  obtain ⟨xl, v, u, n, g⟩ := hm.1
  have nx : x ≠ alpha := ((alpha_lt_pi_div_two.trans pi_div_two_lt_beta).trans xl).ne'
  have xu := ((law g).resolve_left nx).2
  obtain ⟨y, b, c, d, l⟩ := lists g.start.1 (reverseLink g.mem g.start) g.axes.swap
  obtain ⟨yl, yu⟩ := (law l.first).resolve_left (opp g xl l.first)
  have eq := acrossRelation h g l.first xl xu yl yu
  obtain ⟨z, hz, sum⟩ := pair y ⟨yl, u, v, n, l.first⟩
  exact (ordinary_pair_eq xl xu yl yu eq (by linarith only [sum, hm.2 hz])).1

/-- Every arc is a contact gap or the supplement of one.
The listed geometric hypotheses supply the inputs to the maximum argument. -/
theorem regularAngles {S : Set E3} (h : Shell S)
    (lists : ∀ {v u n : E3}, v ∈ S → u ∈ link S v → Axes v u n →
      ∃ a b c d : ℝ, ListFour S v u n a b c d)
    (kinds : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x →
      x = alpha ∨ (beta < x ∧ x < 2 * π / 3) ∨ x = exceptional)
    (noExc : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → x ≠ exceptional)
    (opp : ∀ {v u n : E3} {x y : ℝ}, Arc S v u n x → beta < x → Arc S u v n y → y ≠ alpha)
    {v u n : E3} {x : ℝ} (g : Arc S v u n x) : x = alpha ∨ x = ordinary := by
  have law : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x →
      x = alpha ∨ (beta < x ∧ x < 2 * π / 3) :=
    fun k => (kinds k).imp_right fun r => r.resolve_right (noExc k)
  rcases law g with e | ⟨xl, _⟩
  · exact Or.inl e
  have sep : ∀ {v u n : E3} {x : ℝ}, Arc S v u n x → Separated x :=
    fun k => (law k).imp_right And.left
  have pair := partnerLength lists sep noExc
  have hx : x ∈ realized S := ⟨xl, v, u, n, g⟩
  have nonempty : (realized S).Nonempty := ⟨x, hx⟩
  have hm := nonempty.isGreatest_csSup (finiteRealized h)
  have e := greatestLength h lists law opp pair hm
  obtain ⟨y, hy, sum⟩ := pair x hx
  exact Or.inr (by linarith only [hm.2 hx, hm.2 hy, e, sum])

end Fcc.Goel.Ring
