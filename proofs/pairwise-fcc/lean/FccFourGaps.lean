module

public import FccRingDefs

/-!
# Four angular gaps in a full turn

The cosine test applies before the gaps are known to be smaller than π.
The full-turn equation then bounds each gap and rules out an interior contact.
-/

@[expose] public section

open Real

namespace Fcc.Goel.Ring

/-- A contact angle or a gap strictly above the noncontact threshold. -/
def Separated (t : ℝ) : Prop := t = alpha ∨ beta < t

/-- A positive angular difference satisfying the shell cosine test is separated. -/
theorem angleBound {t : ℝ} (ht : 0 < t) (hq : cos t = 1/3 ∨ cos t < -1/6) :
    Separated t := by
  rcases lt_or_ge beta t with h | h
  · exact Or.inr h
  have hπ : beta ≤ π := arccos_le_pi _
  have hb := cos_le_cos_of_nonneg_of_le_pi ht.le hπ h
  rw [cos_beta] at hb
  exact Or.inl (injOn_cos ⟨ht.le, h.trans hπ⟩ ⟨arccos_nonneg _, arccos_le_pi _⟩
    ((hq.resolve_right hb.not_gt).trans cos_alpha.symm))

/-- Every separated gap is at least the contact angle. -/
private theorem gapLower {t : ℝ} (h : Separated t) : alpha ≤ t :=
  h.elim (fun e => e.ge) (fun g => (alpha_lt_pi_div_two.trans pi_div_two_lt_beta).le.trans g.le)

/-- If the first gap is not exceptional, the remaining three cannot all be contact angles. -/
private theorem otherGap {a b c d : ℝ} (s : a+b+c+d = 2*π)
    (hb : Separated b) (hc : Separated c) (hd : Separated d) (ne : a ≠ exceptional) :
    beta < b ∨ beta < c ∨ beta < d := by
  rcases hb with rfl | h
  · rcases hc with rfl | h
    · rcases hd with rfl | h
      · exact (ne (by unfold exceptional; linarith only [s])).elim
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-- Two gaps above the threshold force the other two to be contact angles. -/
private theorem pairSum {a b c d : ℝ} (s : a+b+c+d = 2*π)
    (ha : beta < a) (hb : beta < b) (hc : Separated c) (hd : Separated d) :
    a+b = 2*ordinary := by
  have ec : c = alpha := hc.resolve_right (by
    linarith only [s, ha, hb, gapLower hd, alpha_add_three_beta_gt])
  have ed : d = alpha := hd.resolve_right (by
    linarith only [s, ha, hb, ec, alpha_add_three_beta_gt])
  unfold ordinary
  linarith only [s, ec, ed]

/-- A nonexceptional gap above the threshold has a partner among the other three. -/
theorem pairGaps {a b c d : ℝ} (s : a+b+c+d = 2*π)
    (ha : beta < a) (hb : Separated b) (hc : Separated c) (hd : Separated d)
    (ne : a ≠ exceptional) :
    (a+b = 2*ordinary ∧ beta < b) ∨ (a+c = 2*ordinary ∧ beta < c) ∨
      (a+d = 2*ordinary ∧ beta < d) := by
  rcases otherGap s hb hc hd ne with h | h | h
  · exact Or.inl ⟨pairSum s ha h hc hd, h⟩
  · exact Or.inr (Or.inl ⟨pairSum (by linarith only [s]) ha h hb hd, h⟩)
  · exact Or.inr (Or.inr ⟨pairSum (by linarith only [s]) ha h hb hc, h⟩)

/-- A gap in a list of four is shorter than a half turn and has one of three forms. -/
theorem gapBound {a b c d : ℝ} (s : a+b+c+d = 2*π)
    (ha : Separated a) (hb : Separated b) (hc : Separated c) (hd : Separated d) :
    0 < a ∧ a < π ∧ (a = alpha ∨ (beta < a ∧ a < 2 * π / 3) ∨ a = exceptional) := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [gapLower ha, pi_div_three_lt_alpha, pi_pos]
  · linarith only [s, gapLower hb, gapLower hc, gapLower hd, pi_div_three_lt_alpha]
  rcases ha with e | h
  · exact Or.inl e
  by_cases he : a = exceptional
  · exact Or.inr (Or.inr he)
  refine Or.inr (Or.inl ⟨h, ?_⟩)
  rcases pairGaps s h hb hc hd he with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩
  all_goals
    unfold ordinary at e
    linarith only [e, g, two_alpha_add_beta_gt]

/-- A fifth point cannot split any of the four gaps into two separated pieces. -/
theorem noSplit {a b c d : ℝ} (s : a+b+c+d = 2*π)
    (ha : Separated a) (hb : Separated b) (hc : Separated c) (hd : Separated d)
    {x y : ℝ} (hx : Separated x) (hy : Separated y) : x + y ≠ a := by
  have hi : a < alpha + beta := by
    linarith only [s, gapLower hb, gapLower hc, gapLower hd, four_alpha_add_beta_gt]
  intro e
  rcases hx with rfl | h
  · rcases hy with rfl | h
    · rcases (gapBound s ha hb hc hd).2.2 with eq | ⟨_, lt⟩ | eq
      · linarith only [e, eq, pi_div_three_lt_alpha, pi_pos]
      · linarith only [e, lt, pi_div_three_lt_alpha]
      · unfold exceptional at eq
        linarith only [e, eq, five_alpha_lt]
    · linarith only [e, h, hi]
  · linarith only [e, h, hi, gapLower hy]

end Fcc.Goel.Ring
