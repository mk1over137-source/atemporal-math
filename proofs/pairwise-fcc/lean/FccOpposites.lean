module

public import FccCharts

/-! P12. Group the six vertices of an octahedral unit cell into opposite pairs. -/

public section

namespace Fcc

/-- Each site has an opposite vertex and all other distances are one. -/
private def hasOpposites (P : Finset Point) : Prop :=
  ∀ i ∈ P, ∃ j ∈ P, dist i j = Real.sqrt 2 ∧ ∀ k ∈ P, k ≠ i → k ≠ j → dist i k = 1

private theorem removeOpposites (P : Finset Point) (h : hasOpposites P) (hne : P.Nonempty) :
    ∃ (x y : Point) (Q : Finset Point), dist x y = Real.sqrt 2 ∧ Q.card = P.card - 2 ∧
      (∀ z, z ∈ P ↔ (z = x ∨ z = y) ∨ z ∈ Q) ∧
      (∀ z ∈ Q, dist x z = 1 ∧ dist y z = 1) ∧ hasOpposites Q := by
  classical
  have hgap : (1 : ℝ) ≠ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hxy, h₁⟩ := h x hx
  have hne' : x ≠ y := dist_ne_zero.mp (by rw [hxy]; positivity)
  obtain ⟨x', _, _, h₂⟩ := h y hy
  have he : x = x' := by
    by_contra hxx
    exact hgap ((h₂ x hx hne' hxx).symm.trans ((dist_comm _ _).trans hxy))
  subst x'
  let Q := (P.erase x).erase y
  have hcross (z : Point) (hz : z ∈ Q) : dist x z = 1 ∧ dist y z = 1 := by
    simp only [Q, Finset.mem_erase] at hz
    exact ⟨h₁ z hz.2.2 hz.2.1 hz.1, h₂ z hz.2.2 hz.1 hz.2.1⟩
  refine ⟨x, y, Q, hxy, ?_, ?_, hcross, ?_⟩
  · have hy' := Finset.mem_erase.mpr ⟨hne'.symm, hy⟩
    unfold Q
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, Nat.sub_sub]
  · intro z
    simp only [Q, Finset.mem_erase]
    grind
  · intro z hz
    have hz' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    obtain ⟨w, hw, hzw, hw'⟩ := h z hz'
    have hwx : w ≠ x := by
      rintro rfl
      exact hgap ((hcross z hz).1.symm.trans ((dist_comm _ _).trans hzw))
    have hwy : w ≠ y := by
      rintro rfl
      exact hgap ((hcross z hz).2.symm.trans ((dist_comm _ _).trans hzw))
    exact ⟨w, Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩, hzw,
      fun k hk => hw' k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))⟩

private theorem indexOpposites (n : ℕ) (P : Finset Point) (hc : P.card = 2 * n)
    (h : hasOpposites P) :
    ∃ p q : Fin n → Point, (∀ x, x ∈ P ↔ ∃ i, x = p i ∨ x = q i) ∧
      (∀ i, dist (p i) (q i) = Real.sqrt 2) ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = 1 ∧ dist (p i) (q j) = 1 ∧
        dist (q i) (p j) = 1 ∧ dist (q i) (q j) = 1 := by
  induction n generalizing P with
  | zero =>
    have he := Finset.card_eq_zero.mp (show P.card = 0 by omega)
    exact ⟨Fin.elim0, Fin.elim0, by simp [he], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, y, Q, hxy, hcard, hmem, hcross, hQ⟩ :=
      removeOpposites P h (Finset.card_pos.mp (by omega))
    obtain ⟨p, q, hpq, hd, he⟩ := ih Q (by omega) hQ
    have hp (i) := hcross (p i) ((hpq _).mpr ⟨i, Or.inl rfl⟩)
    have hq (i) := hcross (q i) ((hpq _).mpr ⟨i, Or.inr rfl⟩)
    refine ⟨Fin.cons x p, Fin.cons y q, ?_, ?_, ?_⟩
    · intro z
      rw [hmem, hpq]
      simp [Fin.exists_fin_succ]
    · simp [Fin.forall_fin_succ, hxy, hd]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hne => (hne rfl).elim
      · rename_i j
        exact fun _ => ⟨(hp j).1, (hq j).1, (hp j).2, (hq j).2⟩
      · rename_i i
        intro _
        simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm (p i), dist_comm (q i)] using
          And.intro (hp i).1 ⟨(hp i).2, (hq i).1, (hq i).2⟩
      · rename_i i j
        exact fun hij => he i j (fun h => hij (congrArg Fin.succ h))

/-- The distance clause of the P12 octahedron yields three mutually adjacent opposite pairs. -/
theorem octaPairs (P : Finset Point) (hP : P.card = 6 ∧ ∀ i ∈ P, ∃ j ∈ P,
    dist i j = Real.sqrt 2 ∧ ∀ k ∈ P, k ≠ i → k ≠ j → dist i k = 1) :
    ∃ p q : Fin 3 → Point, (∀ x, x ∈ P ↔ ∃ i, x = p i ∨ x = q i) ∧
      (∀ i, dist (p i) (q i) = Real.sqrt 2) ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = 1 ∧ dist (p i) (q j) = 1 ∧
        dist (q i) (p j) = 1 ∧ dist (q i) (q j) = 1 :=
  indexOpposites 3 P hP.1 hP.2

end Fcc
