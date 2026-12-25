import WritheDiagram

/-!
# Fractions, reversal and Schubert's classification

The closure of a word is the two-bridge link `S(p, q)`. Schubert's theorem says when two of
these links are isotopic. Here its arithmetic condition is shown to hold exactly for equal or
reversed words.
-/

namespace Writhe

open Letter

/-- One step of the Euclidean algorithm, run backwards. -/
def grow : ℕ × ℕ → Letter → ℕ × ℕ
  | (u, v), R => (u + v, v)
  | (u, v), L => (u, u + v)

/-- Conway's fraction `u / v` of the tangle in the disc. -/
def fraction (w : Word) : ℕ × ℕ := w.foldl grow (1, 1)

/-- The parameters `(p, q)` of the two-bridge link `S(p, q)` obtained by closing a word. -/
def twoBridge (w : Word) : ℕ × ℕ := ((fraction w).1 + (fraction w).2, (fraction w).2)

/-- Schubert's condition for `S(p, q)` and `S(p', q')` to be isotopic as unoriented links. -/
def Schubert (x y : ℕ × ℕ) : Prop :=
  x.1 = y.1 ∧ (x.2 ≡ y.2 [MOD x.1] ∨ x.2 * y.2 ≡ 1 [MOD x.1])

instance (x y : ℕ × ℕ) : Decidable (Schubert x y) := by unfold Schubert; infer_instance

theorem fraction_append (w : Word) (l : Letter) : fraction (w ++ [l]) = grow (fraction w) l := by
  simp [fraction]

theorem fraction_pos (w : Word) : 0 < (fraction w).1 ∧ 0 < (fraction w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp [fraction]
  | append_singleton w l ih =>
    rw [fraction_append]
    cases l <;> simp only [grow] <;> omega

theorem fraction_coprime (w : Word) : (fraction w).1.Coprime (fraction w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp [fraction]
  | append_singleton w l ih =>
    rw [fraction_append]
    cases l <;> simpa [grow] using ih

theorem fraction_injective : Function.Injective fraction := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro w' h
    induction w' using List.reverseRecOn with
    | nil => rfl
    | append_singleton w' l' _ =>
      have h1 := fraction_pos w'
      rw [fraction_append] at h
      cases l' <;> simp [fraction, grow, Prod.ext_iff] at h <;> simp [fraction] at h1 <;> omega
  | append_singleton w l ih =>
    intro w' h
    have h0 := fraction_pos w
    induction w' using List.reverseRecOn with
    | nil =>
      rw [fraction_append] at h
      cases l <;> simp [fraction, grow, Prod.ext_iff] at h <;> simp [fraction] at h0 <;> omega
    | append_singleton w' l' _ =>
      have h1 := fraction_pos w'
      rw [fraction_append, fraction_append] at h
      cases l <;> cases l' <;> simp only [grow, Prod.ext_iff] at h
      · rw [@ih w' (Prod.ext (by omega) (by omega))]
      · omega
      · omega
      · rw [@ih w' (Prod.ext (by omega) (by omega))]

theorem fraction_surjective (n : ℕ) : ∀ u v : ℕ, u + v ≤ n → 0 < u → 0 < v → u.Coprime v →
    ∃ w, fraction w = (u, v) := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u v hn hu hv h
    rcases lt_trichotomy u v with huv | huv | huv
    · obtain ⟨w, hw⟩ := ih u (v - u) (by omega) hu (by omega)
        ((Nat.coprime_sub_self_right huv.le).2 h)
      refine ⟨w ++ [L], ?_⟩
      rw [fraction_append, hw, grow, Nat.add_sub_cancel' huv.le]
    · subst huv
      rw [Nat.coprime_self] at h
      exact ⟨[], by simp [fraction, h]⟩
    · obtain ⟨w, hw⟩ := ih (u - v) v (by omega) (by omega) hv
        ((Nat.coprime_sub_self_left huv.le).2 h)
      refine ⟨w ++ [R], ?_⟩
      rw [fraction_append, hw, grow, Nat.sub_add_cancel huv.le]

theorem twoBridge_lt (w : Word) : 0 < (twoBridge w).2 ∧ (twoBridge w).2 < (twoBridge w).1 := by
  have := fraction_pos w
  simp only [twoBridge]; omega

theorem twoBridge_coprime (w : Word) : (twoBridge w).1.Coprime (twoBridge w).2 := by
  simpa [twoBridge] using fraction_coprime w

theorem twoBridge_injective : Function.Injective twoBridge := by
  intro w w' h
  apply fraction_injective
  simp only [twoBridge, Prod.ext_iff] at h
  exact Prod.ext (by omega) h.2

/-- Every two-bridge link `S(p, q)` with coprime `0 < q < p` is the closure of one word. -/
theorem existsUnique_word (p q : ℕ) (h0 : 0 < q) (h1 : q < p) (h : p.Coprime q) :
    ∃! w, twoBridge w = (p, q) := by
  obtain ⟨w, hw⟩ := fraction_surjective p (p - q) q (by omega) (by omega) h0
    ((Nat.coprime_sub_self_left h1.le).2 h)
  have : twoBridge w = (p, q) := by rw [twoBridge, hw]; simp [Nat.sub_add_cancel h1.le]
  exact ⟨w, this, fun w' h' => twoBridge_injective (h'.trans this.symm)⟩

/-! ### Reversal -/

/-- The matrix of a letter. -/
def mat : Letter → Matrix (Fin 2) (Fin 2) ℕ
  | R => !![1, 1; 0, 1]
  | L => !![1, 0; 1, 1]

/-- The product of the matrices of a word, the last letter on the left. -/
def product : Word → Matrix (Fin 2) (Fin 2) ℕ
  | [] => 1
  | l :: w => product w * mat l

/-- The exchange of the two coordinates. -/
def flip : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]

theorem product_append (w : Word) (l : Letter) : product (w ++ [l]) = mat l * product w := by
  induction w with
  | nil => simp [product]
  | cons k w ih => rw [List.cons_append, product, ih, product, Matrix.mul_assoc]

theorem flip_mul_flip : flip * flip = 1 := by decide

theorem flip_mat (l : Letter) : flip * (mat l).transpose * flip = mat l := by
  revert l; decide

theorem product_reverse (w : Word) :
    product w.reverse = flip * (product w).transpose * flip := by
  induction w with
  | nil => simp [product, flip_mul_flip]
  | cons l w ih =>
    rw [List.reverse_cons, product_append, ih, product, Matrix.transpose_mul]
    nth_rewrite 1 [← flip_mat l]
    calc flip * (mat l).transpose * flip * (flip * (product w).transpose * flip)
        = flip * (mat l).transpose * (flip * flip) * (product w).transpose * flip := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [flip_mul_flip, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem fraction_product (w : Word) :
    fraction w = (product w 0 0 + product w 0 1, product w 1 0 + product w 1 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [fraction, product]
  | append_singleton w l ih =>
    rw [fraction_append, ih, product_append]
    cases l <;> simp [grow, mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem product_det (w : Word) :
    product w 0 0 * product w 1 1 = product w 0 1 * product w 1 0 + 1 := by
  induction w with
  | nil => simp [product]
  | cons l w ih =>
    cases l <;> simp [product, mat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem fraction_reverse (w : Word) :
    fraction w.reverse = (product w 1 1 + product w 0 1, product w 1 0 + product w 0 0) := by
  rw [fraction_product, product_reverse]
  simp [flip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Reversing a word keeps `p` and inverts `q`. -/
theorem twoBridge_reverse (w : Word) :
    (twoBridge w.reverse).1 = (twoBridge w).1 ∧
      (twoBridge w).2 * (twoBridge w.reverse).2 ≡ 1 [MOD (twoBridge w).1] := by
  have h := product_det w
  simp only [twoBridge, fraction_reverse, fraction_product w]
  generalize product w 0 0 = a at *
  generalize product w 0 1 = b at *
  generalize product w 1 0 = c at *
  generalize product w 1 1 = d at *
  refine ⟨by ring, ?_⟩
  have : (c + d) * (c + a) = 1 + (a + b + (c + d)) * c := by nlinarith
  rw [this]
  exact (Nat.modEq_iff_dvd' (by omega)).2 (by simp) |>.symm

/-- Proposition 4. Schubert's condition holds exactly for equal or reversed words. -/
theorem schubert_iff (w w' : Word) :
    Schubert (twoBridge w) (twoBridge w') ↔ w' = w ∨ w' = w.reverse := by
  obtain ⟨r1, r2⟩ := twoBridge_reverse w
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · left
      apply twoBridge_injective
      have a := twoBridge_lt w
      have b := twoBridge_lt w'
      refine Prod.ext h1.symm ?_
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt (h1 ▸ b.2)] at h2
      exact h2.symm
    · right
      apply twoBridge_injective
      have a := twoBridge_lt w.reverse
      have b := twoBridge_lt w'
      refine Prod.ext (h1.symm.trans r1.symm) ?_
      have h3 := Nat.ModEq.cancel_left_of_coprime (twoBridge_coprime w) (h2.trans r2.symm)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (h1 ▸ b.2), Nat.mod_eq_of_lt (r1 ▸ a.2)] at h3
      exact h3
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨r1.symm, Or.inr r2⟩

/-- The closure has two components exactly when `p` is even. -/
theorem twoComponents_iff_even (w : Word) : TwoComponents w ↔ Even (twoBridge w).1 := by
  have key : ∀ w : Word, (final w (.c, true)).1 =
      (if (fraction w).1 % 2 = (fraction w).2 % 2 then Pos.c else
        if (fraction w).2 % 2 = 1 then .b else .d) ∧
      ((fraction w).1 % 2 = 1 ∨ (fraction w).2 % 2 = 1) := by
    intro w
    have fa : ∀ (w : Word) (l : Letter) (x : St), final (w ++ [l]) x = next l (final w x) := by
      intro w l
      induction w with
      | nil => intro x; rfl
      | cons k w ih => intro x; exact ih _
    induction w using List.reverseRecOn with
    | nil => simp [fraction, final]
    | append_singleton w l ih =>
      rw [fa, fraction_append]
      generalize final w (.c, true) = x at *
      obtain ⟨p, s⟩ := x
      generalize fraction w = f at *
      obtain ⟨u, v⟩ := f
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
        cases l <;> simp [hu, hv, grow, Nat.add_mod] at ih ⊢ <;> simp [ih, next]
  obtain ⟨h1, h2⟩ := key w
  rw [twoComponents_iff w true, h1, Nat.even_iff, twoBridge]
  rcases Nat.mod_two_eq_zero_or_one (fraction w).1 with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one (fraction w).2 with hv | hv <;>
    simp [hu, hv, Nat.add_mod] at h2 ⊢

end Writhe
