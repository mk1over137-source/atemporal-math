import WritheFraction

/-!
# Uniform words and uniform links

`W n` is the set of words of length `n` whose closure has two components. A link type with
`c` crossings is a class of words in `W (c - 2)` under Schubert's condition, that is, a word up
to reversal. Reversal preserves all invariants once the relative orientation is carried along.
-/

namespace Writhe

open Letter

/-! ### Words of a given length -/

/-- All words of length `n`. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (words n).image (R :: ·) ∪ (words n).image (L :: ·)

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons l w => cases l <;> simp [words, ih]

theorem sum_words {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Word → M) :
    ∑ w ∈ words (n + 1), f w = ∑ w ∈ words n, (f (R :: w) + f (L :: w)) := by
  rw [words, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  · intro x _ y _ h; exact (List.cons_injective h)
  · intro x _ y _ h; exact (List.cons_injective h)
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, h⟩ := h2
    simp at h

theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, sum_words, Finset.sum_const, ih]
    simp [pow_succ]

/-- The words of length `n` whose closure has two components. -/
def W (n : ℕ) : Finset Word := (words n).filter TwoComponents

theorem mem_W {n : ℕ} {w : Word} : w ∈ W n ↔ w.length = n ∧ TwoComponents w := by
  rw [W, Finset.mem_filter, mem_words]

/-- The indicator of position `c`. -/
def atC (x : St) : ℤ := if x.1 = .c then 1 else 0

/-- The number of words of length `n` leading from a position to `c`. -/
theorem sum_atC (n : ℕ) (x : St) :
    3 * ∑ w ∈ words n, atC (final w x) = 2 ^ n + (3 * atC x - 1) * (-1) ^ n := by
  induction n generalizing x with
  | zero => simp [words, final]
  | succ n ih =>
    have h1 (l : Letter) (w : Word) : final (l :: w) x = final w (next l x) := rfl
    simp only [sum_words, Finset.sum_add_distrib, mul_add, h1, ih]
    obtain ⟨p, s⟩ := x
    cases p <;> simp [next, atC] <;> ring

/-- `|W_n| = (2^n + 2 (-1)^n) / 3`. -/
theorem card_W (n : ℕ) : (3 : ℤ) * (W n).card = 2 ^ n + 2 * (-1) ^ n := by
  have h := sum_atC n (.c, true)
  have h1 : ∑ w ∈ words n, atC (final w (.c, true)) = (W n).card := by
    rw [W, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : TwoComponents w
    · rw [if_pos hw, atC, if_pos ((twoComponents_iff w true).1 hw)]; rfl
    · rw [if_neg hw, atC, if_neg (fun h => hw ((twoComponents_iff w true).2 h))]; rfl
  rw [← h1, h]
  simp [atC]

/-! ### Reversal -/

theorem total_append (f : Letter → St → ℤ) (v w : Word) (x : St) :
    total f (v ++ w) x = total f v x + total f w (final v x) := by
  induction v generalizing x with
  | nil => simp [total, final]
  | cons l v ih => simp only [List.cons_append, total, final, ih]; ring

theorem final_append (v w : Word) (x : St) : final (v ++ w) x = final w (final v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons l v ih => exact ih _

theorem final_reverse (w : Word) (x : St) : final w.reverse (final w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, final_append]
    exact (congrArg (next l) (ih (next l x))).trans (next_next l x)

theorem total_reverse (f : Letter → St → ℤ) (hf : ∀ l x, f l (next l x) = f l x) (w : Word)
    (x : St) : total f w.reverse (final w x) = total f w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, total_append, final, ih, final_reverse, total, total, total, hf]
    ring

/-- The relative orientation seen from the last disc. -/
def turn (w : Word) (s : Bool) : Bool := (final w (.c, s)).2

theorem final_c (w : Word) (h : TwoComponents w) (s : Bool) :
    final w (.c, s) = (.c, turn w s) :=
  Prod.ext ((twoComponents_iff w s).1 h) rfl

theorem reverse_final (w : Word) (h : TwoComponents w) (s : Bool) :
    final w.reverse (.c, turn w s) = (.c, s) := by
  rw [← final_c w h, final_reverse]

theorem twoComponents_reverse (w : Word) (h : TwoComponents w) : TwoComponents w.reverse := by
  rw [twoComponents_iff _ (turn w true), reverse_final w h]

theorem turn_reverse (w : Word) (h : TwoComponents w) (s : Bool) :
    turn w.reverse (turn w s) = s := by
  rw [turn, reverse_final w h]

theorem selfSum_reverse (w : Word) (h : TwoComponents w) (s : Bool) :
    selfSum w.reverse (turn w s) = selfSum w s := by
  rw [selfSum_eq _ _ (twoComponents_reverse w h), selfSum_eq _ _ h, ← final_c w h,
    total_reverse dM (by decide)]

theorem mixedSum_reverse (w : Word) (h : TwoComponents w) (s : Bool) :
    mixedSum w.reverse (turn w s) = mixedSum w s := by
  rw [mixedSum_eq _ _ (twoComponents_reverse w h), mixedSum_eq _ _ h, ← final_c w h,
    total_reverse dT (by decide), final_reverse, turn]
  ring

theorem linking_reverse (w : Word) (h : TwoComponents w) (s : Bool) :
    linking w.reverse (turn w s) = linking w s := by
  rw [linking, linking, mixedSum_reverse w h]

theorem imbalance_reverse (w : Word) : imbalance w.reverse = imbalance w := by
  simp [imbalance]

theorem average_reverse (w : Word) (h : TwoComponents w) : average w.reverse = average w := by
  have h1 := two_mul_average w true h
  have h2 := two_mul_average w.reverse (turn w true) (twoComponents_reverse w h)
  rw [selfSum_reverse w h, imbalance_reverse] at h2
  omega

/-! ### Palindromes -/

theorem palindrome_ext (k : ℕ) (v w : Word) (hv : v.reverse = v) (hw : w.reverse = w)
    (hl : v.length = w.length) (hk : v.length ≤ 2 * k) (h : v.take k = w.take k) : v = w := by
  have low : ∀ i (h1 : i < v.length) (h2 : i < w.length), i < k → v[i] = w[i] := by
    intro i h1 h2 hi
    have := congrArg (fun u : Word => u[i]?) h
    simpa [List.getElem?_take, hi, h1, h2] using this
  have rev : ∀ (u : Word) (_ : u.reverse = u) i (h1 : i < u.length),
      u[i] = u[u.length - 1 - i]'(by omega) := by
    intro u hu i h1
    have h2 : i < u.reverse.length := by simpa using h1
    calc u[i] = u.reverse[i] := by simp only [hu]
      _ = _ := List.getElem_reverse h2
  refine List.ext_getElem hl fun i h1 h2 => ?_
  by_cases hi : i < k
  · exact low i h1 h2 hi
  · rw [rev v hv i h1, rev w hw i h2]
    simp only [hl]
    exact low _ (by omega) (by omega) (by omega)

/-- The palindromes in `W n`. -/
def palindromes (n : ℕ) : Finset Word := (W n).filter fun w => w.reverse = w

theorem card_palindromes (n : ℕ) : (palindromes n).card ≤ 2 ^ ((n + 1) / 2) := by
  rw [← card_words]
  refine Finset.card_le_card_of_injOn (fun w => w.take ((n + 1) / 2)) ?_ ?_
  · intro w hw
    simp only [palindromes, Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hw
    simp only [Finset.mem_coe, mem_words, List.length_take, hw.1.1]
    omega
  · intro v hv w hw h
    simp only [palindromes, Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hv hw
    exact palindrome_ext _ v w hv.2 hw.2 (hv.1.1.trans hw.1.1.symm) (by omega) h

end Writhe
