import WritheWords

/-!
# The decomposition at returns

Lemma 6. A word of two-component closure is cut each time the marked end returns to `c`.
-/

namespace Writhe

open Letter

/-- The other letter. -/
def other : Letter → Letter
  | R => L
  | L => R

/-- The block `R L^m R` or `L R^m L`. -/
def block (x : Letter × ℕ) : Word := x.1 :: (List.replicate x.2 (other x.1) ++ [x.1])

/-- The concatenation of a list of blocks. -/
def concat (l : List (Letter × ℕ)) : Word := (l.map block).flatten

theorem concat_cons (x : Letter × ℕ) (l : List (Letter × ℕ)) :
    concat (x :: l) = x.1 :: (List.replicate x.2 (other x.1) ++ x.1 :: concat l) := by
  simp [concat, block]

theorem replicate_cancel (l : Letter) (m m' : ℕ) (u v : Word)
    (h : List.replicate m (other l) ++ l :: u = List.replicate m' (other l) ++ l :: v) :
    m = m' ∧ u = v := by
  have hl : other l ≠ l := by cases l <;> decide
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa using h
    | succ m' => exact absurd (List.cons.inj (by simpa [List.replicate_succ] using h)).1.symm hl
  | succ m ih =>
    cases m' with
    | zero => exact absurd (List.cons.inj (by simpa [List.replicate_succ] using h)).1 hl
    | succ m' =>
      have := ih m' (by simpa [List.replicate_succ] using h)
      exact ⟨congrArg (· + 1) this.1, this.2⟩

theorem concat_injective : Function.Injective concat := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons y l' => rw [concat_cons] at h; exact absurd h (by simp [concat])
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil => rw [concat_cons] at h; exact absurd h (by simp [concat])
    | cons y l' =>
      obtain ⟨x, m⟩ := x
      obtain ⟨y, m'⟩ := y
      rw [concat_cons, concat_cons] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      dsimp only at h1 h2
      subst h1
      obtain ⟨h3, h4⟩ := replicate_cancel x m m' _ _ h2
      rw [h3, ih h4]

/-- The position of the marked end inside a block. -/
def inside : Letter → Pos
  | R => .b
  | L => .d

theorem exists_blocks (w : Word) :
    (∀ s, (final w (.c, s)).1 = .c → ∃ l, w = concat l) ∧
    ∀ x s, (final w (inside x, s)).1 = .c →
      ∃ m l, w = List.replicate m (other x) ++ x :: concat l := by
  induction w with
  | nil => exact ⟨fun _ _ => ⟨[], rfl⟩, fun x s h => by cases x <;> simp [final, inside] at h⟩
  | cons y w ih =>
    constructor
    · intro s h
      have h' : (final w (inside y, s)).1 = .c := by cases y <;> exact h
      obtain ⟨m, l, rfl⟩ := ih.2 y s h'
      exact ⟨(y, m) :: l, (concat_cons (y, m) l).symm⟩
    · intro x s h
      by_cases hy : y = x
      · subst hy
        have h' : (final w (.c, s)).1 = .c := by cases y <;> exact h
        obtain ⟨l, rfl⟩ := ih.1 s h'
        exact ⟨0, l, rfl⟩
      · have h' : y = other x ∧ (final w (inside x, !s)).1 = .c := by
          cases x <;> cases y <;> first | exact absurd rfl hy | exact ⟨rfl, h⟩
        obtain ⟨m, l, rfl⟩ := ih.2 x _ h'.2
        exact ⟨m + 1, l, by rw [h'.1]; rfl⟩

/-- The state after a block. The relative orientation changes when `m` is odd. -/
theorem final_block (x : Letter × ℕ) (s : Bool) :
    final (block x) (.c, s) = (.c, if Even x.2 then s else !s) := by
  obtain ⟨x, m⟩ := x
  have h (m : ℕ) (s : Bool) : final (List.replicate m (other x) ++ [x]) (inside x, s)
      = (.c, if Even m then s else !s) := by
    induction m generalizing s with
    | zero => cases x <;> simp [final, inside, next]
    | succ m ih =>
      have : final (List.replicate (m + 1) (other x) ++ [x]) (inside x, s)
          = final (List.replicate m (other x) ++ [x]) (inside x, !s) := by
        cases x <;> rfl
      rw [this, ih]
      by_cases hm : Even m <;> simp [Nat.even_add_one, hm]
  have h' := h m s
  cases x <;> exact h'

/-- A concatenation of blocks has a closure with two components. -/
theorem twoComponents_concat (l : List (Letter × ℕ)) : TwoComponents (concat l) := by
  rw [twoComponents_iff _ true]
  generalize true = s
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [show concat (x :: l) = block x ++ concat l from rfl, final_append, final_block]
    exact ih _

/-- Lemma 6. A word is a concatenation of blocks if and only if its closure has two components,
and then the blocks are unique. -/
theorem existsUnique_blocks (w : Word) : TwoComponents w ↔ ∃! l, w = concat l := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (exists_blocks w).1 true ((twoComponents_iff w true).1 h)
    exact ⟨l, hl, fun l' hl' => concat_injective (hl'.symm.trans hl)⟩
  · rintro ⟨l, rfl, _⟩
    exact twoComponents_concat l

/-- The sign of a block, `1` for `R L^m R` and `-1` for `L R^m L`. -/
def side : Letter → ℤ
  | R => 1
  | L => -1

/-- A block contributes `m` or `-m` to `M`. -/
theorem block_selfSum (x : Letter × ℕ) (s : Bool) :
    total dM (block x) (.c, s) = side x.1 * x.2 := by
  obtain ⟨x, m⟩ := x
  have h (m : ℕ) (s : Bool) : total dM (List.replicate m (other x) ++ [x]) (inside x, s)
      = side x * m := by
    induction m generalizing s with
    | zero => cases x <;> simp [total, inside, dM]
    | succ m ih =>
      have : total dM (List.replicate (m + 1) (other x) ++ [x]) (inside x, s)
          = side x + total dM (List.replicate m (other x) ++ [x]) (inside x, !s) := by
        cases x <;> rfl
      rw [this, ih]; push_cast; ring
  have h' := h m s
  cases x <;> simpa [block, total, dM, next, inside] using h'

/-- A block contributes `2 - m` or `m - 2` to `D`. -/
theorem block_imbalance (x : Letter × ℕ) : imbalance (block x) = side x.1 * (2 - x.2) := by
  obtain ⟨x, m⟩ := x
  cases x <;> simp [imbalance, block, other, side, List.count_replicate]

/-- A block contributes `-2s` to twice the linking number if `m` is even, and nothing if `m` is
odd. -/
theorem block_linking (x : Letter × ℕ) (s : Bool) :
    total dT (block x) (.c, s) = if Even x.2 then -2 * sgn s else 0 := by
  obtain ⟨x, m⟩ := x
  have h (m : ℕ) (s : Bool) : total dT (List.replicate m (other x) ++ [x]) (inside x, s)
      = if Even m then -sgn s else sgn s := by
    induction m generalizing s with
    | zero => cases x <;> simp [total, inside, dT]
    | succ m ih =>
      have : total dT (List.replicate (m + 1) (other x) ++ [x]) (inside x, s)
          = total dT (List.replicate m (other x) ++ [x]) (inside x, !s) := by
        cases x <;> simp [List.replicate_succ, total, dT, inside, next, other]
      rw [this, ih]
      by_cases hm : Even m <;> cases s <;> simp [Nat.even_add_one, hm, sgn]
  have h' : total dT (block (x, m)) (.c, s)
      = -sgn s + total dT (List.replicate m (other x) ++ [x]) (inside x, s) := by
    cases x <;> rfl
  rw [h', h]
  dsimp only
  split_ifs <;> ring

/-- For a concatenation of blocks, `M` and `D` are the sums of the contributions of the blocks,
and `-ξ` is the number of blocks beginning with `R` minus the number beginning with `L`. -/
theorem sum_blocks (l : List (Letter × ℕ)) (s : Bool) :
    selfSum (concat l) s = (l.map fun x => side x.1 * (x.2 : ℤ)).sum ∧
    imbalance (concat l) = (l.map fun x => side x.1 * (2 - (x.2 : ℤ))).sum ∧
    average (concat l) = (l.map fun x => -side x.1).sum := by
  have h1 : ∀ s, total dM (concat l) (.c, s) = (l.map fun x => side x.1 * (x.2 : ℤ)).sum := by
    induction l with
    | nil => intro s; rfl
    | cons x l ih =>
      intro s
      rw [show concat (x :: l) = block x ++ concat l from rfl, total_append, final_block,
        block_selfSum, ih, List.map_cons, List.sum_cons]
  have h2 : imbalance (concat l) = (l.map fun x => side x.1 * (2 - (x.2 : ℤ))).sum := by
    clear h1
    induction l with
    | nil => rfl
    | cons x l ih =>
      have h : imbalance (concat (x :: l)) = imbalance (block x) + imbalance (concat l) := by
        rw [show concat (x :: l) = block x ++ concat l from rfl]
        simp only [imbalance, List.count_append]; push_cast; ring
      rw [h, block_imbalance, ih, List.map_cons, List.sum_cons]
  have h := twoComponents_concat l
  have h3 : selfSum (concat l) s = (l.map fun x => side x.1 * (x.2 : ℤ)).sum := by
    rw [selfSum_eq _ s h, h1]
  refine ⟨h3, h2, ?_⟩
  have h4 := two_mul_average _ s h
  have h5 : (l.map fun x => side x.1 * (x.2 : ℤ)).sum
      + (l.map fun x => side x.1 * (2 - (x.2 : ℤ))).sum = -2 * (l.map fun x => -side x.1).sum := by
    rw [← List.sum_map_add, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    ring
  rw [h3, h2, h5] at h4
  linarith

/-- The linking number of a concatenation of blocks. The first and last crossings contribute
`-(s₀ + s₁) / 2`. -/
theorem linking_blocks (l : List (Letter × ℕ)) (s : Bool) :
    2 * linking (concat l) s = total dT (concat l) (.c, s) - sgn s
      - sgn (final (concat l) (.c, s)).2 := by
  have h := twoComponents_concat l
  rw [two_mul_linking _ s h, mixedSum_eq _ s h]; ring

end Writhe
