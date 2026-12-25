import Mathlib

/-!
# Two-component two-bridge diagrams

The diagrams of Section 2. A word in the two twists `R` and `L` is read from left to
right. The state of the disc records which strand end sits at each of the four ports
and whether that end points out of the disc.
-/

namespace Writhe

/-- The two twists. `R` exchanges the ends at `b, c`, and `L` those at `c, d`. -/
inductive Letter
  | R
  | L
  deriving DecidableEq, Repr

open Letter

instance : Fintype Letter := ⟨{R, L}, fun x => by cases x <;> simp⟩

/-- A word is read from left to right. -/
abbrev Word := List Letter

/-- An end of a strand. -/
structure End where
  /-- The end belongs to the strand that joins `a` to `c` in the disc of the first crossing. -/
  first : Bool
  /-- The orientation leaves the disc at this end. -/
  out : Bool
  deriving DecidableEq, Repr

/-- The value `e` of the paper: `1` for an end pointing out of the disc, `-1` otherwise. -/
def End.val (e : End) : ℤ := if e.out then 1 else -1

/-- The ends at the four ports, clockwise from the upper left. -/
structure Disc where
  /-- The end at the upper left. -/
  a : End
  /-- The end at the upper right. -/
  b : End
  /-- The end at the lower right. -/
  c : End
  /-- The end at the lower left. -/
  d : End
  deriving DecidableEq, Repr

/-- A crossing of the closed diagram. -/
structure Crossing where
  /-- The sign, by the right-hand rule. -/
  sign : ℤ
  /-- Both strands belong to the same component, if the diagram has two components. -/
  self : Bool
  deriving DecidableEq, Repr

/-- The disc of the first crossing. The first strand leaves at `a`. The second strand leaves at
`b` if `s` is true, and at `d` otherwise. These are the two relative orientations. -/
def start (s : Bool) : Disc :=
  ⟨⟨true, true⟩, ⟨false, s⟩, ⟨true, false⟩, ⟨false, !s⟩⟩

/-- A twist exchanges two neighbouring ends, which keep their directions. -/
def Disc.twist (P : Disc) : Letter → Disc
  | R => { P with b := P.c, c := P.b }
  | L => { P with c := P.d, d := P.c }

/-- The crossing made by a twist, with its sign from the right-hand rule. When the closed
diagram has two components, they are the two strands of the first disc. -/
def Disc.crossing (P : Disc) : Letter → Crossing
  | R => ⟨P.b.val * P.c.val, P.b.first == P.c.first⟩
  | L => ⟨-(P.c.val * P.d.val), P.c.first == P.d.first⟩

/-- The first crossing, and the last one in the complementary disc. Both join `a` to `c` and
`b` to `d`. -/
def Disc.outer (P : Disc) : Crossing := ⟨-(P.a.val * P.b.val), P.a.first == P.b.first⟩

/-- The disc after all twists of a word. -/
def Disc.run : Disc → Word → Disc
  | P, [] => P
  | P, x :: w => (P.twist x).run w

/-- The crossings made by the twists of a word. -/
def Disc.twists : Disc → Word → List Crossing
  | _, [] => []
  | P, x :: w => P.crossing x :: (P.twist x).twists w

/-- All crossings of the closed diagram, from the first to the last. -/
def crossings (w : Word) (s : Bool) : List Crossing :=
  (start s).outer :: (start s).twists w ++ [((start s).run w).outer]

/-- The outside crossing joins `a` to `c`. The closed diagram has two components exactly when
these are the two ends of the same strand. -/
def TwoComponents (w : Word) : Prop :=
  ((start true).run w).c.first = ((start true).run w).a.first

instance (w : Word) : Decidable (TwoComponents w) := by unfold TwoComponents; infer_instance

/-- `M`, the sum of the signs of the self-crossings. -/
def selfSum (w : Word) (s : Bool) : ℤ :=
  (((crossings w s).filter fun x => x.self).map Crossing.sign).sum

/-- The sum of the signs of the crossings between different components. -/
def mixedSum (w : Word) (s : Bool) : ℤ :=
  (((crossings w s).filter fun x => !x.self).map Crossing.sign).sum

/-- `λ`, the linking number. See `two_mul_linking` for the parity. -/
def linking (w : Word) (s : Bool) : ℤ := mixedSum w s / 2

/-! ### Smoothings -/

/-- The two ways in which disjoint arcs join the four ports of the disc in pairs. -/
inductive Arcs
  | abcd
  | adbc
  deriving DecidableEq, Repr

/-- Smooth the crossing of one letter. The result is the new system of arcs and the number of
circles that close.

In every crossing inside the disc the overpass runs from the upper left to the lower right. The
`A`-smoothing merges the regions swept by the overpass when it turns counterclockwise, on the left
and on the right. So it joins the two upper ends and the two lower ends of the crossing, and the
other smoothing joins the two left ends and the two right ends. For `R` the old ends `b, c` are on
the left and the new ones on the right. For `L` the old ends `d, c` are above the new ones. -/
def Arcs.smooth (A : Bool) : Letter → Arcs → Arcs × ℕ
  | R, x => if A then (x, 0) else (adbc, if x = adbc then 1 else 0)
  | L, x => if A then (abcd, if x = abcd then 1 else 0) else (x, 0)

/-- The arcs left by the first crossing. The last one leaves the same arcs outside the disc. -/
def Arcs.outer (A : Bool) : Arcs := if A then abcd else adbc

/-- The circles closed by the twists of a word and by the last crossing. -/
def Arcs.circles (A : Bool) : Arcs → Word → ℕ
  | x, [] => if x = outer A then 2 else 1
  | x, l :: w => (x.smooth A l).2 + (x.smooth A l).1.circles A w

/-- `B`, the number of circles after every crossing receives its `A`-smoothing. In a reduced
alternating diagram these circles bound the black faces. -/
def blackFaces (w : Word) : ℕ := (Arcs.outer true).circles true w

/-- `W`, the number of circles after every crossing receives the other smoothing. In a reduced
alternating diagram these circles bound the white faces. -/
def whiteFaces (w : Word) : ℕ := (Arcs.outer false).circles false w

/-- Lemma 3 for the black faces. -/
theorem blackFaces_eq (w : Word) : blackFaces w = 2 + w.count L := by
  rw [blackFaces]
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp_all [Arcs.circles, Arcs.smooth, Arcs.outer]; omega

/-- Lemma 3 for the white faces. -/
theorem whiteFaces_eq (w : Word) : whiteFaces w = 2 + w.count R := by
  rw [whiteFaces]
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp_all [Arcs.circles, Arcs.smooth, Arcs.outer]; omega

/-! ### The signature -/

/-- The number of positive crossings. -/
def positive (w : Word) (s : Bool) : ℤ := (crossings w s).countP fun x => 0 < x.sign

/-- `σ`, the signature, by Traczyk's formula `s_A - c_+ - 1` for a reduced alternating diagram.
It is `-2` for the right-handed trefoil, the word `R` with `s` false. The other value of `s` does
not orient this knot. -/
def signature (w : Word) (s : Bool) : ℤ := blackFaces w - positive w s - 1

/-- `ξ`, the signature averaged over the two relative orientations. The sum is even for two
components, by `two_mul_average`. -/
def average (w : Word) : ℤ := (signature w true + signature w false) / 2

/-- `D`, the number of letters `R` minus the number of letters `L`. -/
def imbalance (w : Word) : ℤ := w.count R - w.count L

/-- `W - B = D`, by Lemma 3. -/
theorem faces_eq (w : Word) : (whiteFaces w : ℤ) - blackFaces w = imbalance w := by
  rw [whiteFaces_eq, blackFaces_eq, imbalance]; push_cast; ring

/-! ### The three positions of the marked end -/

/-- The port of the marked end, which starts at `c`. -/
inductive Pos
  | b
  | c
  | d
  deriving DecidableEq, Repr

instance : Fintype Pos := ⟨{.b, .c, .d}, fun x => by cases x <;> simp⟩

/-- A position of the marked end together with a relative orientation. -/
abbrev St := Pos × Bool

/-- The disc with a given position and relative orientation. -/
def St.disc : St → Disc
  | (.c, s) => ⟨⟨true, true⟩, ⟨false, s⟩, ⟨true, false⟩, ⟨false, !s⟩⟩
  | (.b, s) => ⟨⟨true, true⟩, ⟨true, false⟩, ⟨false, s⟩, ⟨false, !s⟩⟩
  | (.d, s) => ⟨⟨true, true⟩, ⟨false, s⟩, ⟨false, !s⟩, ⟨true, false⟩⟩

/-- The action of a letter on the six states. -/
def next : Letter → St → St
  | R, (.b, s) => (.c, s)
  | R, (.c, s) => (.b, s)
  | R, (.d, s) => (.d, !s)
  | L, (.b, s) => (.b, !s)
  | L, (.c, s) => (.d, s)
  | L, (.d, s) => (.c, s)

/-- The state after a word. -/
def final : Word → St → St
  | [], x => x
  | l :: w, x => final w (next l x)

/-- The value of a relative orientation. -/
def sgn (s : Bool) : ℤ := if s then 1 else -1

/-- The self-crossing contribution of a letter. -/
def dM : Letter → St → ℤ
  | R, (.d, _) => -1
  | L, (.b, _) => 1
  | _, _ => 0

/-- The contribution of a letter to twice the linking number. -/
def dT : Letter → St → ℤ
  | R, (.d, _) => 0
  | L, (.b, _) => 0
  | _, (_, s) => -sgn s

/-- The contribution of a letter to `D`. -/
def dD : Letter → ℤ
  | R => 1
  | L => -1

/-- Contributions along a word. -/
def total (f : Letter → St → ℤ) : Word → St → ℤ
  | [], _ => 0
  | l :: w, x => f l x + total f w (next l x)

theorem next_disc (l : Letter) (x : St) : x.disc.twist l = (next l x).disc := by
  revert l x; decide

theorem run_disc (w : Word) (x : St) : x.disc.run w = (final w x).disc := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih => rw [Disc.run, next_disc, ih, final]

theorem start_eq (s : Bool) : start s = St.disc (.c, s) := rfl

theorem next_next (l : Letter) (x : St) : next l (next l x) = x := by
  revert l x; decide

theorem next_fst (l : Letter) (x y : St) (h : x.1 = y.1) : (next l x).1 = (next l y).1 := by
  revert l x y; decide

theorem final_fst (w : Word) (x y : St) (h : x.1 = y.1) : (final w x).1 = (final w y).1 := by
  induction w generalizing x y with
  | nil => exact h
  | cons l w ih => exact ih _ _ (next_fst l x y h)

theorem twoComponents_iff (w : Word) (s : Bool) :
    TwoComponents w ↔ (final w (.c, s)).1 = .c := by
  rw [final_fst w (.c, s) (.c, true) rfl, TwoComponents, start_eq, run_disc]
  generalize final w (.c, true) = x
  revert x; decide

/-- In a closed diagram with two components, opposite ports have opposite directions, so the
orientations of the strands fit together. -/
theorem closure_oriented (w : Word) (s : Bool) (h : TwoComponents w) :
    ((start s).run w).c.val = -((start s).run w).a.val ∧
    ((start s).run w).d.val = -((start s).run w).b.val := by
  rw [twoComponents_iff w s] at h
  rw [start_eq, run_disc]
  generalize final w (.c, s) = x at h
  revert x; decide

theorem total_count (w : Word) (x : St) : total (fun l _ => dD l) w x = imbalance w := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [total, ih]
    cases l <;> simp [imbalance, dD] <;> ring

theorem self_twists (w : Word) (x : St) :
    (((x.disc.twists w).filter fun y => y.self).map Crossing.sign).sum = total dM w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have h : (([x.disc.crossing l].filter fun y => y.self).map Crossing.sign).sum = dM l x := by
      revert l x; decide
    rw [Disc.twists, total, ← ih, ← h, next_disc, ← List.singleton_append, List.filter_append,
      List.map_append, List.sum_append]

theorem mixed_twists (w : Word) (x : St) :
    (((x.disc.twists w).filter fun y => !y.self).map Crossing.sign).sum = total dT w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have h : (([x.disc.crossing l].filter fun y => !y.self).map Crossing.sign).sum = dT l x := by
      revert l x; decide
    rw [Disc.twists, total, ← ih, ← h, next_disc, ← List.singleton_append, List.filter_append,
      List.map_append, List.sum_append]

theorem crossings_eq (w : Word) (s : Bool) :
    crossings w s = [⟨-sgn s, false⟩] ++ (St.disc (.c, s)).twists w ++
      [(final w (.c, s)).disc.outer] := by
  rw [crossings, start_eq, run_disc]
  cases s <;> rfl

theorem outer_of_c (x : St) (h : x.1 = .c) : x.disc.outer = ⟨-sgn x.2, false⟩ := by
  revert x; decide

theorem selfSum_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    selfSum w s = total dM w (.c, s) := by
  rw [twoComponents_iff w s] at h
  rw [selfSum, crossings_eq, outer_of_c _ h]
  simp [List.filter_append, self_twists]

theorem mixedSum_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    mixedSum w s = -sgn s + total dT w (.c, s) - sgn (final w (.c, s)).2 := by
  rw [twoComponents_iff w s] at h
  rw [mixedSum, crossings_eq, outer_of_c _ h]
  simp [List.filter_append, mixed_twists]
  ring

/-- `M` does not depend on the position of the second strand's arrow. -/
theorem total_dM_flip (w : Word) (p : Pos) (s t : Bool) :
    total dM w (p, s) = total dM w (p, t) := by
  have key : ∀ (w : Word) (x y : St), x.1 = y.1 → total dM w x = total dM w y := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons l w ih =>
      intro x y h
      have h1 : dM l x = dM l y := by revert l x y; decide
      rw [total, total, h1, ih _ _ (next_fst l x y h)]
  exact key w _ _ rfl

theorem selfSum_flip (w : Word) (h : TwoComponents w) (s t : Bool) : selfSum w s = selfSum w t := by
  rw [selfSum_eq w s h, selfSum_eq w t h, total_dM_flip]

/-- Changing the relative orientation negates the linking contributions. -/
theorem total_dT_flip (w : Word) (p : Pos) (s : Bool) :
    total dT w (p, !s) = -total dT w (p, s) ∧
      final w (p, !s) = ((final w (p, s)).1, !(final w (p, s)).2) := by
  induction w generalizing p s with
  | nil => exact ⟨rfl, rfl⟩
  | cons l w ih =>
    have h1 : dT l (p, !s) = -dT l (p, s) := by revert l p s; decide
    have h2 : next l (p, !s) = ((next l (p, s)).1, !(next l (p, s)).2) := by
      revert l p s; decide
    have h3 := ih (next l (p, s)).1 (next l (p, s)).2
    refine ⟨?_, ?_⟩
    · rw [total, total, h1, h2, h3.1]; ring
    · rw [final, final, h2, h3.2]

theorem mixedSum_flip (w : Word) (h : TwoComponents w) (s : Bool) :
    mixedSum w (!s) = -mixedSum w s := by
  rw [mixedSum_eq w _ h, mixedSum_eq w _ h, (total_dT_flip w .c s).1, (total_dT_flip w .c s).2]
  cases s <;> cases (final w (.c, _)).2 <;> simp [sgn] <;> ring

/-! ### Parity and the signature -/

theorem sign_cases (w : Word) (x : St) : ∀ y ∈ x.disc.twists w, y.sign = 1 ∨ y.sign = -1 := by
  induction w generalizing x with
  | nil => simp [Disc.twists]
  | cons l w ih =>
    intro y hy
    rw [Disc.twists, List.mem_cons, next_disc] at hy
    rcases hy with rfl | hy
    · revert l x; decide
    · exact ih _ y hy

theorem crossings_sign (w : Word) (s : Bool) : ∀ y ∈ crossings w s, y.sign = 1 ∨ y.sign = -1 := by
  intro y hy
  rw [crossings_eq, List.mem_append, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · rw [List.mem_singleton] at hy; subst hy; cases s <;> simp [sgn]
  · exact sign_cases w _ y hy
  · rw [List.mem_singleton] at hy; subst hy
    generalize final w (.c, s) = x
    revert x; decide

theorem length_twists (P : Disc) (w : Word) : (P.twists w).length = w.length := by
  induction w generalizing P with
  | nil => rfl
  | cons l w ih => simp [Disc.twists, ih]

/-- The diagram of a word of length `n` has `n + 2` crossings. -/
theorem length_crossings (w : Word) (s : Bool) : (crossings w s).length = w.length + 2 := by
  simp [crossings, length_twists]

theorem sum_signs (l : List Crossing) (h : ∀ y ∈ l, y.sign = 1 ∨ y.sign = -1) :
    (l.map Crossing.sign).sum = 2 * (l.countP fun x => 0 < x.sign) - l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases h y List.mem_cons_self with hy | hy <;>
      simp [hy, this] <;> ring

theorem sum_split (l : List Crossing) :
    ((l.filter fun x => x.self).map Crossing.sign).sum +
      ((l.filter fun x => !x.self).map Crossing.sign).sum = (l.map Crossing.sign).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => cases hy : y.self <;> simp [hy] <;> linarith

/-- The writhe, the sum of all signs, is `M` plus the mixed sum. -/
theorem writhe_sum (w : Word) (s : Bool) :
    ((crossings w s).map Crossing.sign).sum = selfSum w s + mixedSum w s :=
  (sum_split _).symm

/-- The writhe is `M` plus the mixed sum, and it determines the number of positive crossings. -/
theorem writhe_eq (w : Word) (s : Bool) :
    selfSum w s + mixedSum w s = 2 * positive w s - (w.length + 2) := by
  rw [selfSum, mixedSum, sum_split, sum_signs _ (crossings_sign w s), length_crossings, positive]
  push_cast; ring

theorem count_length (w : Word) : (w.count R : ℤ) + w.count L = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp <;> linarith

/-- Twice the signature, as in the proof of Lemma 5. -/
theorem two_mul_signature (w : Word) (s : Bool) :
    2 * signature w s = -(selfSum w s + imbalance w) - mixedSum w s := by
  have := writhe_eq w s
  have := count_length w
  rw [signature, blackFaces_eq, imbalance]; push_cast
  linarith

/-- A potential for `2λ + M + D` modulo 4 along the walk. -/
def potential : St → ℤ
  | (.b, _) => 0
  | (.c, s) => 1 - sgn s
  | (.d, _) => 2

theorem parity_walk (w : Word) (x : St) :
    (total dT w x + total dM w x + total (fun l _ => dD l) w x
      - (potential (final w x) - potential x)) % 4 = 0 := by
  induction w generalizing x with
  | nil => simp [total, final]
  | cons l w ih =>
    have h1 := ih (next l x)
    have h2 : (dT l x + dM l x + dD l - (potential (next l x) - potential x)) % 4 = 0 := by
      clear h1 ih
      revert l x; decide
    rw [total, total, total, final]
    omega

theorem mod_four (w : Word) (s : Bool) (h : TwoComponents w) :
    (mixedSum w s + selfSum w s + imbalance w) % 4 = 2 := by
  have h1 := parity_walk w (.c, s)
  rw [mixedSum_eq w s h, selfSum_eq w s h, ← total_count w (.c, s)]
  rw [twoComponents_iff w s] at h
  have h2 : potential (final w (.c, s)) = 1 - sgn (final w (.c, s)).2 := by
    generalize final w (.c, s) = x at h
    revert x; decide
  have h3 : ∀ t, sgn t = 1 ∨ sgn t = -1 := by decide
  rw [h2, potential] at h1
  rcases h3 s with h4 | h4 <;> rcases h3 (final w (.c, s)).2 with h5 | h5 <;>
    rw [h4, h5] at h1 ⊢ <;> omega

theorem parity_mixed (w : Word) (x : St) :
    (total dT w x + (if x.1 = .c then 0 else 1)
      + (if (final w x).1 = .c then 0 else 1)) % 2 = 0 := by
  induction w generalizing x with
  | nil => rw [total, final]; split_ifs <;> rfl
  | cons l w ih =>
    have h1 := ih (next l x)
    have h2 : (dT l x + (if x.1 = .c then 0 else 1) + (if (next l x).1 = .c then 0 else 1)) % 2
        = 0 := by
      clear h1 ih
      revert l x; decide
    rw [total, final]
    omega

theorem even_mixedSum (w : Word) (s : Bool) (h : TwoComponents w) : mixedSum w s % 2 = 0 := by
  have h1 := parity_mixed w (.c, s)
  have h3 : ∀ t, sgn t = 1 ∨ sgn t = -1 := by decide
  rw [mixedSum_eq w s h]
  rw [twoComponents_iff w s] at h
  rw [if_pos h, if_pos rfl] at h1
  rcases h3 s with h4 | h4 <;> rcases h3 (final w (.c, s)).2 with h5 | h5 <;> rw [h4, h5] <;>
    omega

/-- The mixed crossings give twice an integer. -/
theorem two_mul_linking (w : Word) (s : Bool) (h : TwoComponents w) :
    2 * linking w s = mixedSum w s := by
  have := even_mixedSum w s h
  rw [linking]; omega

theorem linking_flip (w : Word) (h : TwoComponents w) (s : Bool) :
    linking w (!s) = -linking w s := by
  have h1 := two_mul_linking w s h
  have h2 := two_mul_linking w (!s) h
  rw [mixedSum_flip w h] at h2
  omega

/-- `2ξ = -(M + D)`, the statement of Lemma 5. -/
theorem two_mul_average (w : Word) (s : Bool) (h : TwoComponents w) :
    2 * average w = -(selfSum w s + imbalance w) := by
  have h1 := two_mul_signature w true
  have h2 := two_mul_signature w false
  have h3 := mixedSum_flip w h true
  have h4 := selfSum_flip w h false true
  have h5 := selfSum_flip w h s true
  have h6 := mod_four w true h
  have h7 := even_mixedSum w true h
  rw [Bool.not_true] at h3
  rw [average]
  omega

/-- `σ = ξ - λ`. In particular `σ + λ` is the average of the two signatures. -/
theorem signature_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    signature w s = average w - linking w s := by
  have h1 := two_mul_signature w s
  have h2 := two_mul_average w s h
  have h3 := two_mul_linking w s h
  omega

/-- The two congruences (1). -/
theorem linking_parity (w : Word) (s : Bool) (h : TwoComponents w) :
    linking w s ≡ average w + 1 [ZMOD 2] := by
  have h1 := mod_four w s h
  have h2 := two_mul_average w s h
  have h3 := two_mul_linking w s h
  rw [Int.ModEq]; omega

theorem selfSum_parity (w : Word) (s : Bool) (h : TwoComponents w) :
    selfSum w s ≡ w.length [ZMOD 2] := by
  have h1 := writhe_eq w s
  have h2 := even_mixedSum w s h
  rw [Int.ModEq]; omega

end Writhe
