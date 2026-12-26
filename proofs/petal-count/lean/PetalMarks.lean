/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof.
-/
import PetalCyclic
import PetalCount
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Sort

/-! # Marked position edges for the cyclic deletion recurrence -/

namespace PetalMarks

open Finset PetalCyclic

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Either orientation of an edge in a cyclic order. -/
def Adjacent (x y : Fin N) : Prop := y = x + 1 ∨ x = y + 1

private theorem val_next (h : 3 ≤ N) (i : Fin N) :
    (i+1).val = if i.val+1 < N then i.val+1 else 0 := by
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

private theorem next_ne (h : 3 ≤ N) (i : Fin N) : i+1 ≠ i := by
  have := val_next h i
  split at this <;> omega

/-- A two-edge walk in a fixed direction cannot return to its start. -/
theorem twice_ne (h : 3 ≤ N) (i : Fin N) : i+1+1 ≠ i := by
  have h1 := val_next h i
  have h2 := val_next h (i+1)
  split_ifs at h1 h2 <;> omega

private theorem arc_empty (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) {a b : Fin N} (hab : a ≠ b) :
    (∀ u ∈ cut univ a b, ¬turn (w a).val (w u).val (w b).val) ↔ w b = w a + 1 := by
  have hv := val_next h (w a)
  constructor
  · intro he
    by_contra hne
    obtain ⟨u, hu⟩ := w.surjective (w a + 1)
    have hua := (show u ≠ a from fun e => next_ne h (w a) (hu.symm.trans (congrArg w e)))
    have hub : u ≠ b := fun e => hne ((congrArg w e.symm).trans hu)
    apply he u (mem_cut.mpr ⟨mem_univ _, hua, hub⟩)
    have := w.injective.ne hab
    rw [hu]
    unfold turn
    split at hv <;> omega
  · intro e u _ ht
    rw [e] at ht
    unfold turn at ht
    split at hv <;> omega

private theorem neighbour_edges (h : 3 ≤ N) (w : Equiv.Perm (Fin N))
    {a b : Fin N} (hab : a ≠ b) :
    Neighbours (fun i => (w i).val) univ a b ↔ Adjacent (w a) (w b) := by
  have hi : Function.Injective (fun i => (w i).val) := Fin.val_injective.comp w.injective
  rw [neighbours_iff hi univ hab, Adjacent,
    ← arc_empty h w hab, ← arc_empty h w hab.symm, cut_comm univ b a]

theorem legal_edges (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) (a b : Fin N) :
    Legal (ranks w) univ a b ↔ Adjacent a b ∧ Adjacent (w a) (w b) := by
  constructor
  · intro he
    exact ⟨(neighbour_edges h (Equiv.refl _) he.2.2.1).mp (he.2.2.2 false),
      (neighbour_edges h w he.2.2.1).mp (he.2.2.2 true)⟩
  · rintro ⟨hp, hv⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hp.elim (fun e => next_ne h a e.symm) (fun e => next_ne h a e.symm)
    refine ⟨mem_univ _, mem_univ _, hab, ?_⟩
    rintro (_ | _)
    · exact (neighbour_edges h (Equiv.refl _) hab).mpr hp
    · exact (neighbour_edges h w hab).mpr hv

/-- Mark the edge beginning at i in position order. Its other endpoint is i+1. -/
def available (w : Equiv.Perm (Fin N)) : Finset (Fin N) := by
  classical
  exact univ.filter fun i => Legal (ranks w) univ i (i+1)

theorem mem_available {w : Equiv.Perm (Fin N)} {i : Fin N} :
    i ∈ available w ↔ Legal (ranks w) univ i (i+1) := by
  classical
  simp [available]

theorem available_iff (h : 3 ≤ N) {w : Equiv.Perm (Fin N)} {i : Fin N} :
    i ∈ available w ↔ Adjacent (w i) (w (i+1)) := by
  rw [mem_available, legal_edges h, and_iff_right (.inl rfl)]

theorem nonempty (h : 3 ≤ N) {w : Equiv.Perm (Fin N)} (hw : Cancellable w) :
    (available w).Nonempty := by
  unfold Cancellable at hw
  rw [show N / 2 = (N/2-1)+1 by omega, Wins] at hw
  obtain ⟨a, b, hab, _⟩ := hw
  rcases ((legal_edges h w a b).mp hab).1 with rfl | rfl
  · exact ⟨a, mem_available.mpr hab⟩
  · exact ⟨b, mem_available.mpr (legal_symm hab)⟩

private theorem walk_induction (h : 3 ≤ N) (p : Fin N → Prop) (z : p 0)
    (step : ∀ i, p i → p (i+1)) (i : Fin N) : p i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact z
  | succ m ih =>
    let j : Fin N := ⟨m, by omega⟩
    have e : j+1 = ⟨m+1, hm⟩ := by
      ext
      rw [val_next h, ite_eq_left hm]
    rw [← e]
    exact step j (ih _)

/-- Consecutive marked edges must have the same height increment.
A reversal would repeat a height two positions later. -/
theorem same_step (h : 3 ≤ N) {w : Equiv.Perm (Fin N)} {i : Fin N}
    (hi : i ∈ available w) (hj : i+1 ∈ available w) :
    w (i+1+1) - w (i+1) = w (i+1) - w i := by
  have hne := w.injective.ne (twice_ne h i)
  rcases (available_iff h).mp hi with ha | ha <;>
    rcases (available_iff h).mp hj with hb | hb
  · rw [hb, ha]
    abel
  · exact (hne (add_right_cancel (hb.symm.trans ha))).elim
  · exact (hne (hb.trans ha.symm)).elim
  · rw [ha, hb]
    abel

theorem steps_constant (h : 3 ≤ N) {w : Equiv.Perm (Fin N)} (hw : available w = univ)
    (i : Fin N) : w (i+1) - w i = w 1 - w 0 := by
  refine walk_induction h (fun j => w (j+1) - w j = w 1 - w 0) (by simp) ?_ i
  exact fun j ih => (same_step h (w := w) (i := j) (by simp [hw]) (by simp [hw])).trans ih

/-- Two orientations and N vertical offsets. -/
def shift (x : Bool × Fin N) : Equiv.Perm (Fin N) :=
  (if x.1 then Equiv.refl _ else Equiv.neg _).trans (Equiv.addRight x.2)

@[simp] theorem shift_forward (a i : Fin N) : shift (true, a) i = i+a := rfl

@[simp] theorem shift_backward (a i : Fin N) : shift (false, a) i = -i+a := rfl

theorem shift_injective (h : 3 ≤ N) :
    Function.Injective (shift (N := N)) := by
  rintro ⟨b, x⟩ ⟨c, y⟩ e
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  have hne : (1:Fin N) ≠ -1 := by
    intro he
    apply twice_ne h 0
    rw [zero_add]
    nth_rw 1 [he]
    exact neg_add_cancel _
  clear e
  have : x = y := by cases b <;> cases c <;> simpa using h₀
  subst y
  cases b <;> cases c
  · rfl
  · exact (hne (add_right_cancel h₁.symm)).elim
  · exact (hne (add_right_cancel h₁)).elim
  · rfl

theorem full_iff_shift (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) :
    available w = univ ↔ ∃ x, shift x = w := by
  constructor
  · intro hw
    have hs := steps_constant h hw
    have hi : Adjacent (w 0) (w 1) :=
      by simpa using (available_iff h (w := w) (i := 0)).mp (by simp [hw])
    rcases hi with he | he
    · refine ⟨(true, w 0), ?_⟩
      apply Equiv.ext
      intro i
      rw [shift_forward]
      refine walk_induction h (fun j => j+w 0 = w j) (by simp) ?_ i
      intro j hj
      have hj' := hs j
      rw [he, add_sub_cancel_left] at hj'
      rw [show w (j+1) = 1 + w j from sub_eq_iff_eq_add.mp hj', ← hj]
      abel
    · refine ⟨(false, w 0), ?_⟩
      apply Equiv.ext
      intro i
      rw [shift_backward]
      refine walk_induction h (fun j => -j+w 0 = w j) (by simp) ?_ i
      intro j hj
      have hj' := hs j
      rw [show w 1 - w 0 = -1 by rw [he]; abel] at hj'
      rw [show w (j+1) = -1 + w j from sub_eq_iff_eq_add.mp hj', ← hj]
      abel
  · rintro ⟨⟨b,a⟩,rfl⟩
    apply eq_univ_of_forall
    intro i
    rw [available_iff h]
    cases b
    · exact .inr (by simp only [shift_backward]; abel)
    · exact .inl (by simp only [shift_forward]; abel)

private theorem wins_tail (h : 3 ≤ N) {w : Equiv.Perm (Fin N)} (hw : available w = univ)
    (s m : ℕ) (hs : s + 2*m + 1 = N) :
    Wins (ranks w) (univ.filter fun i => s ≤ i.val) m := by
  induction m generalizing s with
  | zero =>
    have he : (univ.filter fun i : Fin N => s ≤ i.val) = {⟨s, by omega⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    rw [he, Wins, card_singleton]
  | succ m ih =>
    let i : Fin N := ⟨s, by omega⟩
    have hi : i.val = s := rfl
    have hj : (i+1).val = s+1 := by rw [val_next h, hi, ite_eq_left (by omega)]
    have he : cut (univ.filter fun x => s ≤ x.val) i (i+1) =
        univ.filter fun x => s+2 ≤ x.val := by
      ext x
      simp only [mem_cut, mem_filter, mem_univ, true_and]
      omega
    have hk := mem_available.mp (show i ∈ available w by simp [hw])
    rw [Wins]
    refine ⟨i, i+1, legal_restrict hk (subset_univ _) ?_ ?_, ?_⟩
    · simp [hi]
    · simp [hj]
    · rw [he]
      exact ih _ (by omega)

theorem cancellable_of_full (h : 3 ≤ N) (ho : Odd N)
    {w : Equiv.Perm (Fin N)} (hw : available w = univ) : Cancellable w := by
  obtain ⟨m, hm⟩ := ho
  simpa [Cancellable] using wins_tail h hw 0 (N/2) (by omega)

/-- All labelled permutations that reduce to a single entry. -/
def winners (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact univ.filter Cancellable

theorem mem_winners {m : ℕ} {w : Equiv.Perm (Fin m)} :
    w ∈ winners m ↔ Cancellable w := by
  classical
  simp [winners]

theorem full_count (h : 3 ≤ N) (ho : Odd N) :
    #{w ∈ winners N | available w = univ} = 2*N := by
  have he : {w ∈ winners N | available w = univ} = univ.image (shift (N := N)) := by
    ext w
    simp only [mem_filter, mem_winners, mem_image, mem_univ, true_and]
    rw [← full_iff_shift h]
    exact and_iff_right_of_imp (cancellable_of_full h ho)
  rw [he, card_image_of_injective _ (shift_injective h)]
  simp

/-- Number of pairs of a successful permutation and a k-element subset
of its available position edges. -/
def marked (m : ℕ) [NeZero m] (k : ℕ) : ℕ :=
  ∑ w ∈ winners m, (available w).card.choose k

theorem marked_zero (N : ℕ) [NeZero N] : marked N 0 = F N := by
  simp only [marked, Nat.choose_zero_right, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  rfl

theorem marked_all (h : 3 ≤ N) (ho : Odd N) : marked N N = 2*N := by
  rw [← full_count h ho, card_filter, marked]
  refine sum_congr rfl fun w _ => ?_
  split
  · rename_i hw
    simp [hw]
  · rename_i hw
    apply Nat.choose_eq_zero_of_lt
    have hi := card_lt_card (ssubset_univ_iff.mpr hw)
    simpa using hi

omit [NeZero N] in
private theorem powerset_vanish {s : Finset (Fin N)} (hs : s.Nonempty) :
    ∑ k ∈ range (N+1), (-1:ℤ)^k * (s.card.choose k : ℤ) = 0 := by
  have hm : s.card ≤ N := by simpa using card_le_univ s
  have ht := sum_powerset_neg_one_pow_card_of_nonempty hs
  rw [sum_powerset_apply_card (fun n => (-1:ℤ)^n)] at ht
  simp only [nsmul_eq_mul'] at ht
  refine Eq.trans (sum_subset (range_mono (Nat.succ_le_succ hm)) ?_).symm ht
  intro k hk hnk
  rw [mem_range] at hnk
  simp [Nat.choose_eq_zero_of_lt (show s.card < k by omega)]

theorem alternating_sum (h : 3 ≤ N) :
    ∑ k ∈ range (N+1), (-1:ℤ)^k * (marked N k : ℤ) = 0 := by
  simp only [marked, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun w hw => powerset_vanish (nonempty h (mem_winners.mp hw)))

/-- The signed sum over proper subsets, indexed by the number of blocks t.
The last summand is exactly F N. -/
theorem proper_sum (h : 3 ≤ N) (ho : Odd N) :
    (2:ℤ) * N = ∑ j ∈ range N, (-1:ℤ)^(N-(j+1)) * (marked N (N-(j+1)) : ℤ) := by
  have hs := alternating_sum h
  rw [sum_range_succ, marked_all h ho, ho.neg_one_pow, Nat.cast_mul, Nat.cast_ofNat] at hs
  rw [← sum_range_reflect (fun j => (-1:ℤ)^(N-(j+1)) * (marked N (N-(j+1)) : ℤ))]
  rw [neg_one_mul, ← sub_eq_add_neg] at hs
  refine (eq_of_sub_eq_zero hs).symm.trans (sum_congr rfl (fun j hj => ?_))
  rw [mem_range] at hj
  rw [show N-(N-1-j+1) = j by omega]

/-- Starting vertices of pairwise disjoint directed edges. -/
def Separated (A : Finset (Fin N)) : Prop := ∀ i ∈ A, i+1 ∉ A

/-- Positions left when the edges starting in A have been deleted. -/
def residue (A : Finset (Fin N)) : Finset (Fin N) := univ \ (A ∪ A.image (· + 1))

theorem card_residue {A : Finset (Fin N)} (ha : Separated A) :
    #(residue A) + 2 * A.card = N := by
  have hd : Disjoint A (A.image (· + 1)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨a, ha', rfl⟩ := mem_image.mp h
    exact ha a ha' hx
  have hi : Function.Injective (fun i : Fin N => i+1) := fun _ _ he => add_right_cancel he
  have hc := card_sdiff_add_card_eq_card (subset_univ (A ∪ A.image (· + 1)))
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi, card_univ, Fintype.card_fin,
    ← two_mul] at hc
  exact hc

private theorem paired_choice {w : Equiv.Perm (Fin N)} {A : Finset (Fin N)}
    (ha : Separated A) (hw : A ⊆ available w) (m : ℕ) :
    Wins (ranks w) univ (m + A.card) ↔ Wins (ranks w) (residue A) m := by
  induction A using Finset.induction_on generalizing m with
  | empty => simp [residue]
  | @insert i A hi ih =>
    have hk : Separated A :=
      fun j hj hj' => ha j (mem_insert_of_mem hj) (mem_insert_of_mem hj')
    have hk' := ih hk ((subset_insert i A).trans hw) (m+1)
    have he := mem_available.mp (hw (mem_insert_self i A))
    have hsub : i ∈ residue A := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun e => ?_⟩
      rcases mem_union.mp e with e | e
      · exact hi e
      obtain ⟨a, h, rfl⟩ := mem_image.mp e
      exact ha _ (mem_insert_of_mem h) (mem_insert_self _ _)
    have hsub' : i+1 ∈ residue A := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun e => ?_⟩
      rcases mem_union.mp e with e | e
      · exact ha i (mem_insert_self _ _) (mem_insert_of_mem e)
      obtain ⟨a, h, he'⟩ := mem_image.mp e
      exact hi ((add_right_cancel he') ▸ h)
    have hr : residue (insert i A) = cut (residue A) i (i+1) := by
      ext x
      simp only [residue, mem_cut, mem_sdiff, mem_univ, true_and, mem_union, image_insert,
        mem_insert]
      tauto
    rw [hr, card_insert_of_notMem hi, show m + (A.card + 1) = m + 1 + A.card by omega, hk']
    exact first_choice (legal_restrict he (subset_univ _) hsub hsub')

/-- In particular, take alternate edges along each proper marked path.
Remaining entries are tested with the two original cyclic orders restricted. -/
theorem contract {w : Equiv.Perm (Fin N)} {A : Finset (Fin N)}
    (ha : Separated A) (hw : A ⊆ available w) :
    Cancellable w ↔ Wins (ranks w) (residue A) ((residue A).card / 2) := by
  have hc := card_residue ha
  unfold Cancellable
  rw [show N/2 = (residue A).card/2 + A.card by omega]
  exact paired_choice ha hw _

section Rerank

variable {s m k : ℕ} {e : Fin s ↪ Fin m} {R : Bool → Fin s → ℕ} {P : Bool → Fin m → ℕ}
  {S : Finset (Fin s)}

/-- Forgetting the unused ranks does not change whether the word reduces. -/
theorem reflect_wins (he : Preserves R P e S) (hw : Wins P (S.map e) k) :
    Wins R S k := by
  induction k generalizing S with
  | zero => simpa only [Wins, card_map] using hw
  | succ k ih =>
    rw [Wins] at hw ⊢
    obtain ⟨u, v, ⟨hu, hv, huv, hn⟩, h⟩ := hw
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    rw [← map_cut] at h
    have sub := cut_subset S x y
    refine ⟨x, y, ⟨hx, hy, fun hxy => huv (congrArg e hxy), ?_⟩,
      ih (fun i a ha b hb c hc => he i a (sub ha) b (sub hb) c (sub hc)) h⟩
    intro i a ha b hb
    rw [he i x hx a (sub ha) b (sub hb), he i y hy a (sub ha) b (sub hb)]
    apply hn i
    · rw [← map_cut, mem_map']
      exact ha
    · rw [← map_cut, mem_map']
      exact hb

theorem preserves_turn (f : Fin s ↪o Fin m) (a b c : Fin s) :
    turn a.val b.val c.val ↔ turn (f a).val (f b).val (f c).val := by
  simp only [turn, ← Fin.lt_def, f.lt_iff_lt]

/-- Match the increasing enumeration of surviving positions with the
increasing enumeration of their heights. -/
theorem rerank (w : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (hc : T.card = s) :
    ∃ v : Equiv.Perm (Fin s),
      (∀ i, w (T.orderEmbOfFin hc i) =
        (T.map w.toEmbedding).orderEmbOfFin (by simpa using hc) (v i)) ∧
      (Wins (ranks w) T (s/2) ↔ Cancellable v) := by
  let f := T.orderEmbOfFin hc
  let g := (T.map w.toEmbedding).orderEmbOfFin (show #(T.map w.toEmbedding) = s by
    simpa using hc)
  have hex (i : Fin s) : ∃ j, w (f i) = g j := by
    have hi : w (f i) ∈ T.map w.toEmbedding :=
      (mem_map' w.toEmbedding).mpr (T.orderEmbOfFin_mem hc i)
    have he : univ.map g.toEmbedding = T.map w.toEmbedding := map_orderEmbOfFin_univ _ _
    rw [← he] at hi
    obtain ⟨j, _, hj⟩ := mem_map.mp hi
    exact ⟨j, hj.symm⟩
  choose v hv using hex
  have hinj : Function.Injective v := by
    intro i j h
    apply f.injective
    apply w.injective
    rw [hv, hv, h]
  let u := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have he : Preserves (ranks u) (ranks w) f.toEmbedding univ := by
    intro i x _ y _ z _
    cases i
    · exact preserves_turn f x y z
    · change turn (v x).val (v y).val (v z).val ↔
        turn (w (f x)).val (w (f y)).val (w (f z)).val
      rw [hv, hv, hv]
      exact preserves_turn g _ _ _
  refine ⟨u, hv, ?_⟩
  have hm : univ.map f.toEmbedding = T := map_orderEmbOfFin_univ _ _
  rw [← hm, Cancellable]
  exact ⟨reflect_wins he, map_wins he⟩

end Rerank

theorem contraction_word {w : Equiv.Perm (Fin N)} {A : Finset (Fin N)}
    (ha : Separated A) (hw : A ⊆ available w) :
    ∃ v : Equiv.Perm (Fin (residue A).card),
      (∀ i, w ((residue A).orderEmbOfFin rfl i) =
        ((residue A).map w.toEmbedding).orderEmbOfFin (by simp) (v i)) ∧
      (Cancellable w ↔ Cancellable v) := by
  obtain ⟨v, hr, hv⟩ := rerank w (residue A) rfl
  exact ⟨v, hr, (contract ha hw).trans hv⟩

end

end PetalMarks

