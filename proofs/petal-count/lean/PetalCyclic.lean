/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Tauto

/-! # First-choice invariance for deletion in two cyclic orders

Keep the original labels of survivors. The two rank functions are indexed by a bit.
A point can distinguish two others by its location on a directed open arc.
Two distinct points are neighbours if no pair of remaining points separates them.
This test avoids choosing a cut or changing ranks during deletion.
-/

namespace PetalCyclic

open Finset

/-- The oriented open arc from x to z contains y. -/
def turn (x y z : ℕ) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

theorem rotate (a b c : ℕ) : turn a b c ↔ turn b c a := by
  unfold turn
  tauto

private theorem separation {a b u v : ℕ}
    (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (turn a u v ↔ turn b u v) ↔ (turn a u b ↔ turn a v b) := by
  unfold turn
  omega

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Remove a pair, retaining the ranks and names of all remaining entries. -/
def cut (S : Finset α) (a b : α) : Finset α := (S.erase a).erase b

theorem mem_cut {S : Finset α} {a b x : α} :
    x ∈ cut S a b ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
  simp only [cut, mem_erase]
  tauto

theorem cut_comm (S : Finset α) (a b : α) : cut S a b = cut S b a :=
  erase_right_comm

theorem cut_subset (S : Finset α) (a b : α) : cut S a b ⊆ S :=
  fun _ h => (mem_cut.mp h).1

theorem map_cut (e : α ↪ β) (S : Finset α) (a b : α) :
    (cut S a b).map e = cut (S.map e) (e a) (e b) := by
  simp only [cut, map_erase]

/-- No pair of survivors separates the two entries in rank order r. -/
def Neighbours (r : α → ℕ) (S : Finset α) (a b : α) : Prop :=
  ∀ u ∈ cut S a b, ∀ v ∈ cut S a b,
    turn (r a) (r u) (r v) ↔ turn (r b) (r u) (r v)

/-- With injective ranks this says that at least one of the two open arcs is empty. -/
theorem neighbours_iff {r : α → ℕ} (hr : Function.Injective r)
    (S : Finset α) {a b : α} (hne : a ≠ b) :
    Neighbours r S a b ↔
      (∀ u ∈ cut S a b, ¬turn (r a) (r u) (r b)) ∨
      (∀ u ∈ cut S a b, ¬turn (r b) (r u) (r a)) := by
  have rev (u) (hu : u ∈ cut S a b) :
      turn (r a) (r u) (r b) ↔ ¬turn (r b) (r u) (r a) := by
    obtain ⟨_, ha, hb⟩ := mem_cut.mp hu
    have h₁ := hr.ne ha
    have h₂ := hr.ne hb
    have h₃ := hr.ne hne
    unfold turn
    omega
  have sep (u) (hu : u ∈ cut S a b) (v) (hv : v ∈ cut S a b) :=
    separation (hr.ne (mem_cut.mp hu).2.2)
      (hr.ne (mem_cut.mp hv).2.1) (hr.ne (mem_cut.mp hv).2.2)
  constructor
  · intro h
    by_cases he : ∃ u ∈ cut S a b, turn (r a) (r u) (r b)
    · obtain ⟨u, hu, ht⟩ := he
      exact .inr fun v hv => (rev v hv).mp (((sep u hu v hv).mp (h u hu v hv)).mp ht)
    · exact .inl fun u hu ht => he ⟨u, hu, ht⟩
  · intro h u hu v hv
    apply (sep u hu v hv).mpr
    rcases h with h | h
    · exact iff_of_false (h u hu) (h v hv)
    · exact iff_of_true ((rev u hu).mpr (h u hu)) ((rev v hv).mpr (h v hv))

/-- Both position and height must be consecutive among the current entries. -/
def Legal (R : Bool → α → ℕ) (S : Finset α) (a b : α) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ i, Neighbours (R i) S a b

/-- A successful sequence of exactly n deletions ends at one entry. -/
def Wins (R : Bool → α → ℕ) (S : Finset α) : ℕ → Prop
  | 0 => S.card = 1
  | n + 1 => ∃ a b, Legal R S a b ∧ Wins R (cut S a b) n

variable {R : Bool → α → ℕ} {S T : Finset α} {a b c d : α} {n : ℕ}

theorem legal_symm (h : Legal R S a b) : Legal R S b a := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun i u hu v hv => ?_⟩
  rw [cut_comm] at hu hv
  exact (h.2.2.2 i u hu v hv).symm

theorem legal_restrict (h : Legal R S a b) (ht : T ⊆ S) (ha : a ∈ T) (hb : b ∈ T) :
    Legal R T a b := by
  have hs : cut T a b ⊆ cut S a b := by
    intro x hx
    exact mem_cut.mpr ⟨ht (mem_cut.mp hx).1, (mem_cut.mp hx).2⟩
  exact ⟨ha, hb, h.2.2.1, fun i u hu v hv => h.2.2.2 i u (hs hu) v (hs hv)⟩

/-- The induced orders remember exactly the comparisons of oriented triples. -/
def Preserves (R : Bool → α → ℕ) (P : Bool → β → ℕ) (e : α ↪ β) (S : Finset α) : Prop :=
  ∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    turn (R i x) (R i y) (R i z) ↔ turn (P i (e x)) (P i (e y)) (P i (e z))

variable {P : Bool → β → ℕ} {e : α ↪ β}

theorem map_legal (he : Preserves R P e S) (h : Legal R S a b) :
    Legal P (S.map e) (e a) (e b) := by
  obtain ⟨ha, hb, hn, h⟩ := h
  refine ⟨(mem_map' e).mpr ha, (mem_map' e).mpr hb, e.injective.ne hn, ?_⟩
  intro i u hu v hv
  rw [← map_cut] at hu hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
  have hs := cut_subset S a b
  rw [← he i a ha x (hs hx) y (hs hy), ← he i b hb x (hs hx) y (hs hy)]
  exact h i x hx y hy

theorem map_wins (he : Preserves R P e S) (h : Wins R S n) : Wins P (S.map e) n := by
  induction n generalizing S with
  | zero => simpa only [Wins, card_map] using h
  | succ n ih =>
    rw [Wins] at h ⊢
    obtain ⟨a, b, hab, hw⟩ := h
    refine ⟨e a, e b, map_legal he hab, ?_⟩
    rw [← map_cut]
    have hs := cut_subset S a b
    exact ih (fun i x hx y hy z hz => he i x (hs hx) y (hs hy) z (hs hz)) hw

private theorem replace_turn (r : α → ℕ) (b c : α) (X : Finset α)
    (hb : b ∉ X)
    (same : ∀ u ∈ X, u ≠ c → ∀ v ∈ X, v ≠ c → (turn (r c) (r u) (r v) ↔
      turn (r b) (r u) (r v))) (x : α) (hx : x ∈ X) (y : α) (hy : y ∈ X)
    (z : α) (hz : z ∈ X) :
    turn (r x) (r y) (r z) ↔
      turn (r (Equiv.swap b c x)) (r (Equiv.swap b c y)) (r (Equiv.swap b c z)) := by
  have fix (u) (hu : u ∈ X) (hn : u ≠ c) : Equiv.swap b c u = u :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ hu)) hn
  by_cases hxc : x = c
  · subst x
    by_cases hyc : y = c
    · subst y; unfold turn; omega
    by_cases hzc : z = c
    · subst z; unfold turn; omega
    rw [Equiv.swap_apply_right, fix y hy hyc, fix z hz hzc]
    exact same y hy hyc z hz hzc
  rw [fix x hx hxc]
  by_cases hyc : y = c
  · subst y
    by_cases hzc : z = c
    · subst z; unfold turn; omega
    rw [Equiv.swap_apply_right, fix z hz hzc, rotate (r x) (r c), rotate (r x) (r b)]
    exact same z hz hzc x hx hxc
  rw [fix y hy hyc]
  by_cases hzc : z = c
  · subst z
    rw [Equiv.swap_apply_right, ← rotate (r c) (r x), ← rotate (r b) (r x)]
    exact same x hx hxc y hy hyc
  rw [fix z hz hzc]

private theorem overlap_iso (h : Legal R S a b) (k : Legal R S a c) :
    Preserves R R (Equiv.swap b c).toEmbedding (cut S a b) := by
  intro i
  apply replace_turn (R i) b c (cut S a b)
  · exact fun hb => (mem_cut.mp hb).2.2 rfl
  · intro u hu huc v hv hvc
    have aux (x) (hx : x ∈ cut S a b) (hxc : x ≠ c) : x ∈ cut S a c :=
      mem_cut.mpr ⟨(mem_cut.mp hx).1, (mem_cut.mp hx).2.1, hxc⟩
    exact (k.2.2.2 i u (aux u hu huc) v (aux v hv hvc)).symm.trans (h.2.2.2 i u hu v hv)

private theorem swap_cut (h : Legal R S a b) (k : Legal R S a c) :
    (cut S a b).map (Equiv.swap b c).toEmbedding = cut S a c := by
  have fix (x : α) (hx : x ∈ S) : Equiv.swap b c x ∈ S := by
    by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_left]; exact k.2.1
    by_cases hxc : x = c
    · rw [hxc, Equiv.swap_apply_right]; exact h.2.1
    rwa [Equiv.swap_apply_of_ne_of_ne hxb hxc]
  have hs : S.map (Equiv.swap b c).toEmbedding = S := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fix y hy
    · intro hx
      exact ⟨_, fix x hx, Equiv.swap_apply_self b c x⟩
  rw [map_cut, hs]
  change cut S (Equiv.swap b c a) (Equiv.swap b c b) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.2.2.1 k.2.2.1]

theorem overlap (h : Legal R S a b) (k : Legal R S a c) (w : Wins R (cut S a b) n) :
    Wins R (cut S a c) n := by
  have hw := map_wins (overlap_iso h k) w
  rwa [swap_cut h k] at hw

theorem wins_size (hw : Wins R S n) : S.card = 2 * n + 1 := by
  induction n generalizing S with
  | zero => simpa only [Wins, Nat.mul_zero, Nat.zero_add] using hw
  | succ n ih =>
    rw [Wins] at hw
    obtain ⟨a, b, ⟨ha, hb, hn, _⟩, w⟩ := hw
    have hc := ih w
    rw [cut, card_erase_of_mem (mem_erase.mpr ⟨hn.symm, hb⟩), card_erase_of_mem ha] at hc
    omega

private theorem choose_first (hw : Wins R S (n + 1)) (k : Legal R S c d) :
    Wins R (cut S c d) n := by
  induction n using Nat.strong_induction_on generalizing S c d with
  | ind n ih =>
    rw [Wins] at hw
    obtain ⟨a, b, h, w⟩ := hw
    by_cases hac : a = c
    · subst c; exact overlap h k w
    by_cases had : a = d
    · subst d; rw [cut_comm]; exact overlap h (legal_symm k) w
    by_cases hbc : b = c
    · subst c; rw [cut_comm] at w; exact overlap (legal_symm h) k w
    by_cases hbd : b = d
    · subst d; rw [cut_comm] at w ⊢; exact overlap (legal_symm h) (legal_symm k) w
    have k' := legal_restrict k (cut_subset S a b)
      (mem_cut.mpr ⟨k.1, Ne.symm hac, Ne.symm hbc⟩) (mem_cut.mpr ⟨k.2.1, Ne.symm had, Ne.symm hbd⟩)
    cases n with
    | zero =>
      have hc : (cut S a b).card = 1 := wins_size w
      exact (k'.2.2.1 (card_le_one_iff.mp hc.le k'.1 k'.2.1)).elim
    | succ m =>
      have h' := legal_restrict h (cut_subset S c d)
        (mem_cut.mpr ⟨h.1, hac, had⟩) (mem_cut.mpr ⟨h.2.1, hbc, hbd⟩)
      have he : cut (cut S a b) c d = cut (cut S c d) a b := by
        ext x
        simp only [mem_cut]
        tauto
      have wt := ih m (Nat.lt_succ_self _) w k'
      rw [he] at wt
      rw [Wins]
      exact ⟨a, b, h', wt⟩

/-- Any legal first choice preserves the possibility of reducing to one entry. -/
theorem first_choice (k : Legal R S c d) :
    Wins R S (n + 1) ↔ Wins R (cut S c d) n := by
  refine ⟨fun hw => choose_first hw k, fun hw => ?_⟩
  rw [Wins]
  exact ⟨c, d, k, hw⟩

/-- The two orders on the positions of a permutation. False selects position. -/
def ranks {N : ℕ} (w : Equiv.Perm (Fin N)) (i : Bool) (x : Fin N) : ℕ :=
  if i then (w x).val else x.val

theorem ranks_injective {N : ℕ} (w : Equiv.Perm (Fin N)) (i : Bool) :
    Function.Injective (ranks w i) := by
  cases i
  · exact Fin.val_injective
  · exact Fin.val_injective.comp w.injective

/-- Reduction of the full permutation to one point. Even sizes cannot qualify. -/
def Cancellable {N : ℕ} (w : Equiv.Perm (Fin N)) : Prop :=
  Wins (ranks w) univ (N / 2)

/-- Number of labelled permutations that can be reduced to a single point. -/
noncomputable def F (N : ℕ) : ℕ := by
  classical
  exact #{w : Equiv.Perm (Fin N) | Cancellable w}

end PetalCyclic
