/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleSorted
import ShufflePad
import ShufflePairScale

/-! # Reading crossing coefficients after rearranging the lists -/

open Function Equiv CassonGauss
namespace ShuffleCS
noncomputable section

variable {n N : ℕ}

/-- A crossing table for each ordered pair of blocks and internal orders. -/
abbrev PairData (k : ℕ) := Fin k → Fin k → Bool → Bool → ℝ

/-- Permutation of block labels, with the shared final blocks fixed. -/
def relabel (π : Perm (Fin n)) : Perm (Fin (n+N)) :=
  finSumFinEquiv.symm.trans ((π.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv)

theorem relabel_left (π : Perm (Fin n)) (i : Fin n) :
    relabel π (i.castAdd N) = (π i).castAdd N := by
  rw [← finSumFinEquiv_apply_left]
  simp [relabel]

theorem relabel_right (π : Perm (Fin n)) (i : Fin N) :
    relabel π (i.natAdd n) = i.natAdd n := by
  rw [← finSumFinEquiv_apply_right]
  simp [relabel]

/-- Relabel both block arguments of the crossing table. -/
def reindex (π : Perm (Fin n)) (X : PairData (n+N)) : PairData (n+N) :=
  fun i j => X (relabel π i) (relabel π j)

variable {b : ℕ}

/-- Restrict the crossing data to the active blocks. -/
def active (u : Fin (n+N) ↪o Fin b) (X : PairData b) : PairData (n+N) :=
  fun i j => X (u i) (u j)

/-- Only blocks of the first three lists are permuted. -/
def spread (u : Fin (n+N) ↪o Fin b) (π : Perm (Fin n)) : Perm (Fin b) :=
  (relabel π).viaEmbedding u.toEmbedding

theorem spread_apply (u : Fin (n+N) ↪o Fin b) (π : Perm (Fin n)) (i : Fin (n+N)) :
    spread u π (u i) = u (relabel π i) :=
  Perm.viaEmbedding_apply (relabel π) u.toEmbedding i

/-- The only four-block terms are the interleaved pairs of crossings. -/
def ArrowExpansion (u : Fin (n+N) ↪o Fin b) (F : Experiment n (Fin N) → ℝ)
    (X Y : PairData b) : Prop :=
  ∀ π : Perm (Fin n), ∃ R : Exchange.Cube (Fin b), Short R ∧ ∀ a d,
    F (π,a,d) = (R + ordered (fun i j => X (spread u π i) (spread u π j))
      (fun i j => Y (spread u π i) (spread u π j))) (pad u (Fin.append a d))

/-- Mixed difference for two blocks in the permuted part. -/
def across (X : PairData (n+N)) (i j : Fin n) :=
  CassonGauss.mixed (X (i.castAdd N) (j.castAdd N))

/-- Mixed difference for a permuted block and a final block. -/
def finalPair (Y : PairData (n+N)) (i : Fin n) (j : Fin N) :=
  CassonGauss.mixed (Y (i.castAdd N) (j.natAdd n))

variable {L k : ℕ} (e : Fin 3 × Fin L × Fin k ↪ Fin n) (s t : Fin L → Bool)
    (π : Perm (Fin n))

/-- Traversal position of a block from one of the three active lists. -/
def firstSlot (r : Fin 3) (a : Fin L × Fin k) : Fin (n + N) :=
  (slotPerm e s t (e (r,a))).castAdd N

theorem relabel_first (r : Fin 3) (a : Fin L × Fin k) :
    relabel (arrange e s t π) (firstSlot (N := N) e s t r a) = (π (e (r,a))).castAdd N := by
  rw [firstSlot,relabel_left,arrange_slot]

theorem first_lt_last (r : Fin 3) (a : Fin L × Fin k) (d : Fin N) :
    firstSlot e s t r a < d.natAdd n := by
  simp only [firstSlot,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
  omega

theorem first_lt (h : L*3*k ≤ n) {r u : Fin 3}
    (hr : r ≠ u) (a b : Fin L × Fin k) :
    firstSlot (N := N) (ShuffleCS.slots h) s t r a <
      firstSlot (ShuffleCS.slots h) s t u b ↔ earlier s t a.1 b.1 r u := by
  exact slot_lt_iff h s t hr a.1 b.1 a.2 b.2

end
end ShuffleCS
