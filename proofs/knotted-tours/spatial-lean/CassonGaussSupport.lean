/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussBound

/-! # Support of an ordered quadruple of tour edges -/

namespace CassonGauss

open Finset Equiv Function PassageAtoms
noncomputable section

variable {n : ℕ}

/-- Four edge positions, with repetitions allowed. -/
abbrev Tuple (n : ℕ) := Fin 4 → Fin n

open scoped Classical

/-- A block can affect exactly its first three outgoing edges. -/
def active (p : Fin n) : Prop := p.val / 4 < 2*(n/8) ∧ p.val % 4 < 3

/-- Names of the blocks touched by internal edges of the tuple. -/
def visible (p : Tuple n) : Finset (Block n) := by
  classical
  exact univ.filter (fun i => ∃ a, active (p a) ∧ (p a).val / 4 = i.val)

theorem mem_visible (p : Tuple n) (i : Block n) :
    i ∈ visible p ↔ ∃ a, active (p a) ∧ (p a).val / 4 = i.val := by
  simp [visible]

private theorem names (p : Tuple n) :
    (visible p).image Fin.val =
      (univ.filter (fun a => active (p a))).image (fun a => (p a).val/4) := by
  ext j
  simp only [mem_image, mem_visible, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨a,h,e⟩,rfl⟩
    exact ⟨a,h,e⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨_,h.1⟩,⟨a,h,rfl⟩,rfl⟩

private theorem all_active {p : Tuple n} (h : ¬ #(visible p) ≤ 3) :
    (∀ a, active (p a)) ∧ Injective (fun a => (p a).val / 4) := by
  classical
  rw [← card_image_of_injective _ Fin.val_injective, names] at h
  have ha : univ.filter (fun a => active (p a)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin]
    exact le_trans (Nat.lt_of_not_ge h) card_image_le
  rw [ha] at h
  have he : #(univ.image fun a => (p a).val/4) = #(@univ (Fin 4) _) := by
    apply le_antisymm card_image_le
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_of_not_ge h
  exact ⟨fun a => (mem_filter.mp (ha.symm ▸ mem_univ a : a ∈ univ.filter _)).2,
    fun _ _ e => card_image_iff.mp he (mem_univ _) (mem_univ _) e⟩

/-- Choose an internal edge in each block of a strictly ordered quadruple. -/
def pick (q : Quad (Block n)) (s : Tuple 3) : Tuple n :=
  fun a => place (q a) (s a).castSucc

theorem strict_pick (q : Quad (Block n)) (s : Tuple 3) : StrictMono (pick q s) := by
  intro a b hab
  have h := (q.strictMono hab)
  change (q a).val < (q b).val at h
  change 4*(q a).val + (s a).val < 4*(q b).val + (s b).val
  omega

theorem four_pick (q : Quad (Block n)) (s : Tuple 3) : ¬ #(visible (pick q s)) ≤ 3 := by
  have sub : univ.image q ⊆ visible (pick q s) := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    rw [mem_visible]
    refine ⟨a, ?_⟩
    simp only [pick, place, active, Fin.val_castSucc]
    have h := (q a).isLt
    omega
  have h := card_le_card sub
  rw [card_image_of_injective _ q.injective, card_univ, Fintype.card_fin] at h
  omega

theorem pick_inj {q r : Quad (Block n)} {s t : Tuple 3} (h : pick q s = pick r t) :
    q = r ∧ s = t := by
  have e (i : Fin 4) : 4*(q i).val+(s i).val = 4*(r i).val+(t i).val :=
    congrArg Fin.val (congrFun h i)
  constructor
  · ext i
    have := e i
    omega
  · ext i
    have := e i
    omega

theorem exists_pick (p : Tuple n) (hp : Monotone p) (h : ¬ #(visible p) ≤ 3) :
    ∃ q s, pick q s = p := by
  obtain ⟨ha, hi⟩ := all_active h
  let f (a : Fin 4) : Block n := ⟨(p a).val/4,(ha a).1⟩
  have hm : Monotone f := fun _ _ hab => Nat.div_le_div_right (hp hab)
  have he : StrictMono f := hm.strictMono_of_injective fun _ _ e => hi (congrArg Fin.val e)
  refine ⟨⟨⟨f,he.injective⟩, he.le_iff_le⟩, fun a => ⟨_,(ha a).2⟩, ?_⟩
  funext a
  exact Fin.ext (Nat.div_add_mod (p a).val 4)

end
end CassonGauss
