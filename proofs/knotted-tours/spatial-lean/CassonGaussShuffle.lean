/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussPacking
import EightTrialsReciprocal

/-! # Uniformity under the hidden middle orders of the four-vertex blocks -/
namespace CassonGauss
open Finset FiniteAtoms Equiv PassageAtoms EightTrials Function
noncomputable section

/-- The first 8m labels are read in consecutive blocks of four. -/
abbrev Block (n : ℕ) := Fin (2*(n/8))

variable {n : ℕ}

/-- Absolute position in the original tour. -/
def place (i : Block n) (j : Fin 4) : Fin n := ⟨4*i.val+j.val,by omega⟩

/-- A block read in its two possible orders. -/
def order (b : Bool) : Equiv.Perm (Fin 4) := if b then 1 else Equiv.swap 1 2

private def move (x : Finset (Block n)) (p : Fin n) : Fin n :=
  if h : p.val / 4 < 2*(n/8) then
    let i : Block n := ⟨p.val / 4,h⟩
    place i (order (state x i) ⟨p.val % 4,by omega⟩)
  else p

private theorem move_place (x : Finset (Block n)) (i : Block n) (j : Fin 4) :
    move x (place i j) = place i (order (state x i) j) := by
  have h : (place i j).val / 4 = i.val := by simp only [place]; omega
  have g : (place i j).val % 4 = j.val := by simp only [place]; omega
  unfold move
  rw [dite_eq_left (show (place i j).val/4 < 2*(n/8) by rw [h]; exact i.isLt)]
  dsimp only
  have hh : ∀ e, (⟨(place i j).val / 4,e⟩ : Block n) = i := fun _ => Fin.ext h
  have hg : ∀ e, (⟨(place i j).val % 4,e⟩ : Fin 4) = j := fun _ => Fin.ext g
  rw [hh, hg]

private theorem invol (x : Finset (Block n)) : Involutive (move x) := by
  intro p
  by_cases h : p.val / 4 < 2*(n/8)
  · let i : Block n := ⟨p.val/4,h⟩
    let j : Fin 4 := ⟨p.val%4,by omega⟩
    have he : p = place i j := Fin.ext (by dsimp [place,i,j]; omega)
    rw [he,move_place,move_place]
    cases state x i <;> simp [order]
  · have he : move x p = p := by simp [move,h]
    rw [he,he]

/-- Uniform permutation of the tour labels for each setting of the bits. -/
def shuffle (x : Finset (Block n)) : Perm (Perm (Fin n)) :=
  Equiv.mulRight (invol x).toPerm

theorem read (x : Finset (Block n)) (ω : Perm (Fin n)) (i : Block n) (j : Fin 4) :
    shuffle x ω (place i j) = ω (place i (order (state x i) j)) :=
  congrArg ω (move_place x i j)

theorem fixed (x : Finset (Block n)) (ω : Perm (Fin n)) (p : Fin n)
    (hp : 2*(n/8) ≤ p.val/4 ∨ p.val % 4 = 0 ∨ p.val % 4 = 3) :
    shuffle x ω p = ω p := by
  change ω (move x p) = _
  by_cases h : p.val / 4 < 2*(n/8)
  · let i : Block n := ⟨p.val/4,h⟩
    let j : Fin 4 := ⟨p.val%4,by omega⟩
    have he : p = place i j := Fin.ext (by dsimp [place,i,j]; omega)
    rw [he,move_place]
    have hj : j = 0 ∨ j = 3 := by
      rcases hp with hp|hp|hp
      · omega
      · exact .inl (Fin.ext hp)
      · exact .inr (Fin.ext hp)
    rcases hj with he|he <;> rw [he] <;> cases state x i <;> rfl
  · simp [move,h]

theorem unchanged (A : Perm (Fin n) → ℝ) (u : ℝ) :
    mass (uncurry (fun ω x => A (shuffle x ω))) u = mass A u := by
  have e (x : Finset (Block n)) :
      (∑ ω : Perm (Fin n), if A (shuffle x ω) = u then (1:ℝ) else 0) = hits A u := by
    rw [hits,← sum_boole]
    exact Equiv.sum_comp (shuffle x) (fun ω => if A ω = u then (1:ℝ) else 0)
  have he : hits (uncurry (fun ω x => A (shuffle x ω))) u =
      (Fintype.card (Finset (Block n)) : ℝ) * hits A u := by
    rw [hits,← sum_boole,Fintype.sum_prod_type,sum_comm]
    calc
      _ = ∑ _x : Finset (Block n), hits A u := sum_congr rfl fun x _ => e x
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [mass,he,Fintype.card_prod,Nat.cast_mul,mass]
  field_simp

end
end CassonGauss
