/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackEnergy
import DyadicPackPair

/-! # Fourier witness weight in an integer box -/

namespace DyadicPack

open Trigap Finset Real
open scoped BigOperators
noncomputable section

variable {r M N : ℕ}

/-- Difference frequencies occupy the signed integer box. -/
def box (r M : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(M:ℤ)) M

theorem box_mem {u : Fin r → ℤ} : u ∈ box r M ↔ ∀ i, |u i| ≤ M := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]

theorem box_card (r M : ℕ) : #(box r M) = (2*M+1)^r := by
  have he : #(Icc (-(M:ℤ)) M) = 2*M+1 := by rw [Int.card_Icc]; omega
  simp [box,Fintype.card_piFinset,he]

/-- Difference of two frequency vectors in the window. -/
def delta (a b : Window r M) (i : Fin r) : ℤ := (a i).val - ((b i).val : ℤ)

theorem delta_mem (a b : Window r M) : delta a b ∈ box r M := by
  rw [box_mem]
  intro i
  have hl : M / (2*r) ≤ M := Nat.div_le_self _ _
  have ha := (a i).isLt
  have hb := (b i).isLt
  unfold delta
  rw [abs_le]
  omega

theorem delta_inj (a : Window r M) : Function.Injective (delta a) := by
  intro b c he
  funext i
  have hf := congrFun he i
  unfold delta at hf
  exact Fin.ext (by omega)

/-- Fourier form at each original column. -/
def form (t : Fin r → Fin N → ℝ) (u : Fin r → ℤ) (j : Fin N) : ℝ :=
  ∑ i, u i * t i j

open scoped Classical in
/-- Probability that the chosen rows meet all r modular inequalities. -/
def chance (M : ℕ) (t : Fin r → Fin N → ℝ) : ℝ :=
  𝔼 x : Bits (Fin N), if Hits M (fun i => lin (t i) x) then (1:ℝ) else 0

theorem argument_sub (x : Bits (Fin N)) (t : Fin r → Fin N → ℝ) (a b : Window r M) :
    argument (fun i => lin (t i) x) a - argument (fun i => lin (t i) x) b =
      2*π*lin (form t (delta a b)) x := by
  unfold argument lin form delta
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  simp only [Int.cast_sub, Int.cast_natCast,mul_sum,sum_mul,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem shifted_sum (t : Fin r → Fin N → ℝ) (a : Window r M) :
    (∑ b, Trigap.product (form t (delta a b))) ≤
      ∑ u ∈ box r M, Trigap.product (form t u) := by
  rw [← sum_image (delta_inj a).injOn (f := fun u => Trigap.product (form t u))]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hu
    exact delta_mem a b
  exact fun _ _ _ => Trigap.product_nonneg _

theorem weighted_total (hr : 0 < r) (hm : 0 < M) (t : Fin r → Fin N → ℝ) :
    chance M t * ((M:ℝ)/(2*r))^r / 4 ≤
      ∑ u ∈ box r M, Trigap.product (form t u) := by
  classical
  let f (x : Bits (Fin N)) (i : Fin r) := lin (t i) x
  let C : ℝ := Fintype.card (Window r M)
  have he : chance M t * (C/2)^2 ≤
      ∑ a : Window r M, ∑ b, Trigap.product (form t (delta a b)) := by
    unfold chance
    rw [expect_mul]
    have hh := expect_le_expect (s := (univ : Finset (Bits (Fin N))))
      (fun x _ => majorant hm (f x))
    simp only [f,argument_sub,expect_sum_comm,cosine_lin] at hh
    exact hh
  have hh := sum_le_sum (s := univ) (fun a _ => shifted_sum t (M := M) a)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 ≤ chance M t := by
    unfold chance
    exact expect_nonneg fun _ _ => by split <;> simp
  have hh' := mul_le_mul_of_nonneg_left (window_mass (M := M) hr) hp
  apply le_of_mul_le_mul_left _ hc
  have hh'' := mul_le_mul_of_nonneg_left hh' hc.le
  change (∑ a : Window r M, ∑ b, Trigap.product (form t (delta a b))) ≤ C * _ at hh
  linarith

end
end DyadicPack
