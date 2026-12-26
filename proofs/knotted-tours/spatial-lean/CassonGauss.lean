/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import PassageAtoms

/-! # Four-position differences of ordered crossing pair sums

A term of the two-arrow formula meets at most four variable blocks.
Four distinct blocks occur in traversal order, with each pair of opposite
blocks contributing a signed crossing count. The following calculation
also allows all the terms involving three or fewer blocks.
-/

namespace CassonGauss
open Finset Exchange PassageAtoms

noncomputable section

variable {ι : Type*} [LinearOrder ι]

/-- Dependence only on the indicated labels. -/
def Reads (S : Finset ι) (F : Cube ι) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y

theorem Reads.vanish {S : Finset ι} {F : Cube ι} (h : Reads S F)
    (l : List ι) (miss : ¬ l.toFinset ⊆ S) : diff l F = 0 := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr miss
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hd : delta i F = 0 := by
    ext x
    apply sub_eq_zero.mpr
    apply h
    intro j hj
    have hj' : j ≠ i := fun he => hn (he ▸ hj)
    simp [Function.update_of_ne hj']
  rw [extract l i (List.mem_toFinset.mp hi),hd,map_zero]

/-- A mixed difference between the two choices at each block. -/
def mixed (f : Bool → Bool → ℝ) :=
  f true true - f true false - (f false true - f false false)

/-- A crossing pair visiting four positions in linear order. -/
def term (i j k l : ι) (f g : Bool → Bool → ℝ) : Cube ι :=
  fun x => f (x i) (x k) * g (x j) (x l)

private theorem fourth {i j k l : ι} (h : [i,j,k,l].Nodup)
    (f g : Bool → Bool → ℝ) (x : ι → Bool) :
    diff [i,j,k,l] (term i j k l f g) x = mixed f * mixed g := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at h
  have nij : j ≠ i := by grind
  have nik : k ≠ i := by grind
  have nil' : l ≠ i := by grind
  have njk : k ≠ j := by grind
  have njl : l ≠ j := by grind
  have nkl : l ≠ k := by grind
  simp only [diff,LinearMap.comp_apply,LinearMap.id_apply,delta,LinearMap.coe_mk,
    AddHom.coe_mk,term,Function.update_self,Function.update_of_ne nij,
    Function.update_of_ne nik,Function.update_of_ne nil',Function.update_of_ne njk,
    Function.update_of_ne njl,Function.update_of_ne nkl,mixed]
  ring

/-- The traversal order of the four chosen blocks. -/
abbrev Quad (ι : Type*) [LinearOrder ι] := Fin 4 ↪o ι

/-- Set of blocks read by an ordered term. -/
def slots (q : Quad ι) : Finset ι := {q 0,q 1,q 2,q 3}

theorem quad_nodup (q : Quad ι) : [q 0,q 1,q 2,q 3].Nodup :=
  List.Nodup.map q.injective (show ([0,1,2,3] : List (Fin 4)).Nodup by decide)

theorem card_slots (q : Quad ι) : #(slots q) = 4 := by
  simp [slots]

private theorem quad_eq (q p : Quad ι) (h : slots q ⊆ slots p) : q = p := by
  have e : slots q = slots p := eq_of_subset_of_card_le h (by rw [card_slots,card_slots])
  have hi (q : Quad ι) (i : Fin 4) : q i ∈ slots q := by fin_cases i <;> simp [slots]
  have hq := orderEmbOfFin_unique (card_slots p) (f := q) (fun i => e ▸ hi q i) q.strictMono
  have hp := orderEmbOfFin_unique (card_slots p) (hi p) p.strictMono
  ext i
  exact congrFun (hq.trans hp.symm) i

variable [Fintype ι]

/-- The terms with fewer than four blocks may have arbitrary local dependence. -/
def Short (R : Cube ι) : Prop :=
  ∃ (w : Finset ι → Cube ι), (∀ S, Reads S (w S)) ∧
    R = ∑ S ∈ univ.filter (fun S : Finset ι => #S ≤ 3), w S

/-- The sum over the two crossing pairs whose four positions are distinct. -/
def ordered (X Y : ι → ι → Bool → Bool → ℝ) : Cube ι :=
  ∑ q : Quad ι, term (q 0) (q 1) (q 2) (q 3) (X (q 0) (q 2)) (Y (q 1) (q 3))

private theorem short_zero {R : Cube ι} (hR : Short R) (l : List ι) (h : 4 ≤ #l.toFinset) :
    diff l R = 0 := by
  obtain ⟨w,u,rfl⟩ := hR
  rw [map_sum]
  refine sum_eq_zero fun S hs => (u S).vanish l ?_
  exact fun e => by have := (mem_filter.mp hs).2; have := card_le_card e; omega

omit [Fintype ι] in
private theorem reads_term (q : Quad ι) (f g : Bool → Bool → ℝ) :
    Reads (slots q) (term (q 0) (q 1) (q 2) (q 3) f g) := by
  intro x y he
  unfold term
  rw [he (q 0) (by simp [slots]),he (q 1) (by simp [slots]),
    he (q 2) (by simp [slots]),he (q 3) (by simp [slots])]

variable {R : Cube ι} {X Y : ι → ι → Bool → Bool → ℝ} {A : Finset ι → ℝ}

theorem fifth (hR : Short R) (e : A = (R + ordered X Y) ∘ state)
    (B : Finset ι) (hB : #B = 5) (x : Finset ι) (hx : Disjoint x B) :
    MixedWalsh.diff A B x = 0 := by
  have h := convert_diff (R + ordered X Y) B.toList B.nodup_toList x (by simpa)
  rw [toList_toFinset,← e] at h
  rw [← h,map_add,short_zero hR _ (by rw [toList_toFinset,hB]; decide),zero_add,ordered,map_sum]
  suffices ∀ q : Quad ι, ¬B.toList.toFinset ⊆ slots q by
    rw [sum_eq_zero fun q _ => (reads_term q _ _).vanish _ (this q)]
    rfl
  intro q hq
  have bound := card_le_card hq
  rw [toList_toFinset,hB,card_slots] at bound
  omega

theorem alternating (hR : Short R) (e : A = (R + ordered X Y) ∘ state)
    (q : Quad ι) :
    MixedWalsh.diff A (slots q) ∅ =
      mixed (X (q 0) (q 2)) * mixed (Y (q 1) (q 3)) := by
  classical
  let l := [q 0,q 1,q 2,q 3]
  have hq : l.toFinset = slots q := by simp [l,slots]
  have h := convert_diff (R + ordered X Y) l (quad_nodup q) ∅ (by simp)
  rw [hq,← e] at h
  rw [← h,map_add,short_zero hR _ (by rw [hq,card_slots]),zero_add,ordered,map_sum]
  rw [sum_eq_single q]
  · exact fourth (quad_nodup q) _ _ _
  · exact fun p _ hp => (reads_term p _ _).vanish l fun he =>
      hp (quad_eq q p (hq ▸ he)).symm
  simp

end
end CassonGauss
