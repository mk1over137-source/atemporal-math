/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalLinear
import PetalTimed

/-! # A finite comparison between cyclic and linear deletion counts

The encoder records the position and height of a survivor, and a timed
permutation of the other entries. Different schedules for the same permutation
contribute only once to the count.
-/

namespace PetalCyclic

open Finset PetalUpper

variable {n m : ℕ}

/-- Comparison in the linear order read immediately after s. -/
theorem turn_iff_sub {s x y : Fin (m+1)} (hx : x ≠ s) (hy : y ≠ s) :
    turn s.val x.val y.val ↔ x - s < y - s := by
  have ex := Fin.intCast_val_sub_eq_sub_add_ite x s
  have ey := Fin.intCast_val_sub_eq_sub_add_ite y s
  unfold turn
  split_ifs at ex ey <;> omega

private theorem read_after {s : Fin (2*n+1)} {f : Fin n × Bool → Fin (2*n+1)}
    (hi : Function.Injective f) (hs : ∀ x, f x ≠ s) :
    ∃ e : Fin n × Bool ≃ Fin (2*n), ∀ x, (e x).succ = f x - s := by
  let g (x) := (f x - s).pred (sub_ne_zero.mpr (hs x))
  have hg (x) : (g x).succ = f x - s := Fin.succ_pred _ _
  have hinj : Function.Injective g := by
    intro x y h
    apply hi
    have he := congrArg Fin.succ h
    rw [hg, hg] at he
    exact sub_left_inj.mp he
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by simp [Nat.mul_comm]⟩), hg⟩

private theorem cut_lt {s : Fin (m+1)} {g : Fin n × Bool → Fin (m+1)}
    {e : Fin n × Bool → Fin m} (h : ∀ x, (e x).succ = g x - s)
    (x y : Fin n × Bool) : turn s.val (g x).val (g y).val ↔ e x < e y := by
  have hs (t) : g t ≠ s := sub_ne_zero.mp (by rw [← h]; exact Fin.succ_ne_zero _)
  rw [turn_iff_sub (hs x) (hs y), ← h, ← h, Fin.succ_lt_succ_iff]

/-- Offsets and a linear permutation determine all entries of the cyclic word. -/
def Reads (w : Equiv.Perm (Fin (m+1))) (s h : Fin (m+1)) (v : Equiv.Perm (Fin m)) :
    Prop := w s = h ∧ ∀ z, w (z.succ + s) = (v z).succ + h

theorem exists_reading {w : Equiv.Perm (Fin (2*n+1))} (hw : Cancellable w) :
    ∃ s h, ∃ v : Equiv.Perm (Fin (2*n)), Timed v ∧ Reads w s h v := by
  unfold Cancellable at hw
  rw [show (2*n+1)/2 = n by omega] at hw
  obtain ⟨s,f,p⟩ := plan_of_wins hw
  obtain ⟨a,ha⟩ := read_after p.injective (s := s) (fun x => (p.remaining x).2)
  obtain ⟨b,hb⟩ := read_after (w.injective.comp p.injective) (s := w s)
    (fun x => w.injective.ne (p.remaining x).2)
  let v := a.symm.trans b
  refine ⟨s,w s,v,⟨a,?_,?_⟩,rfl,?_⟩
  · intro x y hx hy
    exact p.earlier false x y ((cut_lt ha _ _).mpr hx) ((cut_lt ha _ _).mpr hy)
  · have hab : a.trans v = b := by ext; simp [v]
    rw [hab]
    intro x y hx hy
    exact p.earlier true x y ((cut_lt hb _ _).mpr hx) ((cut_lt hb _ _).mpr hy)
  · intro z
    obtain ⟨x,rfl⟩ := a.surjective z
    have hv : v (a x) = b x := by simp [v]
    rw [hv, ha, hb, sub_add_cancel, sub_add_cancel]
    rfl

theorem cancellable_of_reading {w : Equiv.Perm (Fin (2*n+1))}
    {v : Equiv.Perm (Fin (2*n))} {s h : Fin (2*n+1)} (hr : Reads w s h v)
    (ht : Timed v) : Cancellable w := by
  obtain ⟨a,ha,hb⟩ := ht
  let f := fun x => (a x).succ + s
  have hf (x) : (a x).succ = f x - s := (add_sub_cancel_right _ _).symm
  have hg (x) : (a.trans v x).succ = (w ∘ f) x - w s := by
    change (v (a x)).succ = w ((a x).succ + s) - w s
    rw [hr.2, hr.1, add_sub_cancel_right]
  unfold Cancellable
  rw [show (2*n+1)/2 = n by omega]
  apply wins_of_plan (ranks_injective _) (by simp) (s := s) (f := f)
  refine ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro x y he
    exact a.injective (Fin.succ_injective _ (by rw [hf,hf,he]))
  · intro x
    exact ⟨mem_univ _, sub_ne_zero.mp (by rw [← hf]; exact Fin.succ_ne_zero _)⟩
  · intro i x y h₁ h₂
    cases i
    · exact ha x y ((cut_lt hf _ _).mp h₁) ((cut_lt hf _ _).mp h₂)
    · exact hb x y ((cut_lt hg _ _).mp h₁) ((cut_lt hg _ _).mp h₂)

private def liftWord (v : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) where
  toFun := Fin.cases 0 (fun x => (v x).succ)
  invFun := Fin.cases 0 (fun x => (v.symm x).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

/-- Reinsert the survivor at the two specified offsets. -/
def decode (s h : Fin (m+1)) (v : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  ((Equiv.subRight s).trans (liftWord v)).trans (Equiv.addRight h)

theorem reads_decode (s h : Fin (m+1)) (v : Equiv.Perm (Fin m)) :
    Reads (decode s h v) s h v := by
  constructor
  · change liftWord v (s-s) + h = h
    simp [liftWord]
  · intro z
    change liftWord v (z.succ+s-s) + h = (v z).succ + h
    simp [liftWord]

theorem decode_reading {s h : Fin (m+1)} {v : Equiv.Perm (Fin m)}
    {w : Equiv.Perm (Fin (m+1))} (hw : Reads w s h v) : decode s h v = w := by
  apply Equiv.ext
  intro x
  obtain ⟨z,rfl⟩ := (Equiv.addRight s).surjective x
  change decode s h v (z+s) = w (z+s)
  cases z using Fin.cases with
  | zero => rw [zero_add, (reads_decode s h v).1, hw.1]
  | succ z => rw [(reads_decode s h v).2,hw.2]

/-- Ordinary linear words are counted once regardless of the successful schedule. -/
noncomputable def L (n : ℕ) : ℕ :=
  Nat.card {v : Equiv.Perm (Fin (2*n)) // Timed v}

theorem F_card (m : ℕ) : F m = Nat.card {w : Equiv.Perm (Fin m) // Cancellable w} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem upper_cut (n : ℕ) : F (2*n+1) ≤ (2*n+1)^2 * L n := by
  let g : (Fin (2*n+1) × Fin (2*n+1)) × {v : Equiv.Perm (Fin (2*n)) // Timed v} →
      {w : Equiv.Perm (Fin (2*n+1)) // Cancellable w} :=
    fun x => ⟨decode x.1.1 x.1.2 x.2.val, cancellable_of_reading
      (reads_decode _ _ _) x.2.property⟩
  have hg : Function.Surjective g := by
    rintro ⟨w,hw⟩
    obtain ⟨s,h,v,t,hv⟩ := exists_reading hw
    exact ⟨((s,h),⟨v,t⟩),Subtype.ext (decode_reading hv)⟩
  rw [F_card]
  simpa only [Nat.card_prod, Nat.card_fin, pow_two, L] using Nat.card_le_card_of_surjective g hg

theorem lower_cut (n : ℕ) : (2*n+1) * L n ≤ F (2*n+1) := by
  let g : Fin (2*n+1) × {v : Equiv.Perm (Fin (2*n)) // Timed v} →
      {w : Equiv.Perm (Fin (2*n+1)) // Cancellable w} :=
    fun x => ⟨decode 0 x.1 x.2.val, cancellable_of_reading
      (reads_decode _ _ _) x.2.property⟩
  have hg : Function.Injective g := by
    rintro ⟨a,⟨v,hv⟩⟩ ⟨b,⟨u,hu⟩⟩ he
    have h : decode 0 a v = decode 0 b u := congrArg Subtype.val he
    have hab : a = b := by rw [← (reads_decode 0 a v).1, h, (reads_decode 0 b u).1]
    subst b
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun z => ?_))
    exact Fin.succ_injective _ (add_right_cancel
      (((reads_decode 0 a v).2 z).symm.trans (by rw [h, (reads_decode 0 a u).2])))
  rw [F_card]
  simpa only [Nat.card_prod, Nat.card_fin, L] using Nat.card_le_card_of_injective g hg

theorem cut_bounds (n : ℕ) : (2*n+1) * L n ≤ F (2*n+1) ∧ F (2*n+1) ≤ (2*n+1)^2 * L n :=
  ⟨lower_cut n, upper_cut n⟩

end PetalCyclic
