/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # Coefficients for oriented odd and even runs -/

namespace PetalSeries

open PowerSeries Finset

/-- An explicit coefficient in the product of the two length series. -/
def coeffRun (N t s : ℕ) : ℕ :=
  2^(t-s) * ∑ j ∈ range (s+1), s.choose j *
    (if 2*t-s+2*j ≤ N ∧ 2 ∣ N-(2*t-s+2*j)
     then (t-1+(N-(2*t-s+2*j))/2).choose (t-1) else 0)

noncomputable section

/-- The geometric series of even degree. -/
def geom : ℤ⟦X⟧ := expand 2 (by decide) (invOneSubPow ℤ 1).val

/-- Odd runs with one orientation for a singleton and two otherwise. -/
def U : ℤ⟦X⟧ := X * (X^2 + 1) * geom

/-- Even nonempty runs with two orientations. -/
def V : ℤ⟦X⟧ := 2 * X^2 * geom

theorem geom_inv : geom * (1 - X^2) = 1 := by
  have h := (invOneSubPow ℤ 1).val_inv
  change (invOneSubPow ℤ 1).val * ((1-X)^1) = 1 at h
  have hv := congrArg (expand 2 (by decide) : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧) h
  simpa only [geom, pow_one, map_mul, map_one, map_sub, expand_X] using hv

theorem geom_pow (t : ℕ) : geom^t = expand 2 (by decide) (invOneSubPow ℤ t).val := by
  induction t with
  | zero => simp [invOneSubPow_zero]
  | succ t ih => rw [pow_succ, ih, invOneSubPow_add, Units.val_mul, map_mul]; rfl

private theorem shifted (N n t : ℕ) (ht : 0 < t) :
    coeff N (X^n * geom^t) =
    ((if n ≤ N ∧ 2 ∣ N-n then (t-1+(N-n)/2).choose (t-1) else 0 : ℕ) : ℤ) := by
  rw [coeff_X_pow_mul', geom_pow, coeff_expand,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ ht, coeff_mk]
  split_ifs <;> simp_all

private theorem product (t s : ℕ) (hs : s ≤ t) :
    U^s * V^(t-s) =
      (↑(2^(t-s) : ℕ) : ℤ⟦X⟧) * (X^(2*t-s) * (X^2+1)^s * geom^t) := by
  unfold U V
  simp only [mul_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [show 2*t-s = s + 2*(t-s) by omega, pow_add]
  conv_rhs =>
    arg 2
    arg 2
    rw [show t = s+(t-s) by omega, pow_add]
  ring

theorem coefficient (N t s : ℕ) (ht : 0 < t) (hs : s ≤ t) :
    coeff N (U^s * V^(t-s)) = (coeffRun N t s : ℤ) := by
  rw [product t s hs, coeff_natCast_mul, add_pow, mul_sum, sum_mul, map_sum,
    coeffRun, Nat.cast_mul, Nat.cast_sum]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, ← mul_assoc, ← pow_add,
    mul_right_comm, coeff_mul_natCast, shifted N _ _ ht, mul_comm, Nat.cast_mul]

/-- Positive lengths, their odd positions, and the admissible orientation bits. -/
abbrev Runs (N t : ℕ) (S : Finset (Fin t)) :=
  {x : (Fin t → ℕ) × (Fin t → Bool) //
    (∀ i, 0 < x.1 i ∧ (Odd (x.1 i) ↔ i ∈ S) ∧ (x.1 i = 1 → x.2 i = false)) ∧
    ∑ i, x.1 i = N}

private abbrev Slack (N t m : ℕ) := {g : Fin t → ℕ // m + 2 * ∑ i, g i = N}

private theorem slack_finite (N t m : ℕ) : Finite (Slack N t m) := by
  let f (g : Slack N t m) (i : Fin t) : Fin (N+1) :=
    ⟨g.val i, by
      have := single_le_sum (f := g.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := g.property
      omega⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext
    (funext fun i => congrArg Fin.val (congrFun he i))

private theorem slack_card (N t m : ℕ) (ht : 0 < t) :
    Nat.card (Slack N t m) = if m ≤ N ∧ 2 ∣ N-m
      then (t-1+(N-m)/2).choose (t-1) else 0 := by
  split
  next h =>
    let e : Slack N t m ≃ {g : Fin t → ℕ // ∑ i, g i = (N-m)/2} :=
      Equiv.subtypeEquiv (Equiv.refl _) (by intro g; dsimp; omega)
    rw [Nat.card_congr e, ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin t) ((N-m)/2)),
      Sym.natCard_sym_eq_choose, Nat.card_fin]
    rw [← Nat.choose_symm (show (N-m)/2 ≤ t+(N-m)/2-1 by omega),
      show t+(N-m)/2-1-(N-m)/2 = t-1 by omega,
      show t+(N-m)/2-1 = t-1+(N-m)/2 by omega]
  next h =>
    have : IsEmpty (Slack N t m) := ⟨fun g => by have := g.property; omega⟩
    simp

variable {N t : ℕ} {S : Finset (Fin t)}

/-- Odd blocks reversed in the height order must use at least three entries. -/
private def minimum (S A : Finset (Fin t)) (i : Fin t) : ℕ :=
  (if i ∈ S then 1 else 2) + 2 * (if i ∈ A then 1 else 0)

private theorem minimum_sum (S A : Finset (Fin t)) :
    ∑ i, minimum S A i = 2*t-S.card + 2*A.card := by
  have hc : S.card ≤ t := by simpa using card_le_univ S
  have he : ∑ i, (if i ∈ S then 1 else 2 : ℕ) = 2*t-S.card := by
    rw [← sum_add_sum_compl S]
    rw [sum_congr rfl (g := fun _ => 1) (fun x hx => by simp [hx]),
      sum_congr (s₁ := Sᶜ) rfl (g := fun _ => 2) (fun x hx => by simp [mem_compl.mp hx])]
    simp only [sum_const, smul_eq_mul, card_compl, Fintype.card_fin]
    omega
  simp only [minimum, sum_add_distrib, ← mul_sum, he, sum_boole]
  simp

private abbrev Orientation (S : Finset (Fin t)) := ↥(Sᶜ) → Bool

private def bits (A : ↥(S.powerset)) (b : Orientation S) (i : Fin t) : Bool :=
  if hi : i ∈ S then decide (i ∈ A.val) else b ⟨i,mem_compl.mpr hi⟩

private abbrev Data (N : ℕ) (S : Finset (Fin t)) :=
  Σ A : ↥(S.powerset), Orientation S × Slack N t (2*t-S.card + 2*A.val.card)

private theorem law {A : ↥(S.powerset)} (b : Orientation S) (i : Fin t)
    (z : ℕ) : let m := minimum S A.val i + 2*z
              0 < m ∧ (Odd m ↔ i ∈ S) ∧ (m = 1 → bits A b i = false) := by
  have hA := mem_powerset.mp A.property
  by_cases ha : i ∈ A.val
  · simp [minimum, bits, ha, hA ha, Nat.odd_iff]; omega
  · by_cases hi : i ∈ S
    · simp [minimum, bits, ha, hi]
    · simp [minimum, bits, ha, hi, Nat.odd_iff]; omega

private def unpack (x : Data N S) : Runs N t S := by
  obtain ⟨A,b,g⟩ := x
  refine ⟨(fun i => minimum S A.val i + 2*g.val i, bits A b), fun i => law _ _ _, ?_⟩
  dsimp
  rw [sum_add_distrib, minimum_sum, ← mul_sum]
  exact g.property

private theorem get_set (A : ↥(S.powerset)) (b : Orientation S) :
    S.filter (fun i => bits A b i = true) = A.val := by
  ext i
  by_cases hi : i ∈ S
  · rw [mem_filter]; simp [bits, hi]
  · have hA : i ∉ A.val := fun ha => hi (mem_powerset.mp A.property ha)
    simp [hi,hA]

private theorem unpack_inj : Function.Injective (unpack (S := S) (N := N)) := by
  rintro ⟨A,b,g⟩ ⟨D,c,f⟩ he
  have hb : bits A b = bits D c := congrArg (fun x => x.val.2) he
  have hA : A = D := Subtype.ext (by rw [← get_set A b, ← get_set D c, hb])
  subst D
  have hc : b = c := by
    funext i
    simpa [bits, mem_compl.mp i.property] using congrFun hb i.val
  have hg : g = f := by
    apply Subtype.ext
    funext i
    have hh : minimum S A.val i + 2*g.val i = minimum S A.val i + 2*f.val i :=
      congrArg (fun x => x.val.1 i) he
    omega
  rw [hc,hg]

private theorem length_form (x : Runs N t S) (i : Fin t) :
    ∃ z : ℕ, minimum S (S.filter fun j => x.val.2 j = true) i + 2*z = x.val.1 i := by
  obtain ⟨hp,ho,hb⟩ := x.property.1 i
  rw [Nat.odd_iff] at ho
  refine ⟨(x.val.1 i - minimum S (S.filter fun j => x.val.2 j = true) i)/2, ?_⟩
  by_cases hi : i ∈ S
  · have ho' := ho.mpr hi
    cases he : x.val.2 i
    · simp only [minimum, mem_filter, hi, he, Bool.false_eq_true, and_false, ↓reduceIte]
      omega
    · have hn : x.val.1 i ≠ 1 := fun h => Bool.noConfusion (he.symm.trans (hb h))
      simp only [minimum, mem_filter, hi, he, and_self, ↓reduceIte]
      omega
  · have ho' := mt ho.mp hi
    simp only [minimum, mem_filter, hi, false_and, ↓reduceIte]
    omega

private theorem unpack_surj : Function.Surjective (unpack (S := S) (N := N)) := by
  intro x
  let A : ↥(S.powerset) := ⟨S.filter (fun i => x.val.2 i = true),
    mem_powerset.mpr (filter_subset _ _)⟩
  let b : Orientation S := fun i => x.val.2 i.val
  choose g hg using length_form x
  have he : ∑ i, (minimum S A.val i + 2*g i) = N :=
    (sum_congr rfl (fun i _ => hg i)).trans x.property.2
  rw [sum_add_distrib, minimum_sum, ← mul_sum] at he
  refine ⟨⟨A,b,⟨g,he⟩⟩, Subtype.ext (Prod.ext (funext hg) ?_)⟩
  change bits A b = x.val.2
  funext i
  by_cases hi : i ∈ S <;> simp [bits, hi, A, b]

private def runEquiv (N : ℕ) (S : Finset (Fin t)) : Data N S ≃ Runs N t S :=
  Equiv.ofBijective unpack ⟨unpack_inj,unpack_surj⟩

theorem coeff_finite (N t : ℕ) (S : Finset (Fin t)) : Finite (Runs N t S) := by
  let inst (m : ℕ) : Finite (Slack N t m) := slack_finite N t m
  exact Finite.of_equiv _ (runEquiv N S)

theorem coeff_count (N t : ℕ) (ht : 0 < t) (S : Finset (Fin t)) :
    Nat.card (Runs N t S) = coeffRun N t S.card := by
  let inst (m : ℕ) : Finite (Slack N t m) := slack_finite N t m
  let f (j : ℕ) := Nat.card (Slack N t (2*t-S.card+2*j))
  have hc : Nat.card (Orientation S) = 2^(t-S.card) := by
    simp [Orientation, Nat.card_eq_fintype_card]
  rw [← Nat.card_congr (runEquiv N S), Data, Nat.card_sigma]
  simp only [Nat.card_prod, hc]
  rw [← mul_sum]
  change 2^(t-S.card) * (∑ A ∈ S.powerset.attach, f A.val.card) = _
  have hsum : (∑ A ∈ S.powerset.attach, f A.val.card) = ∑ A ∈ S.powerset, f A.card :=
    sum_attach S.powerset (fun A : Finset (Fin t) => f A.card)
  rw [hsum, sum_powerset_apply_card f]
  simp only [smul_eq_mul, f, slack_card N t _ ht, coeffRun]

end

end PetalSeries
