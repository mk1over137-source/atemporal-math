/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import JonesBounds
import Mathlib.RingTheory.Multiplicity
import Mathlib.Data.Nat.Find

/-!
# A greedy search from a single table of integer trial scores

The row-major stage index is `m * r + j`. Each time a row starts we multiply
the previous output by the signed star coefficient. The first passing trial
then supplies the next output. Failed searches receive output zero.

The same table evaluated on a reordered input supplies the minor entries.
The geometric construction of the table, its final determinant identity
and the mixed difference identity remain hypotheses.
-/

open Finset Matrix JonesOrder
open scoped Classical BigOperators

noncomputable section

namespace JonesBounds

/-- The candidate z loses at most four powers of two from a nonzero input c. -/
def Passes (c z : ℤ) : Prop :=
  ∃ v : ℕ, (2 : ℤ) ^ v ∣ c ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ c ∧ ¬ (2 : ℤ) ^ (v + 4 + 1) ∣ z

/-- Output of the first passing trial, or zero if the stage is exhausted. -/
def firstScore (T : ℕ) (c : ℤ) (f : ℕ → ℤ) : ℤ :=
  if h : ∃ t, t < T ∧ Passes c (f t) then f (Nat.find h) else 0

/-- Apply the star factor exactly at the start of each row. -/
def rowInput (m i : ℕ) (p : ℤ) : ℤ :=
  if m ∣ i then p * ((-1) ^ m * 3 * 2 ^ (2 * m - 3)) else p

/-- Output after the first i stages. Q is indexed by stage and trial. -/
def searchOutput (m T : ℕ) (Q : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => firstScore T (rowInput m i (searchOutput m T Q i)) (Q i)

/-- Input to the trial at stage i. -/
def incoming (m T : ℕ) (Q : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  rowInput m i (searchOutput m T Q i)

/-- Stage i has a passing trial within budget. -/
def Found (m T : ℕ) (Q : ℕ → ℕ → ℤ) (i : ℕ) : Prop :=
  ∃ t, t < T ∧ Passes (incoming m T Q i) (Q i t)

/-- The procedure reaches stage i and has failed the first t trials there. -/
def Waiting (m T : ℕ) (Q : ℕ → ℕ → ℤ) (i t : ℕ) : Prop :=
  (∀ j < i, Found m T Q j) ∧ ∀ s < t, ¬ Passes (incoming m T Q i) (Q i s)

/-- At a successful stage the recurrence chooses the first passing trial. -/
theorem search_first {m T : ℕ} {Q : ℕ → ℕ → ℤ} {i : ℕ} (hf : Found m T Q i) :
    ∃ t, t < T ∧ (∀ s < t, ¬ Passes (incoming m T Q i) (Q i s)) ∧
      Passes (incoming m T Q i) (Q i t) ∧ searchOutput m T Q (i + 1) = Q i t := by
  unfold Found at hf
  have ht := Nat.find_spec hf
  refine ⟨Nat.find hf, ht.1, ?_, ht.2, ?_⟩
  · intro s hs h
    exact Nat.find_min hf hs ⟨hs.trans ht.1, h⟩
  · change firstScore T (incoming m T Q i) (Q i) = _
    exact dite_eq_left hf

private lemma input_ne_zero {m T : ℕ} {Q : ℕ → ℕ → ℤ} {i : ℕ}
    (h : ∀ j < i, Found m T Q j) : incoming m T Q i ≠ 0 := by
  have hout : searchOutput m T Q i ≠ 0 := by
    cases i with
    | zero => simp [searchOutput]
    | succ j =>
      obtain ⟨s, _, _, ⟨v, _, _, hz⟩, hs⟩ := search_first (h j (Nat.lt_succ_self _))
      rw [hs]
      exact fun he => hz (he ▸ dvd_zero _)
  unfold incoming rowInput
  split
  · exact mul_ne_zero hout (by positivity)
  · exact hout

private lemma exact_power {c : ℤ} (hc : c ≠ 0) :
    ∃ v : ℕ, (2 : ℤ) ^ v ∣ c ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ c := by
  have hf : FiniteMultiplicity (2 : ℕ) c.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Int.natAbs_pos.mpr hc⟩
  refine ⟨multiplicity 2 c.natAbs, emultiplicity_eq_coe.mp ?_⟩
  simpa only [Int.emultiplicity_natAbs, Nat.cast_ofNat] using hf.emultiplicity_eq_multiplicity

/-- For every live trial the test permutations preserve the history relevant
to that trial. The nine evaluations on reordered inputs have the prescribed
sum on the minor. The lemma `survive` gives a successful reordering. -/
def ScoreMinors {Ω : Type*} (m R T : ℕ) (Q : Ω → ℕ → ℕ → ℤ) : Prop :=
  ∀ i < m * R, ∀ t < T, ∃ σ : (Fin 8 → Fin (12 * (2 * m + R) + 24)) → Equiv.Perm Ω,
    ∀ x, Waiting m T (Q x) i t →
      (∀ s, Waiting m T (Q (σ s x)) i t ∧
        incoming m T (Q (σ s x)) i = incoming m T (Q x) i) ∧
      ∃ (k : ℕ) (L E : Matrix (Fin k) (Fin k) ℤ)
        (pos : Fin k → Fin k → Fin 3 → Fin 3 → Fin 8 → Fin (12 * (2 * m + R) + 24)),
        (¬ (2 : ℤ) ∣ L.det) ∧ E.det = 0 ∧
        ∀ u w, (∑ a, ∑ b, Q (σ (pos u w a b) x) i t) =
          16 * (incoming m T (Q x) i * L u w + E u w)

/-- Exhaustion of the first failed stage covers every unsuccessful outcome. -/
private lemma first_failure {m R T : ℕ} {Q : ℕ → ℕ → ℤ}
    (h : ¬ ∀ i < m * R, Found m T Q i) :
    ∃ i : Fin (m * R), Waiting m T Q i T := by
  push Not at h
  obtain ⟨j, hj, hb⟩ := h
  have hf : ∃ i, i < m * R ∧ ¬ Found m T Q i := ⟨j, hj, hb⟩
  obtain ⟨hi, hi'⟩ := Nat.find_spec hf
  refine ⟨⟨Nat.find hf, hi⟩, ?_, fun s hs hp => hi' ⟨s, hs, hp⟩⟩
  intro k hk
  by_contra hn
  exact Nat.find_min hf hk ⟨hk.trans hi, hn⟩

/-- The arithmetic hypotheses on a single score table give all the trial
data for the failure probability estimate. -/
theorem score_trials {Ω : Type*} [Finite Ω] {n m R : ℕ} {Q : Ω → ℕ → ℕ → ℤ}
    (h : ScoreMinors m R (n / (8 * m * R) / 2) Q) :
    MinorTrials n m R (fun x => ¬ ∀ i < m * R, Found m (n / (8 * m * R) / 2) (Q x) i) := by
  let := Fintype.ofFinite Ω
  let T := n / (8 * m * R) / 2
  let H (i : Fin (m * R)) (t : ℕ) := univ.filter (fun x => Waiting m T (Q x) i t)
  have mem (x i t) : x ∈ H i t ↔ Waiting m T (Q x) i t := by simp [H]
  refine ⟨H, ?_, ?_⟩
  · intro i t ht
    obtain ⟨σ, hσ⟩ := h i i.isLt t ht
    refine ⟨?_, σ, ?_⟩
    · intro x hx
      have hw := (mem x i _).mp hx
      exact (mem x i _).mpr ⟨hw.1, fun s hs => hw.2 s (Nat.lt_succ_of_lt hs)⟩
    intro x hx
    have hw := (mem x i _).mp hx
    obtain ⟨v, hd, hc⟩ := exact_power (input_ne_zero hw.1)
    obtain ⟨hs, k, L, E, pos, hl, he, hsum⟩ := hσ x hw
    refine ⟨k, v, incoming m T (Q x) i, L, E, fun u w a b => Q (σ (pos u w a b) x) i t,
      pos, hl, he, hc, hsum, ?_⟩
    intro u w a b hz
    obtain ⟨hw', hs'⟩ := hs (pos u w a b)
    refine ⟨(mem _ i t).mpr hw', ?_⟩
    intro hx'
    apply ((mem _ i _).mp hx').2 t (Nat.lt_succ_self _)
    rw [hs']
    exact ⟨v, hd, hc, hz⟩
  · intro x hx
    obtain ⟨i, hwait⟩ := first_failure hx
    exact ⟨i, (mem _ _ _).mpr hwait⟩

/-- Successful stages give a path whose final value is computed by the
search. Neither the intermediate path nor a bound on its output is input. -/
theorem score_path {m T R : ℕ} {Q : ℕ → ℕ → ℤ}
    (hm : 0 < R → 0 < m) (h : ∀ i < m * R, Found m T Q i) :
    PathCertificate m R (searchOutput m T Q (m * R)) := by
  let P (r : ℕ) := searchOutput m T Q (m * r)
  let A (r j : ℕ) := if j = 0 then P r * ((-1) ^ m * 3 * 2 ^ (2 * m - 3))
    else searchOutput m T Q (m * r + j)
  refine ⟨P, A, by simp [P, searchOutput], rfl, fun _ _ => ite_eq_left rfl, ?_, ?_⟩
  · intro r hr
    simp [A, P, (hm (Nat.zero_lt_of_lt hr)).ne', Nat.mul_succ]
  intro r hr j hj s hs
  have hi : m * r + j < m * R := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left m hr)
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left hj _
  have hin : incoming m T Q (m * r + j) = A r j := by
    have hd : m ∣ m * r + j ↔ j = 0 := by
      rw [Nat.dvd_add_right (Nat.dvd_mul_right m r), Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hj]
    unfold incoming rowInput A
    by_cases hz : j = 0
    · simp [hz, P]
    · rw [ite_eq_right (mt hd.mp hz), ite_eq_right hz]
  obtain ⟨t, _, _, ⟨v, hd, _, hz⟩, he⟩ := search_first (h _ hi)
  rw [hin] at hd
  have hv : v ≤ s := by
    by_contra! hlt
    exact hs ((pow_dvd_pow _ hlt).trans hd)
  unfold A
  rw [ite_eq_right (Nat.succ_ne_zero _), ← Nat.add_assoc, he]
  exact fun hd' => hz ((pow_dvd_pow _ (by omega : v + 4 + 1 ≤ s + 4 + 1)).trans hd')

/-- A shared trial table and its geometric identities for a character.
The output determinant is that of the same matrix used in the phase. -/
def ScoreSelection {Ω : Type*} (n : ℕ) (X : Ω → Fin (topOrder n - 1) → ℤ)
    (a : Fin (topOrder n - 1) → ℤ) : Prop :=
  ∃ (i : Fin (topOrder n - 1)) (B W : ℕ)
    (e : Fin B × (Fin (4 * (i.val + 2) - 3 + 1) → Fin (groups n) → ZMod 2) ≃ Ω × Fin (W + 1))
    (Q : Fin B → ℕ → ℕ → ℤ),
    let m := i.val + 2
    let R := groups n
    let T := n / (8 * m * R) / 2
    a i ≠ 0 ∧ ScoreMinors m R T Q ∧
    ∀ b, (∀ j < m * R, Found m T (Q b) j) →
      ∃ C : Matrix (Fin R) (Fin R) ℤ, C.det = searchOutput m T (Q b) (m * R) ∧
        ∀ u p, cube (fun x => radians (modulus n) a (X (e (b, x)).1)) (Fin.cons u p) =
          ∑ l, angle C (a i) (modulus n) u l *
            ∏ j : Fin (4 * m - 3), bitDiff ((p j).1 l, (p j).2 l)

/-- A score table produces both the switching data and the certified
matrix in the earlier conditional theorem. -/
theorem selection_of_scores {Ω : Type*} {n : ℕ} {X : Ω → Fin (topOrder n - 1) → ℤ}
    {a : Fin (topOrder n - 1) → ℤ} (h : ScoreSelection n X a) : Selection n X a := by
  obtain ⟨i, B, W, e, Q, hi, hm, hh⟩ := h
  let m := i.val + 2
  let R := groups n
  let T := n / (8 * m * R) / 2
  refine ⟨i, B, W, e, fun b => ¬ ∀ j < m * R, Found m T (Q b) j, hi, score_trials hm, ?_⟩
  intro b hb
  have hgood := not_not.mp hb
  obtain ⟨C, he, hc⟩ := hh b hgood
  refine ⟨C, ?_, hc⟩
  rw [he]
  exact score_path (fun _ => Nat.succ_pos _) hgood

/-- Event bound under the single-table search hypotheses. -/
theorem prescribed_of_scores {Ω : Type*} [Fintype Ω] {n : ℕ} (hlog : 80000 ≤ Real.log n)
    (X : Ω → Fin (topOrder n - 1) → ℤ)
    (hsel : ∀ a : Fin (topOrder n - 1) → ℤ, a ≠ 0 →
      (∀ i, |a i| < ((modulus n / 2 ^ (24 * topOrder n + 1) : ℕ) : ℤ)) → ScoreSelection n X a)
    (E : Finset Ω) (b : Fin (topOrder n - 1) → ℤ)
    (hE : ∀ ω ∈ E, ∀ i, X ω i ≡ b i [ZMOD (modulus n : ℤ)]) :
    (E.card : ℝ) / Fintype.card Ω ≤ Real.exp (-(Real.log n ^ 2 / 20000000)) :=
  prescribed_le hlog X (fun a ha hs => selection_of_scores (hsel a ha hs)) E b hE

end JonesBounds
