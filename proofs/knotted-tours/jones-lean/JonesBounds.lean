/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import JonesCost
import JonesSampling
import JonesPath
import JonesFejer

/-!
# From difference identities to an upper bound for any prescribed value

A balanced relabelling of the experiment exposes a cube of independent bits.
The algebraic hypotheses concern its mixed differences and a determinant.
No bound on a characteristic function is assumed.
-/

open Finset Matrix JonesOrder JonesFejer
open scoped Real BigOperators

noncomputable section

namespace JonesBounds

/-- The integer character angle, in radians. -/
def radians {D : ℕ} (q : ℕ) (a x : Fin D → ℤ) : ℝ :=
  2 * π / (q : ℝ) * ↑(∑ i, a i * x i)

/-- An exact identity on the auxiliary bits for each successful selection. -/
def Good {R d : ℕ} (q m : ℕ) (A : ℤ)
    (f : (Fin (d + 1) → Fin R → ZMod 2) → ℝ) : Prop :=
  ∃ C : Matrix (Fin R) (Fin R) ℤ, PathCertificate m R C.det ∧
    ∀ u p, cube f (Fin.cons u p) =
      ∑ i, angle C A q u i * ∏ j : Fin d, bitDiff ((p j).1 i, (p j).2 i)

/-- Combining the successful selections with a bound for the exceptional fraction. -/
theorem split_le {Ω : Type*} [Fintype Ω] {D R d m k s q : ℕ}
    (X : Ω → Fin D → ℤ) (a : Fin D → ℤ) (i : Fin D)
    (ha : a i ≠ 0) (hs : |a i| < 2 ^ k) (hd : 0 < d) (hq : q = 2 ^ (24 * m + 1 + k))
    {B : ℕ} (pick : Fin B → (Fin (d + 1) → Fin R → ZMod 2) → Ω)
    (hbal : ∀ g : Ω → ℂ, (𝔼 ω, g ω) = 𝔼 b, 𝔼 x, g (pick b x))
    (bad : Fin B → Prop) [DecidablePred bad]
    (hid : ∀ b, ¬ bad b → Good (d := d) q m (a i) (fun x => radians q a (X (pick b x))))
    {ε : ℝ} (he : 0 ≤ ε) (herr : (#{b | bad b} : ℝ) / B ≤ ε / 2)
    (hc : cost R m s d q ≤ (ε / 2) ^ (2 ^ (d + 1) : ℕ)) :
    ‖∑ ω, phase q a (X ω)‖ ≤ Fintype.card Ω * ε := by
  let f := fun b x => radians q a (X (pick b x))
  let w := fun b => ‖𝔼 x, wave (f b x)‖
  have hu (b) : w b ≤ 1 := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    simp [wave, Complex.norm_exp_ofReal_mul_I]
  have hg (b) (hb : ¬ bad b) : w b ≤ ε / 2 := by
    obtain ⟨C, hC, hcube⟩ := hid b hb
    rw [← Fintype.card_fin R] at hc
    apply le_of_pow_le_pow_left₀ (by positivity : (2 ^ (d + 1) : ℕ) ≠ 0) (by positivity)
    subst q
    exact (conditional_le C (m := m) s hd (by simpa using path_det hC) ha hs (f b) hcube).trans hc
  have ht : ‖𝔼 ω, phase q a (X ω)‖ ≤ ε := by
    rw [hbal]
    refine (RCLike.norm_expect_le (K := ℂ)).trans ((except_le w bad (by positivity) hu hg).trans ?_)
    rw [Fintype.card_fin]
    linarith
  cases isEmpty_or_nonempty Ω with
  | inl => simp
  | inr h =>
    rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity), mul_comm ε] at ht
    exact ht

/-- The short interval at order M is short enough at every selected order. -/
theorem short_at_order {M m l : ℕ} (hm : m ≤ M)
    {A : ℤ} (hA : |A| < ((2 ^ l / 2 ^ (24 * M + 1) : ℕ) : ℤ)) :
    ∃ k : ℕ, 2 ^ l = (2 : ℕ) ^ (24 * m + 1 + k) ∧ |A| < 2 ^ k := by
  have hH : 0 < 2 ^ l / 2 ^ (24 * M + 1) := by
    exact_mod_cast (abs_nonneg A).trans_lt hA
  have hle : 24 * M + 1 ≤ l := by
    by_contra! h
    have hh : (2 : ℕ) ^ l < 2 ^ (24 * M + 1) := pow_lt_pow_right₀ (by decide) h
    exact (Nat.div_eq_of_lt hh).not_gt hH
  refine ⟨l - (24 * m + 1), congrArg (fun j => (2 : ℕ) ^ j) (by omega), ?_⟩
  rw [Nat.pow_div hle (by decide), Nat.cast_pow, Nat.cast_ofNat] at hA
  exact hA.trans_le (pow_le_pow_right₀ (by decide) (by omega))

/-- Largest order of the expansion. -/
def topOrder (n : ℕ) : ℕ := ⌊Real.log n / 20000⌋₊

/-- The common dyadic modulus. -/
def modulus (n : ℕ) : ℕ := 2 ^ ⌊Real.log n / Real.log 2 / 200⌋₊

/-- Number of selected groups. -/
def groups (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊

/-- Combinatorial input for one nonzero character. B indexes the initial
permutation and unused bits. The reversible encoding retains the original
randomizing bits in its second output, so uniformity follows by counting. -/
def Selection {Ω : Type*} (n : ℕ) (X : Ω → Fin (topOrder n - 1) → ℤ)
    (a : Fin (topOrder n - 1) → ℤ) : Prop :=
  ∃ (i : Fin (topOrder n - 1)) (B W : ℕ)
    (e : Fin B × (Fin (4 * (i.val + 2) - 3 + 1) → Fin (groups n) → ZMod 2) ≃ Ω × Fin (W + 1))
    (bad : Fin B → Prop),
    a i ≠ 0 ∧ MinorTrials n (i.val + 2) (groups n) bad ∧
    ∀ b, ¬ bad b → Good (d := 4 * (i.val + 2) - 3) (modulus n) (i.val + 2) (a i)
      (fun x => radians (modulus n) a (X (e (b, x)).1))

/-- Uniform short-frequency estimate under the selection and difference hypotheses. -/
theorem bias_le {Ω : Type*} [Fintype Ω] {n : ℕ} (hlog : 80000 ≤ Real.log n)
    (X : Ω → Fin (topOrder n - 1) → ℤ) (a : Fin (topOrder n - 1) → ℤ)
    (hsmall : ∀ i, |a i| < ((modulus n / 2 ^ (24 * topOrder n + 1) : ℕ) : ℤ))
    (hw : Selection n X a) :
    ‖∑ ω, phase (modulus n) a (X ω)‖ ≤
      Fintype.card Ω * Real.exp (-((n : ℝ) ^ (1 / 40 : ℝ))) := by
  classical
  have hn : 0 < (n : ℝ) := by
    have hn0 : n ≠ 0 := by intro h; norm_num [h] at hlog
    positivity
  obtain ⟨i, B, W, e, bad, ha, hist, hid⟩ := hw
  let m := i.val + 2
  have hm : m ≤ topOrder n := by unfold m; omega
  have hm' : (m : ℝ) ≤ Real.log n / 20000 :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith))
  obtain ⟨k, hq, hs⟩ := short_at_order hm (hsmall i)
  have hwins := window_bound (minor_history hist) hlog hm' rfl
  rw [Fintype.card_fin] at hwins
  have hcost := cost_le (R := groups n) (q := modulus n) hn hlog rfl hm'
    (s := ⌊(groups n : ℝ) / (100 * Real.log n)⌋₊) rfl rfl
  exact split_le X a i ha hs (by omega) hq (fun b x => (e (b, x)).1) (balanced e)
    bad hid (by positivity) hwins hcost

/-- Every event forcing a prescribed residue vector has this probability bound.
For the knot application the event is a fixed polynomial or knot type. -/
theorem prescribed_le {Ω : Type*} [Fintype Ω] {n : ℕ} (hlog : 80000 ≤ Real.log n)
    (X : Ω → Fin (topOrder n - 1) → ℤ)
    (hsel : ∀ a : Fin (topOrder n - 1) → ℤ, a ≠ 0 →
      (∀ i, |a i| < ((modulus n / 2 ^ (24 * topOrder n + 1) : ℕ) : ℤ)) → Selection n X a)
    (E : Finset Ω) (b : Fin (topOrder n - 1) → ℤ)
    (hE : ∀ ω ∈ E, ∀ i, X ω i ≡ b i [ZMOD (modulus n : ℤ)]) :
    (E.card : ℝ) / Fintype.card Ω ≤ Real.exp (-(Real.log n ^ 2 / 20000000)) := by
  have hn : 0 < (n : ℝ) := by
    have hn0 : n ≠ 0 := by intro h; norm_num [h] at hlog
    positivity
  have hw := width_ge hn hlog
  have hH : 0 < modulus n / 2 ^ (24 * topOrder n + 1) := by
    exact_mod_cast (Real.rpow_pos_of_pos hn _).trans_le hw
  have hj := joint_le X (modulus n) hH b (Real.exp_pos _).le
    (fun a ha hs => bias_le hlog X a hs (hsel a ha hs))
  refine le_trans ?_ (hj.trans (log_sq_rate hn (by linarith) (dimension_ge hlog) hw le_rfl))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, hE ω hω⟩)

end JonesBounds
