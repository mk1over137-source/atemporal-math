module

public import FccDescend
public import FccQuant
public import FccMeshParent
public import FccPacking

/-! P11. A finite increasing sequence of sets where one rigid fit is
accurate must stabilize at two consecutive tolerances. At that tolerance
the good set is closed under propagation through every unit face. -/

@[expose] public section

open Finset Metric

namespace Fcc

/-- Closeness on a unit triangle controls a pair of proper rigid motions
in the ball of radius two at its first vertex. -/
def triangleBound (K : ℝ) : Prop :=
  ∀ (R S : OrthogonalMap) (p q a b c z : Point) (d : ℝ),
    isRotation R → isRotation S → dist b a = 1 → dist c a = 1 → dist b c = 1 →
    dist z a ≤ 2 → dist (p + R a) (q + S a) ≤ d → dist (p + R b) (q + S b) ≤ d →
    dist (p + R c) (q + S c) ≤ d → dist (p + R z) (q + S z) ≤ K * d

/-- All ideal cells in the matched domain have proper fits with the same tolerance. -/
def fitsWithin (σ : ℤ → Fin 3) (v : Point → Point) (e : ℝ) : Prop :=
  ∀ F : Finset Point, unitCell F → (F : Set Point) ⊆ barlow σ ∩ closedBall 0 9 →
    ∃ (R : OrthogonalMap) (p : Point), isRotation R ∧ ∀ z ∈ F, dist (v z) (p + R z) ≤ e

/-- Uniform cardinal bound on any rooted patch used by rawPatch. -/
theorem domainBound : ∃ N : ℕ, ∀ (σ : ℤ → Fin 3) (P : Finset Point),
    stacking σ → (P : Set Point) ⊆ barlow σ ∩ closedBall 0 13 → P.card ≤ N := by
  obtain ⟨C, _, h⟩ := packingProof.1
  obtain ⟨N, hn⟩ := exists_nat_gt (C * (1 + 13) ^ 3)
  refine ⟨N, ?_⟩
  intro σ P hs hp
  have hy : spaced (P : Set Point) := by
    intro x hx y hy hne
    rcases barlowGap hs.2 (hp hx).1 (hp hy).1 hne with he | he
    · rw [he]; norm_num
    exact le_trans (Real.le_sqrt_of_sq_le (by norm_num)) he
  have ha : (P : Set Point) ∩ closedBall 0 13 = P :=
    Set.inter_eq_self_of_subset_left fun _ hz => (hp hz).2
  have hcard := (h P hy 0 13 (by norm_num)).2.trans hn.le
  rw [ha, Set.ncard_coe_finset] at hcard
  exact_mod_cast hcard

private theorem stableLevel {P : Finset Point} {N : ℕ} (hp : P.card ≤ N)
    (E : ℕ → Set Point) (hm : ∀ n, E n ⊆ E (n + 1)) :
    ∃ n ≤ N, ∀ z ∈ P, z ∈ E (n + 1) → z ∈ E n := by
  classical
  let S := fun n => P.filter (· ∈ E n)
  by_contra! h
  have ht (n : ℕ) (hn : n ≤ N) : (S n).card < (S (n + 1)).card := by
    apply card_lt_card
    obtain ⟨z, hz, hz', he⟩ := h n hn
    exact ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hm n (mem_filter.mp hx).2⟩,
      fun hh => he (mem_filter.mp (hh (mem_filter.mpr ⟨hz, hz'⟩))).2⟩
  have hs : ∀ n ≤ N + 1, n ≤ (S n).card := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      exact (ih (by omega)).trans_lt (ht n (by omega))
  exact (Nat.not_succ_le_self N) ((hs _ le_rfl).trans ((card_le_card
    (show S (N + 1) ⊆ P from filter_subset _ _)).trans hp))

private theorem faceStep {K e d : ℝ} (ht : triangleBound K) (hed : e ≤ d)
    {σ : ℤ → Fin 3} {v : Point → Point} (h : fitsWithin σ v e)
    {R : OrthogonalMap} {p : Point} (hr : isRotation R)
    {F : Finset Point} (hf : unitCell F) (hs : (F : Set Point) ⊆ barlow σ ∩ closedBall 0 9)
    {a b c z : Point} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hz : z ∈ F)
    (hba : dist b a = 1) (hca : dist c a = 1) (hbc : dist b c = 1)
    (h₁ : dist (v a) (p + R a) ≤ d) (h₂ : dist (v b) (p + R b) ≤ d)
    (h₃ : dist (v c) (p + R c) ≤ d) :
    dist (v z) (p + R z) ≤ (1 + 2 * K) * d := by
  obtain ⟨S, q, hS, hx⟩ := h F hf hs
  have hg (w : Point) (hw : w ∈ F) (hy : dist (v w) (p + R w) ≤ d) :
      dist (q + S w) (p + R w) ≤ 2 * d := by
    refine (dist_triangle _ (v w) _).trans ?_
    rw [dist_comm _ (v w)]
    linarith only [hx w hw, hed, hy]
  have hd : dist z a ≤ 2 :=
    (parentDiameter hf hz ha).trans (Real.sqrt_le_iff.mpr (by norm_num))
  have he := ht S R q p a b c z _ hS hr hba hca hbc hd
    (hg a ha h₁) (hg b hb h₂) (hg c hc h₃)
  refine (dist_triangle _ (q + S z) _).trans ?_
  linarith only [he, hx z hz, hed]

/-- Increase the tolerance at most N times, independently of the stacking.
A stable level is closed under all cells, including ones at its boundary. -/
theorem stableFit {σ : ℤ → Fin 3} {P : Finset Point} {N : ℕ} (hn : P.card ≤ N)
    (hp : barlow σ ∩ closedBall 0 12 ⊆ P)
    {K e : ℝ} (hk : 1 ≤ K) (ht : triangleBound K) (he : 0 ≤ e)
    {v : Point → Point} (h : fitsWithin σ v e)
    {R : OrthogonalMap} (hr : isRotation R) (p : Point) :
    ∃ J : Set Point, growClosed σ J ∧
      (∀ z, dist (v z) (p + R z) ≤ e → z ∈ J) ∧
      ∀ z ∈ J, dist (v z) (p + R z) ≤ (1 + 2 * K) ^ N * e := by
  let d := fun n : ℕ => (1 + 2 * K) ^ n * e
  let E := fun n => {z : Point | dist (v z) (p + R z) ≤ d n}
  have hm : Monotone d := fun _ _ hle =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 2 * K) hle) he
  obtain ⟨n, hn', hs⟩ := stableLevel hn E fun m _ hx => le_trans hx (hm (Nat.le_succ m))
  have hed : e ≤ d n := by simpa [d] using hm (Nat.zero_le n)
  refine ⟨E n, ?_, fun _ hh => hh.trans hed, fun _ hh => le_trans hh (hm hn')⟩
  rintro F hF hsub ⟨a, ha, b, hb, c, hc, h₁, h₂, h₃, hba, hca, hbc⟩ z hz
  apply hs z (hp ⟨(hsub hz).1, closedBall_subset_closedBall (by norm_num) (hsub hz).2⟩)
  change dist (v z) (p + R z) ≤ (1 + 2 * K) ^ (n + 1) * e
  rw [pow_succ', mul_assoc]
  exact faceStep ht hed h hr hF hsub ha hb hc hz hba hca hbc h₁ h₂ h₃

end Fcc
