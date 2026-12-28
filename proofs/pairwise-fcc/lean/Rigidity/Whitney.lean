/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic
import Rigidity.Cube

/-!
# The Whitney covering lemma

We prove the Whitney decomposition of an open set `Ω ⊊ ℝⁿ` into dyadic cubes
(Lemma `lemmawhitneycover` of the lecture notes), see `Rigidity.Whitney.whitney_covering`.

The construction follows the notes: dyadic half-open cubes of side `2 ^ k` (`k : ℤ`) are
kept when they are maximal among the dyadic cubes whose centre has Euclidean distance at least
`n * (λ + 1) * r` from `Ωᶜ` (`r` the half side length).  The finite overlap property is proved
by a volume comparison.

## Main definitions and results

* `Rigidity.cube x r` (in `Rigidity.Cube`): the open cube `x + (-r, r)ⁿ` in `E n`.
* `Rigidity.Whitney.whitney_covering`: the Whitney covering lemma.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.Whitney

variable {n : ℕ}

/-! ### Dyadic cubes -/

/-- The half-open dyadic cube of side length `2 ^ k` and integer corner `m`
(in units of `2 ^ k`). -/
def dyd (k : ℤ) (m : Fin n → ℤ) : Set (E n) :=
  {y | ∀ i, (m i : ℝ) * 2 ^ k ≤ y i ∧ y i < ((m i : ℝ) + 1) * 2 ^ k}

/-- The centre of the dyadic cube `dyd k m`. -/
def dctr (k : ℤ) (m : Fin n → ℤ) : E n :=
  WithLp.toLp 2 fun i => ((m i : ℝ) + 1 / 2) * 2 ^ k

lemma dctr_apply (k : ℤ) (m : Fin n → ℤ) (i : Fin n) :
    dctr k m i = ((m i : ℝ) + 1 / 2) * 2 ^ k := rfl

lemma two_zpow_pos (k : ℤ) : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k

lemma cube_dctr_subset_dyd (k : ℤ) (m : Fin n → ℤ) :
    cube (dctr k m) (2 ^ k / 2) ⊆ dyd k m := by
  intro y hy i
  have := abs_lt.1 (hy i)
  rw [dctr_apply] at this
  constructor <;> nlinarith [this.1, this.2]

lemma dyd_subset_ccube_dctr (k : ℤ) (m : Fin n → ℤ) :
    dyd k m ⊆ ccube (dctr k m) (2 ^ k / 2) := by
  intro y hy i
  have := hy i
  rw [dctr_apply, abs_le]
  constructor <;> nlinarith [this.1, this.2]

lemma exists_mem_dyd (y : E n) (k : ℤ) : ∃ m, y ∈ dyd k m := by
  refine ⟨fun i => ⌊y i / 2 ^ k⌋, fun i => ?_⟩
  have hp := two_zpow_pos k
  have h1 := Int.floor_le (y i / 2 ^ k)
  have h2 := Int.lt_floor_add_one (y i / 2 ^ k)
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  exact ⟨h1, h2⟩

lemma dyd_unique {y : E n} {k : ℤ} {m m' : Fin n → ℤ}
    (h : y ∈ dyd k m) (h' : y ∈ dyd k m') : m = m' := by
  funext i
  have hp := two_zpow_pos k
  have a1 : (m i : ℝ) < m' i + 1 := by
    by_contra hc; push Not at hc
    nlinarith [(h i).1, (h' i).2]
  have a2 : (m' i : ℝ) < m i + 1 := by
    by_contra hc; push Not at hc
    nlinarith [(h' i).1, (h i).2]
  have b1 : m i < m' i + 1 := by exact_mod_cast a1
  have b2 : m' i < m i + 1 := by exact_mod_cast a2
  omega

lemma dyd_subset_parent (k : ℤ) (m : Fin n → ℤ) :
    dyd k m ⊆ dyd (k + 1) (fun i => m i / 2) := by
  intro y hy i
  have hp := two_zpow_pos k
  have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add₀ (by norm_num)]; simp [mul_comm]
  have h1 : 2 * (m i / 2) ≤ m i := by omega
  have h2 : m i ≤ 2 * (m i / 2) + 1 := by omega
  have h1' : (2 : ℝ) * ((m i / 2 : ℤ) : ℝ) ≤ m i := by exact_mod_cast h1
  have h2' : (m i : ℝ) ≤ 2 * ((m i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  rw [e]
  constructor <;> nlinarith [(hy i).1, (hy i).2]

lemma dyd_subset_of_le {k k' : ℤ} (hkk : k ≤ k') {m m' : Fin n → ℤ}
    {y : E n} (h : y ∈ dyd k m) (h' : y ∈ dyd k' m') :
    dyd k m ⊆ dyd k' m' := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, k' = k + t := ⟨k' - k, by ring⟩
  have hp := two_zpow_pos k
  have e : (2 : ℝ) ^ (k + t) = 2 ^ k * 2 ^ (t.toNat) := by
    rw [zpow_add₀ (by norm_num)]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hT : (0 : ℝ) < 2 ^ (t.toNat) := by positivity
  intro z hz i
  have g1 := (h' i).1
  have g2 := (h' i).2
  rw [e] at g1 g2
  have c1 : (m' i : ℝ) * 2 ^ t.toNat < m i + 1 := by
    by_contra hc; push Not at hc
    nlinarith [(h i).2, g1, mul_le_mul_of_nonneg_left hc hp.le]
  have c2 : (m i : ℝ) < (m' i + 1) * 2 ^ t.toNat := by
    by_contra hc; push Not at hc
    nlinarith [(h i).1, g2, mul_le_mul_of_nonneg_left hc hp.le]
  have d1 : m' i * 2 ^ t.toNat < m i + 1 := by exact_mod_cast c1
  have d2 : m i < (m' i + 1) * 2 ^ t.toNat := by exact_mod_cast c2
  have d1' : m' i * 2 ^ t.toNat ≤ m i := by omega
  have d2' : m i + 1 ≤ (m' i + 1) * 2 ^ t.toNat := by omega
  have f1 : (m' i : ℝ) * 2 ^ t.toNat ≤ m i := by exact_mod_cast d1'
  have f2 : (m i : ℝ) + 1 ≤ (m' i + 1) * 2 ^ t.toNat := by exact_mod_cast d2'
  rw [e]
  constructor
  · nlinarith [(hz i).1, mul_le_mul_of_nonneg_left f1 hp.le]
  · nlinarith [(hz i).2, mul_le_mul_of_nonneg_left f2 hp.le]

/-! ### Finite overlap -/

/-- Abstract finite overlap: pairwise disjoint cubes `cube (x j) (r j)` whose dilates through `y`
have radius comparable to `infDist y Ωᶜ` are boundedly many. -/
lemma card_le_of_overlap {ι : Type*} (Ω : Set (E n))
    (x : ι → E n) (r : ι → ℝ) (lam c : ℝ) (hlam : 1 < lam) (hc : 1 ≤ c)
    (hr : ∀ j, 0 < r j)
    (hdisj : ∀ j k, j ≠ k → Disjoint (cube (x j) (r j)) (cube (x k) (r k)))
    (hbd : ∀ j y, y ∈ cube (x j) (lam * r j) →
      r j / c ≤ Metric.infDist y Ωᶜ ∧ Metric.infDist y Ωᶜ ≤ c * r j)
    (y : E n) (F : Finset ι) (hF : ∀ j ∈ F, y ∈ cube (x j) (lam * r j)) :
    (F.card : ℝ) ≤ ((lam + 1) * c ^ 2) ^ n := by
  have hc0 : 0 < c := by linarith
  have hB : 0 ≤ ((lam + 1) * c ^ 2) ^ n := by positivity
  rcases F.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
  · simpa using hB
  set d := Metric.infDist y Ωᶜ with hd
  have hdpos : 0 < d := by
    have := (hbd j0 y (hF j0 hj0)).1
    have : 0 < r j0 / c := div_pos (hr j0) hc0
    linarith
  have hlow : ∀ j ∈ F, d / c ≤ r j := fun j hj => by
    have := (hbd j y (hF j hj)).2
    rw [div_le_iff₀ hc0]; linarith
  have hup : ∀ j ∈ F, r j ≤ c * d := fun j hj => by
    have := (hbd j y (hF j hj)).1
    rw [div_le_iff₀ hc0] at this; linarith
  set R := (lam + 1) * c * d with hR
  have hsub : ∀ j ∈ F, cube (x j) (r j) ⊆ cube y R := by
    intro j hj z hz i
    have h1 := hz i
    have h2 := hF j hj i
    have h3 := hup j hj
    have h4 : |z i - y i| ≤ |z i - x j i| + |x j i - y i| := by
      have := abs_add_le (z i - x j i) (x j i - y i); simpa using this
    rw [abs_sub_comm (x j i) (y i)] at h4
    have := hr j
    nlinarith
  have hvol : (F.card : ENNReal) * ENNReal.ofReal (2 * (d / c)) ^ n ≤
      ENNReal.ofReal (2 * R) ^ n := by
    calc (F.card : ENNReal) * ENNReal.ofReal (2 * (d / c)) ^ n
        = ∑ _j ∈ F, ENNReal.ofReal (2 * (d / c)) ^ n := by simp
      _ ≤ ∑ j ∈ F, volume (cube (x j) (r j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [volume_cube]
          gcongr
          exact hlow j hj
      _ = volume (⋃ j ∈ F, cube (x j) (r j)) := by
          rw [measure_biUnion_finset _ (fun j _ => measurableSet_cube _ _)]
          intro j _ k _ hjk
          exact hdisj j k hjk
      _ ≤ volume (cube y R) := measure_mono (iUnion₂_subset hsub)
      _ = ENNReal.ofReal (2 * R) ^ n := volume_cube y R
  have hdc : 0 < d / c := div_pos hdpos hc0
  have hRpos : 0 < R := by positivity
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have h2 : (F.card : ℝ) ≤ (2 * R) ^ n / (2 * (d / c)) ^ n := by
    rw [le_div_iff₀ (by positivity)]; exact hvol
  rw [← div_pow] at h2
  have : 2 * R / (2 * (d / c)) = (lam + 1) * c ^ 2 := by
    rw [hR]; field_simp
  rwa [this] at h2

/-! ### Selection of the Whitney cubes -/

section Selection

variable (Ω : Set (E n)) (lam : ℝ)

/-- A dyadic cube `dyd k m` is *good* if its centre is at distance at least
`n * (lam + 1) * r` from `Ωᶜ`, where `r = 2 ^ k / 2` is its half side length. -/
def Good (k : ℤ) (m : Fin n → ℤ) : Prop :=
  (n : ℝ) * (lam + 1) * (2 ^ k / 2) ≤ Metric.infDist (dctr k m) Ωᶜ

/-- A dyadic cube is *selected* if it is good and no strictly larger dyadic cube containing it
is good. -/
def Selected (k : ℤ) (m : Fin n → ℤ) : Prop :=
  Good Ω lam k m ∧ ∀ k', k < k' → ∀ m', dyd k m ⊆ dyd k' m' → ¬ Good Ω lam k' m'

variable {Ω lam}

lemma dist_le_of_mem_ccube {x y : E n} {R : ℝ} (hR : 0 ≤ R)
    (h : y ∈ ccube x R) : dist y x ≤ n * R := by
  rw [dist_eq_norm]
  refine norm_le_of_forall_abs_le _ hR fun i => ?_
  simpa using h i

lemma exists_selected (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hn : 0 < n) (hlam : 1 < lam)
    {y : E n} (hy : y ∈ Ω) :
    ∃ k m, y ∈ dyd k m ∧ Selected Ω lam k m := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set K : ℝ := n * (lam + 1) with hK
  have hKn : (n : ℝ) * lam ≤ K - n := by rw [hK]; nlinarith
  have hKpos : 0 < K := by rw [hK]; positivity
  let P : ℤ → Prop := fun k => ∃ m, y ∈ dyd k m ∧ Good Ω lam k m
  obtain ⟨z0, hz0⟩ := hne
  have hdpos : 0 < Metric.infDist y Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos ⟨z0, hz0⟩).1 (by simpa using hy)
  have hinh : ∃ k, P k := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hdpos (by positivity : 0 < K + n))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨-(N : ℤ), ?_⟩
    obtain ⟨m, hm⟩ := exists_mem_dyd y (-(N : ℤ))
    refine ⟨m, hm, ?_⟩
    have e : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2) ^ N := by simp
    have hp : (2 : ℝ) ^ (-(N : ℤ)) < Metric.infDist y Ωᶜ / (K + n) := by rw [e]; exact hN
    rw [lt_div_iff₀ (by positivity)] at hp
    have hp0 := two_zpow_pos (-(N : ℤ))
    have hdist := dist_le_of_mem_ccube (by positivity : (0 : ℝ) ≤ 2 ^ (-(N : ℤ)) / 2)
      (dyd_subset_ccube_dctr _ m hm)
    have := Metric.infDist_le_infDist_add_dist (x := y) (y := dctr (-(N : ℤ)) m) (s := Ωᶜ)
    unfold Good
    rw [← hK]
    nlinarith
  have hbdd : ∃ b : ℤ, ∀ k, P k → k ≤ b := by
    set D := dist y z0
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * D)
    refine ⟨N, fun k ⟨m, hm, hg⟩ => ?_⟩
    by_contra hk
    push Not at hk
    have hp0 := two_zpow_pos k
    have hdist := dist_le_of_mem_ccube (by positivity : (0 : ℝ) ≤ 2 ^ k / 2)
      (dyd_subset_ccube_dctr _ m hm)
    have h1 := Metric.infDist_le_dist_of_mem (x := dctr k m) hz0
    have h2 := dist_triangle (dctr k m) y z0
    rw [dist_comm (dctr k m) y] at h2
    unfold Good at hg
    rw [← hK] at hg
    have h3 : (N : ℝ) < 2 ^ k := by
      have : (2 : ℝ) ^ ((N : ℤ) + 1) ≤ 2 ^ k :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have h5 : (2 : ℝ) ^ ((N : ℤ) + 1) = 2 * 2 ^ N := by
        rw [zpow_add₀ (by norm_num)]; simp [mul_comm]
      linarith
    have hD : 0 ≤ D := dist_nonneg
    have hKn1 : 1 ≤ K - n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hKn1 (by positivity : (0 : ℝ) ≤ 2 ^ k / 2)]
  obtain ⟨k0, ⟨m0, hm0, hg0⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  refine ⟨k0, m0, hm0, hg0, fun k' hk' m' hsub hg' => ?_⟩
  have := hmax k' ⟨m', hsub hm0, hg'⟩
  omega

lemma selected_infDist_le {k : ℤ} {m : Fin n → ℤ} (hs : Selected Ω lam k m) :
    Metric.infDist (dctr k m) Ωᶜ ≤ (2 * (n * (lam + 1)) + n) * (2 ^ k / 2) := by
  have hp := two_zpow_pos k
  have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hng := hs.2 (k + 1) (by omega) (fun i => m i / 2) (dyd_subset_parent k m)
  unfold Good at hng
  push Not at hng
  have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add₀ (by norm_num)]; simp [mul_comm]
  have hdist : dist (dctr k m) (dctr (k + 1) (fun i => m i / 2)) ≤ n * (2 ^ k / 2) := by
    refine dist_le_of_mem_ccube (by positivity) fun i => ?_
    rw [dctr_apply, dctr_apply, e]
    have h1 : 2 * (m i / 2) ≤ m i := by omega
    have h2 : m i ≤ 2 * (m i / 2) + 1 := by omega
    have h1' : (2 : ℝ) * ((m i / 2 : ℤ) : ℝ) ≤ m i := by exact_mod_cast h1
    have h2' : (m i : ℝ) ≤ 2 * ((m i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h2
    have : ((m i : ℝ) + 1 / 2) * 2 ^ k - (((m i / 2 : ℤ) : ℝ) + 1 / 2) * (2 * 2 ^ k)
        = ((m i : ℝ) - 2 * ((m i / 2 : ℤ) : ℝ) - 1 / 2) * 2 ^ k := by ring
    have hu : |(m i : ℝ) - 2 * ((m i / 2 : ℤ) : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [this, abs_mul, abs_of_pos hp]
    nlinarith
  have := Metric.infDist_le_infDist_add_dist (x := dctr k m)
    (y := dctr (k + 1) (fun i => m i / 2)) (s := Ωᶜ)
  rw [e] at hng
  nlinarith

end Selection

/-! ### The Whitney covering lemma -/

/-- **Whitney covering lemma.**  Let `n ≥ 1` and `lam > 1`.  There are constants `c ≥ 1` and
`C : ℕ`, depending only on `n` and `lam`, such that every open `Ω ⊆ ℝⁿ` with `Ω ≠ ℝⁿ` admits a
countable family of cubes `q j = x j + (-r j, r j)ⁿ`, `Q j = x j + (-lam * r j, lam * r j)ⁿ`
with `r j > 0` such that

* `Ω = ⋃ j, closure (q j) = ⋃ j, closure (Q j)`;
* each point lies in at most `C` of the cubes `Q j`;
* if `y ∈ Q j`, then `r j / c ≤ dist(y, Ωᶜ) ≤ c * r j`;
* the cubes `q j` are pairwise disjoint.

(The distance to `∂Ω` in the notes equals the distance to `Ωᶜ` for points of `Ω`.) -/
theorem whitney_covering [NeZero n] (lam : ℝ) (hlam : 1 < lam) :
    ∃ (c : ℝ) (C : ℕ), 1 ≤ c ∧ ∀ Ω : Set (E n), IsOpen Ω → Ωᶜ.Nonempty →
      ∃ (ι : Type) (_ : Countable ι) (x : ι → E n) (r : ι → ℝ),
        (∀ j, 0 < r j) ∧
        Ω = ⋃ j, closure (cube (x j) (r j)) ∧
        Ω = ⋃ j, closure (cube (x j) (lam * r j)) ∧
        (∀ y, {j | y ∈ cube (x j) (lam * r j)}.Finite ∧
          {j | y ∈ cube (x j) (lam * r j)}.ncard ≤ C) ∧
        (∀ j y, y ∈ cube (x j) (lam * r j) →
          r j / c ≤ Metric.infDist y Ωᶜ ∧ Metric.infDist y Ωᶜ ≤ c * r j) ∧
        (∀ j k, j ≠ k → Disjoint (cube (x j) (r j)) (cube (x k) (r k))) := by
  have hn : 0 < n := Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := 3 * n * (lam + 1) with hc_def
  have hc : 1 ≤ c := by rw [hc_def]; nlinarith
  refine ⟨c, ⌈((lam + 1) * c ^ 2) ^ n⌉₊, hc, ?_⟩
  intro Ω hΩ hne
  refine ⟨{p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2}, inferInstance,
    fun j => dctr j.1.1 j.1.2, fun j => 2 ^ j.1.1 / 2, ?_⟩
  have hr : ∀ j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2}, 0 < (2 : ℝ) ^ j.1.1 / 2 :=
    fun j => by have := two_zpow_pos j.1.1; positivity
  -- distance estimates
  have hbd : ∀ (j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2}) y,
      y ∈ cube (dctr j.1.1 j.1.2) (lam * (2 ^ j.1.1 / 2)) →
      (2 : ℝ) ^ j.1.1 / 2 / c ≤ Metric.infDist y Ωᶜ ∧
        Metric.infDist y Ωᶜ ≤ c * (2 ^ j.1.1 / 2) := by
    intro j y hy
    have hR := hr j
    have hdist := dist_le_of_mem_ccube (by positivity : (0 : ℝ) ≤ lam * (2 ^ j.1.1 / 2))
      (cube_subset_ccube _ _ hy)
    have hlo : (n : ℝ) * (lam + 1) * (2 ^ j.1.1 / 2) ≤ Metric.infDist (dctr j.1.1 j.1.2) Ωᶜ :=
      j.2.1
    have hhi := selected_infDist_le j.2
    have h1 := Metric.infDist_le_infDist_add_dist (x := dctr j.1.1 j.1.2) (y := y) (s := Ωᶜ)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := dctr j.1.1 j.1.2) (s := Ωᶜ)
    rw [dist_comm] at h1
    constructor
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [hc_def]
      nlinarith
  have hdisj : ∀ j k : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2}, j ≠ k →
      Disjoint (cube (dctr j.1.1 j.1.2) (2 ^ j.1.1 / 2))
        (cube (dctr k.1.1 k.1.2) (2 ^ k.1.1 / 2)) := by
    rintro ⟨⟨a, m⟩, hj⟩ ⟨⟨b, m'⟩, hk⟩ hjk
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have z1 := cube_dctr_subset_dyd _ _ hz1
    have z2 := cube_dctr_subset_dyd _ _ hz2
    simp only at z1 z2 hj hk
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hj.2 b hab m' (dyd_subset_of_le hab.le z1 z2) hk.1
    · exact hjk (by simp [dyd_unique z1 z2])
    · exact hk.2 a hab m (dyd_subset_of_le hab.le z2 z1) hj.1
  have hQ : ∀ j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2},
      closure (cube (dctr j.1.1 j.1.2) (lam * (2 ^ j.1.1 / 2))) ⊆ Ω := by
    intro j y hy
    have hR := hr j
    have hdist := dist_le_of_mem_ccube (by positivity : (0 : ℝ) ≤ lam * (2 ^ j.1.1 / 2))
      (closure_cube_subset _ _ hy)
    have hlo : (n : ℝ) * (lam + 1) * (2 ^ j.1.1 / 2) ≤ Metric.infDist (dctr j.1.1 j.1.2) Ωᶜ :=
      j.2.1
    by_contra hyΩ
    have := Metric.infDist_le_dist_of_mem (x := dctr j.1.1 j.1.2) (s := Ωᶜ) hyΩ
    rw [dist_comm] at this
    nlinarith
  have hcov : Ω ⊆ ⋃ j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2},
      closure (cube (dctr j.1.1 j.1.2) (2 ^ j.1.1 / 2)) := by
    intro y hy
    obtain ⟨k, m, hym, hs⟩ := exists_selected hΩ hne hn hlam hy
    refine mem_iUnion.2 ⟨⟨(k, m), hs⟩, ?_⟩
    exact ccube_subset_closure_cube _ (hr ⟨(k, m), hs⟩) (dyd_subset_ccube_dctr k m hym)
  have hmono : ∀ j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2},
      cube (dctr j.1.1 j.1.2) (2 ^ j.1.1 / 2) ⊆ cube (dctr j.1.1 j.1.2) (lam * (2 ^ j.1.1 / 2)) :=
    fun j => cube_mono _ (by nlinarith [hr j])
  have hq : Ω = ⋃ j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2},
      closure (cube (dctr j.1.1 j.1.2) (2 ^ j.1.1 / 2)) :=
    Set.Subset.antisymm hcov (iUnion_subset fun j => (closure_mono (hmono j)).trans (hQ j))
  refine ⟨hr, hq, ?_, ?_, hbd, hdisj⟩
  · refine Set.Subset.antisymm ?_ (iUnion_subset hQ)
    exact hq.subset.trans (iUnion_mono fun j => closure_mono (hmono j))
  · intro y
    have hfin : ∀ F : Finset {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2},
        (∀ j ∈ F, y ∈ cube (dctr j.1.1 j.1.2) (lam * (2 ^ j.1.1 / 2))) →
        (F.card : ℝ) ≤ ((lam + 1) * c ^ 2) ^ n := fun F hF =>
      card_le_of_overlap Ω _ _ lam c hlam hc hr hdisj hbd y F hF
    have hfin' : {j : {p : ℤ × (Fin n → ℤ) // Selected Ω lam p.1 p.2} |
        y ∈ cube (dctr j.1.1 j.1.2) (lam * (2 ^ j.1.1 / 2))}.Finite := by
      by_contra hinf
      obtain ⟨F, hF, hcard⟩ :=
        Set.Infinite.exists_subset_card_eq hinf (⌈((lam + 1) * c ^ 2) ^ n⌉₊ + 1)
      have := hfin F fun j hj => hF hj
      rw [hcard] at this
      have h2 := Nat.le_ceil (((lam + 1) * c ^ 2) ^ n)
      push_cast at this
      linarith
    refine ⟨hfin', ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin']
    have := hfin hfin'.toFinset fun j hj => by simpa using hj
    have h2 := Nat.le_ceil (((lam + 1) * c ^ 2) ^ n)
    exact_mod_cast this.trans h2

end Rigidity.Whitney
