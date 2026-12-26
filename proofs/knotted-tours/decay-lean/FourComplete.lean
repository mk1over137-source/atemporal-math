/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/


import FourTour
import AdjacentEstimate

/-! # Conditional decay laws at every size and frequency

Here φ is any family of complex numbers of modulus at most one. The
representations are hypotheses on these numbers. No tour, diagram or knot
invariant is defined in this project.
-/
open Trigap
open scoped BigOperators
namespace FourWalk

/-- A bounded scale costs only a constant in the prefactor. Above this
threshold the size exceeds N and at least one group is available. -/
private theorem extend_decay {p a C d : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hC : 0 < C) (hd : 0 < d) (N : ℕ) (u : ℝ → ℝ) (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ n t, ‖φ n t‖ ≤ 1)
    (he : ∀ n t, N ≤ n → 0 < n → 0 < |u t - (round (u t) : ℝ)| →
      0 < ⌊a * ((n:ℝ)^2 * |u t - (round (u t) : ℝ)|) ^ p⌋₊ →
      ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |u t - (round (u t) : ℝ)|) ^ p)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ n t,
      ‖φ n t‖ ≤ A * Real.exp (-c * ((n:ℝ)^2 * |u t - (round (u t) : ℝ)|) ^ p) := by
  let B := max (((N:ℝ)^2)^p) (1/a)
  refine ⟨max C (Real.exp (d * B)), d, lt_max_of_lt_left hC, hd, ?_⟩
  intro n t
  let y := ((n:ℝ)^2 * |u t - (round (u t) : ℝ)|) ^ p
  rcases le_or_gt y B with h | h
  · refine (hφ n t).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left h hd.le]
  have hl : ((N:ℝ)^2)^p < y := lt_of_le_of_lt (le_max_left _ _) h
  have hr : 1/a < y := lt_of_le_of_lt (le_max_right _ _) h
  have hn : N < n := by
    by_contra! h'
    apply hl.not_ge
    refine Real.rpow_le_rpow (by positivity) ?_ hp.le
    exact (mul_le_of_le_one_right (sq_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h') 2)
  have ht : 0 < |u t - (round (u t) : ℝ)| := by
    by_contra! h'
    have hy : y = 0 := by simp only [y, le_antisymm h' (abs_nonneg _), mul_zero,
      Real.zero_rpow hp.ne']
    exact (show 0 < 1/a by positivity).not_ge (hy ▸ hr.le)
  have hg : 0 < ⌊a * y⌋₊ := Nat.floor_pos.mpr (by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hr).le)
  exact (he n t hn.le (by omega) ht hg).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- The complex number z is a finite average of phases of four-window expansions,
with the stated group count, width and exceptional cost. This is a condition on z
alone. The manuscript proves it for the characteristic function of straight tours. -/
def TourWindows (c : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (g m : ℕ)
      (f : Ω → Input g m → ℝ) (bad : Ω → ℝ),
    g = ⌊((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/22:ℝ)⌋₊ ∧
    m = width |t - (round t:ℝ)| ∧ (∀ w, 0 ≤ bad w) ∧
    (∀ w, Expansion 1 (f w) ∨ 1 ≤ bad w) ∧
    (𝔼 w, bad w) ≤ 4*(g:ℝ)*Real.exp (-c*n/(g:ℝ)^10) ∧
    z = 𝔼 w, 𝔼 x, phase (t * f w x)

/-- The exponent 1/22 if the representation holds as soon as one group is available,
that is from n²‖t‖ = 1 on, for sizes at least N. The manuscript supplies it only
above a large absolute constant. Use `all_tours_large` in `FourLarge` there. -/
theorem all_tours {c : ℝ} (hc : 0 < c) (N : ℕ) (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ n t, ‖φ n t‖ ≤ 1)
    (hw : ∀ n t, N ≤ n → 0 < n → 0 < |t - (round t:ℝ)| →
      0 < ⌊((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/22:ℝ)⌋₊ →
      TourWindows c n t (φ n t)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n t,
      ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/22:ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := tour_decay hc
  refine extend_decay (p := 1/22) (by norm_num) zero_lt_one hC hd N (fun t => t) φ hφ ?_
  intro n t hn hp ht hg
  rw [one_mul] at hg
  obtain ⟨Ω,hΩ,ne,g,m,f,bad,hx,hm,hb,hf,hcost,he⟩ := hw n t hn hp ht hg
  rw [he]
  exact h hp ht hm (by rw [hx]; exact hg) hx f bad hb hf hcost

/-- Independent groups control the distance at the multiplied frequency.
No experiment is needed in the zero-group or resonant cases. -/
theorem all_independent {b₀ : ℝ} (hb₀ : 0 < b₀) (b : ℝ) (N : ℕ) (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ n t, ‖φ n t‖ ≤ 1)
    (hw : ∀ n t, N ≤ n → 0 < n → 0 < |b*t - (round (b*t):ℝ)| →
      0 < ⌊b₀ * ((n:ℝ)^2 * |b*t - (round (b*t):ℝ)|) ^ (1/6:ℝ)⌋₊ →
      Adjacency.Windows b₀ b n t (φ n t)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n t,
      ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |b*t - (round (b*t):ℝ)|) ^ (1/6:ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := independent_diagrams hb₀
  refine extend_decay (p := 1/6) (by norm_num) hb₀ hC hd N (fun t => b*t) φ hφ ?_
  intro n t hn hp ht hg
  obtain ⟨Ω,hΩ,ne,g,k,m,f,bad,hx,hk,hm,hb,hf,he⟩ := hw n t hn hp ht hg
  rw [he]
  exact h ht hp hx hk hm f bad hb hf

/-- The exponent 1/6 for independent groups of multiplier one. The manuscript
applies it to grid diagrams. -/
theorem all_grids {b₀ : ℝ} (hb₀ : 0 < b₀) (N : ℕ) (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ n t, ‖φ n t‖ ≤ 1)
    (hw : ∀ n t, N ≤ n → 0 < n → 0 < |t - (round t:ℝ)| →
      0 < ⌊b₀ * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/6:ℝ)⌋₊ →
      Adjacency.Windows b₀ 1 n t (φ n t)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n t,
      ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/6:ℝ)) := by
  simpa only [one_mul] using all_independent hb₀ 1 N φ hφ (by simpa only [one_mul] using hw)

/-- The exponent 1/6 at the original frequency from both representations. The
manuscript applies it to petal diagrams. The adjacent-pair estimate
controls the resonances of the four-window experiment with multiplier 16. -/
theorem all_petals {ρ b₀ : ℝ} (hρ : 0 < ρ) (hb₀ : 0 < b₀) (N : ℕ) (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ n t, ‖φ n t‖ ≤ 1)
    (hr : ∀ n t, N ≤ n → 0 < n → 0 < |t - (round t:ℝ)| →
      0 < ⌊b₀ * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/6:ℝ)⌋₊ →
      Adjacency.RankExperiment ρ n t (φ n t))
    (hw : ∀ n t, N ≤ n → 0 < n → 0 < |16*t - (round (16*t):ℝ)| →
      0 < ⌊b₀ * ((n:ℝ)^2 * |16*t - (round (16*t):ℝ)|) ^ (1/6:ℝ)⌋₊ →
      Adjacency.Windows b₀ 16 n t (φ n t)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n t,
      ‖φ n t‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |t - (round t:ℝ)|) ^ (1/6:ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := all_independent hb₀ 16 N φ hφ hw
  have hp : 0 < max 2 C := lt_max_of_lt_right hC
  obtain ⟨A,a,hA,ha,hf⟩ := Adjacency.fold_decay hp (lt_min hρ hd)
  refine extend_decay (p := 1/6) (by norm_num) hb₀ hA ha N (fun t => t) φ hφ ?_
  intro n t hn hn' ht hg
  apply hf hn'
  · refine (Adjacency.rank_bound hρ (hr n t hn hn' ht hg)).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n)) (sq_nonneg _)
  · intro _
    refine (h n t).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)

end FourWalk
