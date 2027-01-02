/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularTest
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

/-!
# Symmetric polynomial approximation in the Euler graph
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Filter NormedSpace

/-- Uniform boundary functions on the n-torus. -/
abbrev Boundary (n : ℕ) := C(Fin n → Circle, ℂ)

/-- Polynomial evaluation as a continuous function. -/
def ev : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Boundary n :=
  { toFun := fun p => ⟨val p, val_cont p⟩
    map_one' := by ext1; simp [val]
    map_mul' := by intros; ext1; simp [val]
    map_zero' := by ext1; simp [val]
    map_add' := by intros; ext1; simp [val]
    commutes' := by
      intro c
      ext1 x
      change eval _ (algebraMap ℂ (MvPolynomial (Fin n) ℂ) c) = c
      rw [MvPolynomial.algebraMap_eq, eval_C] }

/-- Sum the angular derivatives over all coordinates. -/
def total (p : MvPolynomial (Fin n) ℂ) := ∑ i, X i * pderiv i p

/-- A polynomial invariant under every transposition. -/
def Sym (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ i j, rename (Equiv.swap i j) p = p

/-- A function and its Euler derivative, approximated uniformly by the
same symmetric polynomials. -/
def Graph (f g : Boundary n) : Prop :=
  (f, g) ∈ closure {r | ∃ p : MvPolynomial (Fin n) ℂ, Sym p ∧ r = (ev p, ev (total p))}

theorem graph_poly {p : MvPolynomial (Fin n) ℂ} (hp : Sym p) :
    Graph (ev p) (ev (total p)) :=
  subset_closure ⟨p, hp, rfl⟩

theorem graph_limit {α : Type*} {l : Filter α} [l.NeBot] {f g : α → Boundary n}
    {a b : Boundary n} (h : ∀ j, Graph (f j) (g j)) (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Graph a b :=
  isClosed_closure.mem_of_tendsto (hf.prodMk_nhds hg) (Eventually.of_forall h)

theorem Graph.seq {f g : Boundary n} (h : Graph f g) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℂ, (∀ j, Sym (p j)) ∧
      Tendsto (fun j => ev (p j)) atTop (𝓝 f) ∧
      Tendsto (fun j => ev (total (p j))) atTop (𝓝 g) := by
  obtain ⟨r, hr, ht⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ j, ∃ p, Sym p ∧ r j = (ev p, ev (total p)) at hr
  choose p hp he using hr
  simp_rw [show r = fun j => (ev (p j), ev (total (p j))) from funext he] at ht
  exact ⟨p, hp, ht.fst_nhds, ht.snd_nhds⟩

/-- The Euler operator as a linear map. -/
def totalMap : Module.End ℂ (MvPolynomial (Fin n) ℂ) := ∑ i, euler i

theorem total_eq (p : MvPolynomial (Fin n) ℂ) : total p = totalMap p := by
  simp [total, totalMap, LinearMap.sum_apply, euler]

private theorem total_pow (p : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    totalMap (p ^ (k+1)) = ((k+1 : ℕ) : ℂ) • (p ^ k * totalMap p) := by
  simp only [← total_eq, total, Derivation.leibniz_pow, Nat.add_sub_cancel,
    smul_eq_mul, Nat.cast_smul_eq_nsmul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, nsmul_eq_mul]
  ring

private def expPoly (p : MvPolynomial (Fin n) ℂ) (m : ℕ) :=
  ∑ k ∈ Finset.range m, (k.factorial : ℂ)⁻¹ • p ^ k

private theorem total_expPoly (p : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    total (expPoly p (m+1)) = expPoly p m * total p := by
  simp only [expPoly, total_eq, map_add, map_sum, map_smul, Finset.sum_range_succ', pow_zero]
  have h1 : totalMap (1 : MvPolynomial (Fin n) ℂ) = 0 := by simp [← total_eq, total]
  rw [h1, smul_zero, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [total_pow, smul_smul, smul_mul_assoc, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

private theorem ev_expPoly (p : MvPolynomial (Fin n) ℂ) :
    Tendsto (fun m => ev (expPoly p m)) atTop (𝓝 (exp (ev p))) := by
  have h := expSeries_hasSum_exp (𝕂 := ℂ) (ev p)
  simp only [expSeries_apply_eq] at h
  simpa only [expPoly, map_sum, map_smul, map_pow] using h.tendsto_sum_nat

theorem graph_exp_poly {p : MvPolynomial (Fin n) ℂ} (hp : Sym p) :
    Graph (exp (ev p)) (exp (ev p) * ev (total p)) := by
  apply graph_limit (f := fun m => ev (expPoly p (m+1)))
    (g := fun m => ev (total (expPoly p (m+1)))) (l := atTop)
  · intro m
    apply graph_poly
    intro i j
    simp [expPoly, map_sum, hp i j]
  · exact (ev_expPoly p).comp (tendsto_add_atTop_nat 1)
  · simp_rw [total_expPoly, map_mul]
    exact (ev_expPoly p).mul_const _

/-- The exponential chain rule in the uniform Euler graph. -/
theorem Graph.exponential {f g : Boundary n} (h : Graph f g) :
    Graph (exp f) (exp f * g) := by
  obtain ⟨p, hp, hf, hg⟩ := h.seq
  have hE := (exp_continuous.tendsto f).comp hf
  exact graph_limit (fun j => graph_exp_poly (hp j)) hE (hE.mul hg)

theorem ev_exp (f : Boundary n) (x : Fin n → Circle) :
    exp f x = Complex.exp (f x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (ContinuousMap.evalCLM ℂ x).continuous f

end Thermal.Angle
