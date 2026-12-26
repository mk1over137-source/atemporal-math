/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackColumns

/-! # Common Fourier witnesses from the minor hypothesis -/

namespace DyadicPack

open Finset Trigap
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} {N r M k h : ℕ} {η θ X D δ α : ℝ}

private theorem retained_size (hr : 0 < r) (hm : 0 < M) (hθ : 0 < θ)
    (hd : 2*D^r ≤ θ) (hδ : 16*θ*(6*r)^r ≤ δ)
    {t : Fin r → Fin N → ℝ} (ht : δ/2 ≤ chance M t) (b : Fin r → Fin N)
    (hb : #(heavy θ M t) ≤ 2 * #(kept (heavy θ M t) (close X t) b)) :
    ⌈(D*M)^r⌉₊ ≤ #(kept (heavy θ M t) (close X t) b) := by
  have hv := heavy_size hr hm hθ t (by linarith)
  have he : (#(heavy θ M t) : ℝ) ≤ 2 * #(kept (heavy θ M t) (close X t) b) :=
    by exact_mod_cast hb
  rw [Nat.ceil_le,mul_pow]
  linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (M:ℝ)^r)]

private theorem common_columns (hr : 0 < r) (hm : 0 < M) (hN : 0 < N)
    (hη : 0 ≤ η) (hα : 8*r*η < α/2) (hx : 0 < X) (hθ : 0 < θ)
    (hl : -Real.log θ ≤ 4 * X^2 * (η*N))
    (hd : 2*D^r ≤ θ) (hδ : 16*θ*(6*r)^r ≤ δ)
    {C : I → Fin N → ℤ} {s : Fin r → I} {p p' : ZMod (2^k)}
    (hs : α/2 ≤ score C h s)
    (hu : δ/2 ≤ chance M (restricted C s (frequency p)))
    (hv : δ/2 ≤ chance M (restricted C s (frequency p'))) :
    ∃ (A : Matrix (Fin r) (Fin r) ℤ) (U V : Finset (Fin r → ℤ)),
      (¬ (2:ℤ)^(h+1) ∣ A.det) ∧ ⌈(D*M)^r⌉₊ ≤ #U ∧ ⌈(D*M)^r⌉₊ ≤ #V ∧
      Pool p A M ⌊2^k*X⌋₊ U ∧ Pool p' A M ⌊2^k*X⌋₊ V := by
  let t := restricted C s (frequency p)
  let t' := restricted C s (frequency p')
  let G (b : Fin r → Fin N) := flag (¬ (2:ℤ)^(h+1) ∣ (submatrix C s b).det)
  have he : α/2 ≤ ((Law.uniform N hN).iid r).avg G := by
    rw [Law.uniform_iid]
    exact hs
  obtain ⟨b,hb,h₁,h₂⟩ := select (Law.uniform N hN) G (fun _ => flag_le _) he hη hα
    (heavy θ M t) (heavy θ M t') (close X t) (close X t')
    (fun _ ha => column_miss hN hx hθ hl ha) (fun _ ha => column_miss hN hx hθ hl ha)
  refine ⟨(submatrix C s b)ᵀ,_,_,?_,retained_size hr hm hθ hd hδ hu b h₁,
    retained_size hr hm hθ hd hδ hv b h₂,lift_pool C s b p θ X M,lift_pool C s b p' θ X M⟩
  rw [Matrix.det_transpose]
  intro hzero
  have hg : G b = 0 := by simp [G,flag,hzero]
  have hh : 0 ≤ 8*r*η := by positivity
  linarith

theorem extract [Fintype I] (k : ℕ) (hr : 0 < r) (hm : 0 < M) (hN : 0 < N)
    (hη : 0 ≤ η) (hα : 8*r*η < α/2) (hx : 0 < X) (hθ : 0 < θ)
    (hl : -Real.log θ ≤ 4 * X^2 * (η*N))
    (hd : 2*D^r ≤ θ) (hδ : 16*θ*(6*r)^r ≤ δ)
    {w : Law I} {C : I → Fin N → ℤ} (hC : α ≤ (w.iid r).avg (score C h)) :
    Common (layer (exceptional w C M η δ) k) r h M ⌊2^k * X⌋₊ ⌈(D*M)^r⌉₊ := by
  intro p hp p' hp'
  have hh : 0 ≤ 8*r*η := by positivity
  obtain ⟨s,hs,hu,hv⟩ := common_rows hη (by linarith) hC
    (mem_layer.mp hp).2 (mem_layer.mp hp').2
  exact common_columns hr hm hN hη hα hx hθ hl hd hδ hs hu hv

end
end DyadicPack
