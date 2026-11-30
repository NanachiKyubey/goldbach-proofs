import Mathlib

/-!
# Refutation of L-goldbach-cut-4e9080d29c2943ac43853e52

The assigned statement bounds the number of pairs `(a, b)` of triples from `x11^3` with
`∑ i, f (a i) = ∑ i, f (b i)` and `b` not a permutation of `a` by
`x6 * x8 ^ x4 * x11.card ^ 3`.  The constant `x6 > 0` is universally quantified *before* `x8`
and `x11` and carries no lower bound, so taking `x6` tiny forces the right-hand side below `1`,
i.e. the statement demands that no such nontrivial pair exists at all.  That is false already
for `x8 = 4`.

Counterexample: `f = X^4 - 5*X^2` (natDegree 4, so `3 ≤ natDegree` and `natDegree ≠ 3`), with
`f 1 = f 2 = -4`; `x4 = 1`, `x6 = 1/100`, `x8 = 4`, `x11 = {1, 2} ⊆ Finset.Icc 1 4`.  Then
`a = (1,1,1)` and `b = (2,1,1)` both have `∑ i, f (a i) = -12`, and `b` is not a permutation
of `a` because `a ∘ σ` is constantly `1` while `b 0 = 2`.  So the filtered set has at least one
element, while the claimed bound is `(1/100) * 4 ^ 1 * 2 ^ 3 = 8/25 < 1`.
-/

open Polynomial

namespace Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux

/-- The polynomial of the counterexample. -/
noncomputable def f : Polynomial ℤ := X ^ 4 - 5 * X ^ 2

theorem f_natDegree : f.natDegree = 4 := by
  unfold f
  compute_degree!

theorem f_eval_one : f.eval 1 = -4 := by
  simp [f]

theorem f_eval_two : f.eval 2 = -4 := by
  simp [f]

/-- The two triples of the counterexample. -/
def a : Fin 3 → ℕ := fun _ => 1

def b : Fin 3 → ℕ := fun i => if i = 0 then 2 else 1

theorem sum_a : (∑ i : Fin 3, f.eval ((a i : ℕ) : ℤ)) = -12 := by
  simp [a, f_eval_one]

theorem sum_b : (∑ i : Fin 3, f.eval ((b i : ℕ) : ℤ)) = -12 := by
  simp [Fin.sum_univ_three, b, f_eval_one, f_eval_two]

theorem a_mem : a ∈ (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)) := by
  rw [Fintype.mem_piFinset]
  intro i
  simp [a]

theorem b_mem : b ∈ (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)) := by
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : i = 0 <;> simp [b, hi]

/-- `b` is not a permutation of `a`, because `a ∘ σ` is constantly `1` while `b 0 = 2`. -/
theorem b_not_perm (σ : Equiv.Perm (Fin 3)) : b ≠ a ∘ ⇑σ := by
  intro hσ
  have h0 := congr_fun hσ (0 : Fin 3)
  simp [a, b] at h0

theorem pair_mem :
    (a, b) ∈ {x15 ∈ (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)).product
        (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)) |
      (∑ i : Fin 3, f.eval ((x15.1 i : ℕ) : ℤ)) = (∑ i : Fin 3, f.eval ((x15.2 i : ℕ) : ℤ)) ∧
      ∀ (x16 : Equiv.Perm (Fin 3)), x15.2 ≠ x15.1 ∘ ⇑x16} := by
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨a_mem, b_mem⟩, ?_, ?_⟩
  · rw [sum_a, sum_b]
  · intro x16
    exact b_not_perm x16

theorem card_pos :
    0 < {x15 ∈ (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)).product
        (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)) |
      (∑ i : Fin 3, f.eval ((x15.1 i : ℕ) : ℤ)) = (∑ i : Fin 3, f.eval ((x15.2 i : ℕ) : ℤ)) ∧
      ∀ (x16 : Equiv.Perm (Fin 3)), x15.2 ≠ x15.1 ∘ ⇑x16}.card :=
  Finset.card_pos.mpr ⟨(a, b), pair_mem⟩

theorem subset : ({1, 2} : Finset ℕ) ⊆ Finset.Icc (1 : ℕ) 4 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> decide

theorem refutation :
    ¬ (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∀ (x6 : ℝ),             (0 : ℝ) < x6 →               ∀ (x8 : ℕ),                 (4 : ℕ) ≤ x8 →                   (2 : ℕ) + (1 : ℕ) ≤ x8 →                     ∀ x11 ⊆ Finset.Icc (1 : ℕ) x8,                       have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x11;                       have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15)) x1;                       ↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ ⇑x16}.card ≤ x6 * ↑x8 ^ x4 * ↑x11.card ^ (3 : ℕ)) := by
  intro h
  have hbad := h f (by rw [f_natDegree]; omega) (by rw [f_natDegree]; omega)
    1 (by norm_num) (1 / 100) (by norm_num) 4 (by decide) (by decide) ({1, 2} : Finset ℕ) subset
  dsimp only at hbad
  have hge : (1 : ℝ) ≤ ((↑{x15 ∈ (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)).product
        (Fintype.piFinset fun (_ : Fin 3) => ({1, 2} : Finset ℕ)) |
      (∑ i : Fin 3, f.eval ((x15.1 i : ℕ) : ℤ)) = (∑ i : Fin 3, f.eval ((x15.2 i : ℕ) : ℤ)) ∧
      ∀ (x16 : Equiv.Perm (Fin 3)), x15.2 ≠ x15.1 ∘ ⇑x16}.card : ℕ) : ℝ) := by
    exact_mod_cast card_pos
  have hrhs : (1 / 100 : ℝ) * ((4 : ℕ) : ℝ) ^ (1 : ℝ) * (({1, 2} : Finset ℕ).card : ℝ) ^ (3 : ℕ)
      = 8 / 25 := by
    rw [Real.rpow_one]
    simp
    norm_num
  linarith

end Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux

open Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux in
theorem Conjectures.Cuts.Refute678306ebc967bff5a1bc73cf : ¬ (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∀ (x6 : ℝ),             (0 : ℝ) < x6 →               ∀ (x8 : ℕ),                 (4 : ℕ) ≤ x8 →                   (2 : ℕ) + (1 : ℕ) ≤ x8 →                     ∀ x11 ⊆ Finset.Icc (1 : ℕ) x8,                       have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x11;                       have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15)) x1;                       ↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ ⇑x16}.card ≤ x6 * ↑x8 ^ x4 * ↑x11.card ^ (3 : ℕ)) := by
  first
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.refutation
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.subset
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.card_pos
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.pair_mem
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.b_not_perm
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.b_mem
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.a_mem
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.sum_b
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.sum_a
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.f_eval_two
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.f_eval_one
  | exact Conjectures.Cuts.Task4e9080d29c2943ac43853e52_aux.f_natDegree
