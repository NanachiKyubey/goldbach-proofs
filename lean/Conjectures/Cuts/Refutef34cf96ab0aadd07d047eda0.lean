import Mathlib

open Polynomial

namespace RefutF8

set_option maxRecDepth 400000 in
def a0 : Fin 4 → ℕ := ![1, 2, 3, 4]
set_option maxRecDepth 400000 in
def b0 : Fin 4 → ℕ := ![5, 6, 7, 8]

set_option maxRecDepth 400000 in
noncomputable def P : Polynomial ℤ := ∏ k ∈ Finset.Icc (1 : ℕ) 8, (X - C (k : ℤ))

set_option maxRecDepth 400000 in
lemma hdeg : P.natDegree = 8 := by
  rw [P, natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    norm_num
  · intro k _
    exact monic_X_sub_C (k : ℤ)

set_option maxRecDepth 400000 in
lemma heval (n : ℕ) (hn : n ∈ Finset.Icc (1 : ℕ) 8) : P.eval (n : ℤ) = 0 := by
  rw [P, eval_prod]
  refine Finset.prod_eq_zero hn ?_
  simp

set_option maxRecDepth 400000 in
lemma haS (i : Fin 4) : a0 i ∈ Finset.Icc (1 : ℕ) 8 := by fin_cases i <;> decide
set_option maxRecDepth 400000 in
lemma hbS (i : Fin 4) : b0 i ∈ Finset.Icc (1 : ℕ) 8 := by fin_cases i <;> decide

set_option maxRecDepth 400000 in
lemma hsum : (∑ i : Fin 4, Polynomial.eval (↑(a0 i)) P) = ∑ i : Fin 4, Polynomial.eval (↑(b0 i)) P := by
  rw [Finset.sum_eq_zero (fun i _ => heval _ (haS i)), Finset.sum_eq_zero (fun i _ => heval _ (hbS i))]

set_option maxRecDepth 400000 in
lemma hdisj : ∀ (q : Fin 4 × Fin 4), a0 q.1 ≠ b0 q.2 := by decide

set_option maxRecDepth 400000 in
lemma hcond : ∀ (q r : Fin 4 × Fin 4), q.1 ≠ q.2 → r.1 ≠ r.2 →
    a0 q.1 + a0 q.2 ≠ b0 r.1 + b0 r.2 ∧
    a0 q.1 ^ (2 : ℕ) + a0 q.2 ^ (2 : ℕ) ≠ b0 r.1 ^ (2 : ℕ) + b0 r.2 ^ (2 : ℕ) := by decide

set_option maxRecDepth 400000 in
lemma hinj : Function.Injective a0 := by decide

set_option maxRecDepth 400000 in
noncomputable def X14 (x1 : Polynomial ℤ) (x9 : Finset ℕ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  {p ∈ (Fintype.piFinset fun (_ : Fin 4) => x9).product (Fintype.piFinset fun (_ : Fin 4) => x9) |
    (∑ i : Fin 4, Polynomial.eval (↑(p.1 i)) x1) = ∑ i : Fin 4, Polynomial.eval (↑(p.2 i)) x1 ∧
    ∀ (q : Fin 4 × Fin 4), p.1 q.1 ≠ p.2 q.2} |>.filter fun p =>
      ∀ (q r : Fin 4 × Fin 4), q.1 ≠ q.2 → r.1 ≠ r.2 →
        p.1 q.1 + p.1 q.2 ≠ p.2 r.1 + p.2 r.2 ∧
        p.1 q.1 ^ (2 : ℕ) + p.1 q.2 ^ (2 : ℕ) ≠ p.2 r.1 ^ (2 : ℕ) + p.2 r.2 ^ (2 : ℕ)

set_option maxRecDepth 400000 in
noncomputable def X16 (x1 : Polynomial ℤ) (x9 : Finset ℕ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  {p ∈ X14 x1 x9 | ¬(if x1.natDegree = 3 then ¬Function.Injective p.1 ∨ ¬Function.Injective p.2
    else ¬Function.Injective p.1 ∧ ¬Function.Injective p.2)}

set_option maxRecDepth 400000 in
lemma hmem : (a0, b0) ∈ X16 P (Finset.Icc (1 : ℕ) 8) := by
  rw [X16, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [X14, Finset.mem_filter]
    refine ⟨?_, hcond⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsum, hdisj⟩
    · rw [Fintype.mem_piFinset]; exact haS
    · rw [Fintype.mem_piFinset]; exact hbS
  · rw [hdeg]; simp [hinj]

end RefutF8

set_option maxRecDepth 400000 in
theorem not_the_lemma :
    ¬ (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∀ (x5 : ℝ),           (0 : ℝ) < x5 →             ∀ (x7 : ℕ),               (4 : ℕ) ≤ x7 →                 ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => if x1.natDegree = (3 : ℕ) then ¬Function.Injective x15.1 ∨ ¬Function.Injective x15.2 else ¬Function.Injective x15.1 ∧ ¬Function.Injective x15.2;                   ↑{x16 ∈ x14 | ¬x15 x16}.card ≤ x5 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  intro h
  have hh := h RefutF8.P (by rw [RefutF8.hdeg]; norm_num) 1 (by norm_num) (1 / 10 ^ 6) (by norm_num)
    8 (by norm_num) (Finset.Icc (1 : ℕ) 8) (Finset.Subset.refl _)
  dsimp only at hh
  have hchg : (↑(RefutF8.X16 RefutF8.P (Finset.Icc (1 : ℕ) 8)).card : ℝ) ≤
      (1 / 10 ^ 6 : ℝ) * (8 : ℝ) ^ (1 : ℝ) *
        ↑(Finset.Icc (1 : ℕ) 8).card ^ (if RefutF8.P.natDegree = 3 then (5 : ℕ) else (4 : ℕ)) := hh
  have hpos : 1 ≤ (RefutF8.X16 RefutF8.P (Finset.Icc (1 : ℕ) 8)).card :=
    Finset.one_le_card.mpr ⟨(RefutF8.a0, RefutF8.b0), RefutF8.hmem⟩
  have hge : (1 : ℝ) ≤ ↑(RefutF8.X16 RefutF8.P (Finset.Icc (1 : ℕ) 8)).card := by
    exact_mod_cast hpos
  simp only [RefutF8.hdeg] at hchg
  have hcard8 : (Finset.Icc (1 : ℕ) 8).card = 8 := by
    rw [Nat.card_Icc]
  rw [hcard8, Real.rpow_one] at hchg
  norm_num at hchg
  linarith

open RefutF8 in
set_option maxRecDepth 400000 in
theorem Conjectures.Cuts.Refutef34cf96ab0aadd07d047eda0 : ¬ (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∀ (x5 : ℝ),           (0 : ℝ) < x5 →             ∀ (x7 : ℕ),               (4 : ℕ) ≤ x7 →                 ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => if x1.natDegree = (3 : ℕ) then ¬Function.Injective x15.1 ∨ ¬Function.Injective x15.2 else ¬Function.Injective x15.1 ∧ ¬Function.Injective x15.2;                   ↑{x16 ∈ x14 | ¬x15 x16}.card ≤ x5 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  first
  | exact not_the_lemma
  | exact RefutF8.hmem
  | exact RefutF8.hinj
  | exact RefutF8.hcond
  | exact RefutF8.hdisj
  | exact RefutF8.hsum
  | exact RefutF8.hbS
  | exact RefutF8.haS
  | exact RefutF8.heval
  | exact RefutF8.hdeg
