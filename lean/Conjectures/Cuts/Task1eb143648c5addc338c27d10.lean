import Mathlib

/-!
Cut `L-goldbach-cut-1eb143648c5addc338c27d10` (route `exceptions`), premise 2/2 of
`L-goldbach-cut-d672419f9e282600afbd1725`.

Method.  The counted set `x14` consists of the maps `Fin 3 → x13` whose three values sum to `0`.
Freezing the first two values determines the third, so `x14` injects into `x13 ×ˢ x13` and
`x14.card ≤ x13.card ^ 2`.  Moreover `x13` is an image of the off-diagonal pairs of `x9 ×ˢ x9`,
so `x13.card ≤ x9.card ^ 2`.  Hence `x14.card ≤ x9.card ^ 4 ≤ x7 * x9.card ^ 3`, because
`x9 ⊆ Finset.Icc 1 x7` gives `x9.card ≤ x7`.  Finally `x7 ≤ x7 ^ x3` for `x3 ≥ 1` and
`x7 ≥ 3`, so the bound holds with the constant `x6 = 1`.

No property of the polynomial `x1` (beyond the statement's own hypotheses) is needed: only the
filtration structure of the counted sets.  Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task1eb143648c5addc338c27d10_aux

private lemma card_zero_sum_triples_le (S : Finset ℤ) :
    ((Fintype.piFinset fun _ : Fin 3 => S).filter
      (fun f => ∑ i : Fin 3, f i = 0)).card ≤ S.card * S.card := by
  classical
  have h : ((Fintype.piFinset fun _ : Fin 3 => S).filter
      (fun f => ∑ i : Fin 3, f i = 0)).card ≤ (S ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn (fun f => (f 0, f 1)) ?_ ?_
    · intro f hf
      have hmem : ∀ i, f i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
      exact Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩
    · intro f hf g hg h
      have hsum := (Finset.mem_filter.mp hf).2
      have hsum' := (Finset.mem_filter.mp hg).2
      rw [Fin.sum_univ_three] at hsum hsum'
      have h0 : f 0 = g 0 := congrArg Prod.fst h
      have h1 : f 1 = g 1 := congrArg Prod.snd h
      have h2 : f 2 = g 2 := by linarith
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  exact h.trans_eq (Finset.card_product S S)

end Conjectures.Cuts.Task1eb143648c5addc338c27d10_aux

theorem Conjectures.Cuts.Task1eb143648c5addc338c27d10 :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         (1 : ℝ) ≤ x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (3 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (ℕ × ℕ) := {x11 ∈ x9 ×ˢ x9 | x11.1 ≠ x11.2};                     have x12 : ℕ × ℕ → ℤ := fun (x12 : ℕ × ℕ) => Polynomial.eval (↑x12.1) x1 - Polynomial.eval (↑x12.2) x1;                     have x13 : Finset ℤ := Finset.image x12 x11;                     have x14 : Finset (Fin (3 : ℕ) → ℤ) := {x14 ∈ Fintype.piFinset fun (x14 : Fin (3 : ℕ)) => x13 | ∑ x15 : Fin (3 : ℕ), x14 x15 = (0 : ℤ)};                     ↑x14.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (3 : ℕ) := by
  intro x1 _ x3 _ hx3
  refine ⟨1, by norm_num, ?_⟩
  intro x7 hx7 x9 hx9
  dsimp only
  set S : Finset ℤ :=
    Finset.image (fun p : ℕ × ℕ => Polynomial.eval (↑p.1) x1 - Polynomial.eval (↑p.2) x1)
      {p ∈ x9 ×ˢ x9 | p.1 ≠ p.2}
  have hS : S.card ≤ x9.card * x9.card := by
    calc S.card ≤ ({p ∈ x9 ×ˢ x9 | p.1 ≠ p.2} : Finset (ℕ × ℕ)).card := Finset.card_image_le
      _ ≤ (x9 ×ˢ x9).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = x9.card * x9.card := Finset.card_product _ _
  have hcard : ((Fintype.piFinset fun _ : Fin 3 => S).filter
      (fun f => ∑ i : Fin 3, f i = 0)).card ≤ x9.card ^ 4 := by
    calc ((Fintype.piFinset fun _ : Fin 3 => S).filter
          (fun f => ∑ i : Fin 3, f i = 0)).card
        ≤ S.card * S.card :=
          Conjectures.Cuts.Task1eb143648c5addc338c27d10_aux.card_zero_sum_triples_le S
      _ ≤ (x9.card * x9.card) * (x9.card * x9.card) := Nat.mul_le_mul hS hS
      _ = x9.card ^ 4 := by ring
  have hx9c : x9.card ≤ x7 := by
    calc x9.card ≤ (Finset.Icc 1 x7).card := Finset.card_le_card hx9
      _ = x7 := by rw [Nat.card_Icc]; omega
  have hx7 : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x7)
  have hrpow : (x7 : ℝ) ≤ (x7 : ℝ) ^ x3 := by
    calc (x7 : ℝ) = (x7 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (x7 : ℝ) ^ x3 := Real.rpow_le_rpow_of_exponent_le hx7 hx3
  calc (↑((Fintype.piFinset fun _ : Fin 3 => S).filter
        (fun f => ∑ i : Fin 3, f i = 0)).card : ℝ)
      ≤ (↑(x9.card ^ 4) : ℝ) := by exact_mod_cast hcard
    _ = (x9.card : ℝ) ^ 3 * (x9.card : ℝ) := by push_cast; ring
    _ ≤ (x9.card : ℝ) ^ 3 * (x7 : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hx9c) (by positivity)
    _ ≤ (x9.card : ℝ) ^ 3 * (x7 : ℝ) ^ x3 :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 1 * (x7 : ℝ) ^ x3 * (x9.card : ℝ) ^ 3 := by ring
