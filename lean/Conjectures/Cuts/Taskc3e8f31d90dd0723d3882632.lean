import Mathlib

/-!
# Cut `L-goldbach-cut-c3e8f31d90dd0723d3882632` (premise 1/2 of `L-goldbach-cut-ecd0e82ef6beb6b92495281b`)

The two range hypotheses `2 ≤ x6` and `x6 ≤ 2` pin `x6 = 2`, so `x9 ⊆ Finset.Icc 1 2`
has `x9.card ≤ 2`.  The counted set is a filtered subset of `x11 ×ˢ x11` with
`x11 = Fintype.piFinset (fun _ : Fin 4 => x9)`, whose cardinality is `x9.card ^ 4`, so
the counted cardinality is at most `x9.card ^ 8 = x9.card ^ 5 * x9.card ^ 3 ≤ 8 * x9.card ^ 5`.
Since `x3 > 0` gives `1 < 2 ^ x3`, the witness `x5 = 8` works:
`x9.card ^ 8 ≤ 8 * 2 ^ x3 * x9.card ^ 5`.  No property of the polynomial `x1` is used.
-/

theorem Conjectures.Cuts.Taskc3e8f31d90dd0723d3882632 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : (Fin (4 : ℕ) → ℕ) → ℕ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), x13 x14;                     ↑{x14 ∈ x11.product x11 | x12 x14.1 = x12 x14.2 ∧ (∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)) ∧ (Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ).card = (8 : ℕ) ∧ (x13 x14.2 + (2 : ℕ) < x13 x14.1 ∨ x13 x14.1 + (2 : ℕ) < x13 x14.2) ∧ (∀ (x15 x16 x17 : Fin (4 : ℕ)), x13 x14.1 + x14.2 x16 ≠ x13 x14.2 + x14.1 x15 ∧ x13 x14.1 ≠ x14.1 x15 + (2 : ℕ) * x14.2 x16 + x14.2 x17 ∧ x13 x14.2 ≠ x14.2 x15 + (2 : ℕ) * x14.1 x16 + x14.1 x17) ∧ ∀ (x15 x16 : Equiv.Perm (Fin (4 : ℕ))), x14.1 (x15 (0 : Fin (4 : ℕ))) + x14.2 (x16 (1 : Fin (4 : ℕ))) ≠ x14.2 (x16 (0 : Fin (4 : ℕ))) + x14.1 (x15 (1 : Fin (4 : ℕ))) ∨ x14.1 (x15 (2 : Fin (4 : ℕ))) + x14.2 (x16 (3 : Fin (4 : ℕ))) ≠ x14.2 (x16 (2 : Fin (4 : ℕ))) + x14.1 (x15 (3 : Fin (4 : ℕ)))}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (5 : ℕ) := by
  intro x1 _ x3 hx3
  refine ⟨8, by norm_num, ?_⟩
  intro x6 hlo hhi x9 hsub
  have hx6 : x6 = 2 := le_antisymm hhi hlo
  subst hx6
  have hc : x9.card ≤ 2 := by
    calc x9.card ≤ (Finset.Icc (1 : ℕ) 2).card := Finset.card_le_card hsub
      _ = 2 := by decide
  dsimp only
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ x3 := Real.one_le_rpow (by norm_num) hx3.le
  have hprod : ((Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x9).product
      (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x9)).card = x9.card ^ (8 : ℕ) := by
    have h4 : (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x9).card = x9.card ^ (4 : ℕ) :=
      Fintype.card_piFinset_const x9 4
    change ((Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x9) ×ˢ
      (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x9)).card = x9.card ^ (8 : ℕ)
    rw [Finset.card_product, h4]
    ring
  have hR : (((x9.card ^ (8 : ℕ) : ℕ) : ℝ)) ≤ 8 * ((2 : ℕ) : ℝ) ^ x3 * (x9.card : ℝ) ^ (5 : ℕ) := by
    have h3 : (x9.card : ℝ) ^ (3 : ℕ) ≤ 8 := by
      have h : x9.card ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := Nat.pow_le_pow_left hc 3
      exact_mod_cast h
    have h5 : (0 : ℝ) ≤ (x9.card : ℝ) ^ (5 : ℕ) := by positivity
    calc (((x9.card ^ (8 : ℕ) : ℕ) : ℝ)) = (x9.card : ℝ) ^ (5 : ℕ) * (x9.card : ℝ) ^ (3 : ℕ) := by
          push_cast; ring
      _ ≤ (x9.card : ℝ) ^ (5 : ℕ) * 8 := by gcongr
      _ ≤ 8 * ((2 : ℕ) : ℝ) ^ x3 * (x9.card : ℝ) ^ (5 : ℕ) := by
          push_cast
          nlinarith
  refine le_trans (b := (((x9.card ^ (8 : ℕ) : ℕ) : ℝ))) ?_ hR
  exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hprod)
