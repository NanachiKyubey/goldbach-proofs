import Mathlib

theorem Conjectures.Cuts.Task886bfafd139d0147ec805a7b :
    (have x1 : ℤ → ℕ := fun (x1 : ℤ) => {x2 ∈ Finset.Icc (2 : ℕ) x1.toNat | Nat.Prime x2 ∧ Nat.Prime (x1.toNat - x2)}.card; ∀ (x2 : Polynomial ℤ) (x3 x4 : ℝ),   (4 / 7 : ℝ) ≤ x4 →     ∃ (x6 : ℝ),       (0 : ℝ) < x6 ∧         ∀ (x7 : ℕ),           (2 : ℕ) ≤ x7 →             have x9 : ℕ → Prop := fun (x9 : ℕ) =>               have x10 : ℤ := (2 : ℤ) * Polynomial.eval (↑x9) x2;               x10 ≤ (2 : ℤ) ∨ ↑(x1 x10) < x3 * ↑x10 / Real.log ↑x10 ^ (2 : ℕ);             ↑(Nat.card { x10 : ↥(Finset.Icc (1 : ℕ) x7) // x9 ↑x10 }) ≤ x6 * ↑x7 ^ ((3 / 7 : ℝ) + x4)) := by
  change
    (let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p))).card;
      ∀ (P : Polynomial ℤ) (c : ℝ) (ε : ℝ), (4 / 7 : ℝ) ≤ ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let bad := fun n : ℕ => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ)) ^ 2;
        (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 7 + ε))
  dsimp only
  intro P c ε hε
  refine ⟨1, by norm_num, fun N hN => ?_⟩
  let reps : ℤ → ℕ := fun z => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p))).card
  let bad : ℕ → Prop := fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ)) ^ 2
  have hcard_nat : Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} ≤ N := by
    have h1 : Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} ≤ Nat.card ↥(Finset.Icc 1 N) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 : Nat.card ↥(Finset.Icc 1 N) = (Finset.Icc 1 N).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h3 : (Finset.Icc 1 N).card ≤ N := by
      rw [Nat.card_Icc]
      omega
    omega
  have hcard_real : (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hcard_nat
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hrpow : (N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 7 + ε) := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ ((3 : ℝ) / 7 + ε) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num; linarith)
  linarith
