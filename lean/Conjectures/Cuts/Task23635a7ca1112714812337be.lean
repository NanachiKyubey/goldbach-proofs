import Mathlib
import Conjectures.Cuts.Taskea38cc1fe798b951381b749c

theorem Conjectures.Cuts.Task23635a7ca1112714812337be :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x9;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14) : ℤ) x1;                       (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ (∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ∃ (x15 : Fin (3 : ℕ) × Fin (3 : ℕ)) (x16 : Fin (3 : ℕ) × Fin (3 : ℕ)), x15.1 ≠ x15.2 ∧ x16.1 ≠ x16.2 ∧ (x14.1 x15.1 + x14.1 x15.2 = x14.2 x16.1 + x14.2 x16.2 ∨ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) = x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ) ∨ x14.1 x15.1 * x14.1 x15.2 = x14.2 x16.1 * x14.2 x16.2 ∨ ((↑(x14.1 x15.1) : ℤ) - (↑(x14.1 x15.2) : ℤ)) ^ (2 : ℕ) = ((↑(x14.2 x16.1) : ℤ) - (↑(x14.2 x16.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x14.1 x15.1) : ℤ) x1 + Polynomial.eval (↑(x14.1 x15.2) : ℤ) x1 = Polynomial.eval (↑(x14.2 x16.1) : ℤ) x1 + Polynomial.eval (↑(x14.2 x16.2) : ℤ) x1)}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ)) := by
  change (∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) → have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(u x14) : ℤ) x1; (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ (∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (x14.1 p.1 + x14.1 p.2 = x14.2 q.1 + x14.2 q.2 ∨ x14.1 p.1 ^ (2 : ℕ) + x14.1 p.2 ^ (2 : ℕ) = x14.2 q.1 ^ (2 : ℕ) + x14.2 q.2 ^ (2 : ℕ) ∨ x14.1 p.1 * x14.1 p.2 = x14.2 q.1 * x14.2 q.2 ∨ ((↑(x14.1 p.1) : ℤ) - (↑(x14.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(x14.2 q.1) : ℤ) - (↑(x14.2 q.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x14.1 p.1) : ℤ) x1 + Polynomial.eval (↑(x14.1 p.2) : ℤ) x1 = Polynomial.eval (↑(x14.2 q.1) : ℤ) x1 + Polynomial.eval (↑(x14.2 q.2) : ℤ) x1)}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ))
  classical
  intro P hP3 hPne ε hε
  obtain ⟨C, hC, hbound⟩ := Conjectures.Cuts.Taskea38cc1fe798b951381b749c P (by omega) ε hε
  refine ⟨C + 64, by positivity, fun M hM A hA hdense => ?_⟩
  let x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => A
  let x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun u => ∑ i : Fin (3 : ℕ), Polynomial.eval (↑(u i) : ℤ) P
  let S₁ := {z ∈ x12.product x12 | x13 z.1 = x13 z.2 ∧ (∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ (⇑σ : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (z.1 p.1 + z.1 p.2 = z.2 q.1 + z.2 q.2 ∨ z.1 p.1 ^ (2 : ℕ) + z.1 p.2 ^ (2 : ℕ) = z.2 q.1 ^ (2 : ℕ) + z.2 q.2 ^ (2 : ℕ) ∨ z.1 p.1 * z.1 p.2 = z.2 q.1 * z.2 q.2 ∨ ((↑(z.1 p.1) : ℤ) - (↑(z.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(z.2 q.1) : ℤ) - (↑(z.2 q.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(z.1 p.1) : ℤ) P + Polynomial.eval (↑(z.1 p.2) : ℤ) P = Polynomial.eval (↑(z.2 q.1) : ℤ) P + Polynomial.eval (↑(z.2 q.2) : ℤ) P)}
  change (S₁.card : ℝ) ≤ (C + 64) * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ (3 : ℕ)
  by_cases hM3 : 3 ≤ M
  · have hsub : S₁ ⊆ {z ∈ x12.product x12 | x13 z.1 = x13 z.2 ∧ ∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (z.1 p.1 + z.1 p.2 = z.2 q.1 + z.2 q.2 ∨ z.1 p.1 ^ (2 : ℕ) + z.1 p.2 ^ (2 : ℕ) = z.2 q.1 ^ (2 : ℕ) + z.2 q.2 ^ (2 : ℕ) ∨ z.1 p.1 * z.1 p.2 = z.2 q.1 * z.2 q.2 ∨ ((↑(z.1 p.1) : ℤ) - (↑(z.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(z.2 q.1) : ℤ) - (↑(z.2 q.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(z.1 p.1) : ℤ) P + Polynomial.eval (↑(z.1 p.2) : ℤ) P = Polynomial.eval (↑(z.2 q.1) : ℤ) P + Polynomial.eval (↑(z.2 q.2) : ℤ) P)} := by
      intro z hz
      obtain ⟨hm, hs, _hp, hex⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hm, hs, hex⟩
    have hle1 : (S₁.card : ℝ) ≤ C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ (3 : ℕ) :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hbound M hM3 A hA)
    have hextra : 0 ≤ 64 * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ (3 : ℕ) := by positivity
    linarith
  · have hM2 : M = 2 := by omega
    subst hM2
    have hA_le2 : A.card ≤ 2 := by
      have hc : (Finset.Icc 1 2).card = 2 := by decide
      exact hc ▸ Finset.card_le_card hA
    have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := lt_trans (by positivity) hdense
    have hA_ge1 : 1 ≤ A.card := by
      by_contra h0
      have hz : A.card = 0 := by omega
      rw [hz, Nat.cast_zero] at hA_pos_r
      linarith
    have hx12_card : x12.card = A.card ^ 3 := by
      simp [x12]
    have hS1_le : S₁.card ≤ 64 := by
      have h1 : S₁.card ≤ (x12 ×ˢ x12).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, hx12_card] at h1
      have h8 : A.card ^ 3 ≤ 8 := by
        calc A.card ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hA_le2 3
        _ = 8 := by decide
      exact le_trans h1 (Nat.mul_le_mul h8 h8)
    have hS1_r : (S₁.card : ℝ) ≤ 64 := by exact_mod_cast hS1_le
    have hMpow_ge1 : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ε :=
      Real.one_le_rpow (by norm_num) hε.le
    have hApow_ge1 : (1 : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) := by
      have hAr : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge1
      exact one_le_pow₀ hAr
    have hprod_ge1 : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le hMpow_ge1 hApow_ge1
    have hCpos : 0 ≤ C * ((2 : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := by positivity
    calc
      (S₁.card : ℝ) ≤ 64 * 1 := by linarith
      _ ≤ 64 * (((2 : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)) := by nlinarith
      _ ≤ (C + 64) * ((2 : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := by linarith
