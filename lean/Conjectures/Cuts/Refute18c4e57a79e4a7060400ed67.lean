import Mathlib

theorem refutation :
    ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 x5 : ℕ), (1000 : ℕ) ≤ x3 → (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4 ≤ (2 : ℕ) ^ x3 → x5 ≤ (2 : ℕ) ^ x3 → ∀ (x11 : Matrix (Fin x4) (Fin x5) ℝ), (∀ (x12 : Fin x4) (x13 : Fin x5), x11 x12 x13 = (0 : ℝ) ∨ x11 x12 x13 = (1 : ℝ)) → x11.rank ≤ x3 + (1 : ℕ) → (2 : ℝ) * ∑ x14 : Fin x4, ∑ x15 : Fin x5, x11 x14 x15 ≤ (↑x4 : ℝ) * (↑x5 : ℝ) → ∀ (x15 : Finset (Fin x4)) (x16 : Finset (Fin x5)), (↑x4 : ℝ) * (↑x5 : ℝ) ≤ (↑x15.card : ℝ) * (↑x16.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x3 : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x18 : ℝ), ∀ x19 ∈ x15, ∀ x21 ∈ x16, x11 x19 x21 = x18) := by
  intro H
  let M : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 0
  have hb : ∀ (i : Fin 1) (j : Fin 2), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ) := by
    intro i j
    dsimp [M]
    split_ifs <;> simp
  have hrank : M.rank ≤ 1000 + (1 : ℕ) := by
    have h : M.rank ≤ 1 := by simpa using Matrix.rank_le_card_height M
    omega
  have hsum : (2 : ℝ) * ∑ x14 : Fin 1, ∑ x15 : Fin 2, M x14 x15 ≤ (↑(1 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    dsimp [M]
    norm_num
  have hp1 : (1 : ℕ) ≤ (2 : ℕ) ^ 1000 := by
    have h : 0 < (2 : ℕ) ^ 1000 := by positivity
    omega
  have hp2 : (2 : ℕ) ≤ (2 : ℕ) ^ 1000 := by
    have h : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ 1000 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    simpa using h
  have hx3 : (0 : ℝ) < ((1000 : ℕ) : ℝ) := by positivity
  have hpowpos : (0 : ℝ) < (((1000 : ℕ) : ℝ)).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_pos_of_pos hx3 _
  have hexp : (0 : ℝ) ≤ (1 : ℝ) * (((1000 : ℕ) : ℝ)).rpow (49999 / 100000 : ℝ) := by
    have := le_of_lt hpowpos
    linarith
  have htwo : (1 : ℝ) ≤ Real.rpow (2 : ℝ) ((1 : ℝ) * (((1000 : ℕ) : ℝ)).rpow (49999 / 100000 : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  have hbound : (↑(1 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ) ≤
      ((Finset.univ : Finset (Fin 1)).card : ℝ) * ((Finset.univ : Finset (Fin 2)).card : ℝ) *
        Real.rpow (2 : ℝ) ((1 : ℝ) * (((1000 : ℕ) : ℝ)).rpow (49999 / 100000 : ℝ)) := by
    have hcard1 : ((Finset.univ : Finset (Fin 1)).card : ℝ) = (1 : ℝ) := by simp
    have hcard2 : ((Finset.univ : Finset (Fin 2)).card : ℝ) = (2 : ℝ) := by simp
    rw [hcard1, hcard2]
    calc (↑(1 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ)
        = (↑(1 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ (↑(1 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ) *
            Real.rpow (2 : ℝ) ((1 : ℝ) * (((1000 : ℕ) : ℝ)).rpow (49999 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
  obtain ⟨c, hc⟩ := H 1 (by norm_num) 1000 1 2 (by norm_num) (by norm_num) (by norm_num)
    hp1 hp2 M hb hrank hsum Finset.univ Finset.univ hbound
  have h1 : M 0 0 = c := hc 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
  have h2 : M 0 1 = c := hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
  have e1 : M 0 0 = (1 : ℝ) := by dsimp [M]
  have e2 : M 0 1 = (0 : ℝ) := by dsimp [M]
  linarith

theorem Conjectures.Cuts.Refute18c4e57a79e4a7060400ed67 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 x5 : ℕ), (1000 : ℕ) ≤ x3 → (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4 ≤ (2 : ℕ) ^ x3 → x5 ≤ (2 : ℕ) ^ x3 → ∀ (x11 : Matrix (Fin x4) (Fin x5) ℝ), (∀ (x12 : Fin x4) (x13 : Fin x5), x11 x12 x13 = (0 : ℝ) ∨ x11 x12 x13 = (1 : ℝ)) → x11.rank ≤ x3 + (1 : ℕ) → (2 : ℝ) * ∑ x14 : Fin x4, ∑ x15 : Fin x5, x11 x14 x15 ≤ (↑x4 : ℝ) * (↑x5 : ℝ) → ∀ (x15 : Finset (Fin x4)) (x16 : Finset (Fin x5)), (↑x4 : ℝ) * (↑x5 : ℝ) ≤ (↑x15.card : ℝ) * (↑x16.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x3 : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x18 : ℝ), ∀ x19 ∈ x15, ∀ x21 ∈ x16, x11 x19 x21 = x18) := by
  first
  | exact refutation
