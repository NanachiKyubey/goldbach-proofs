import Mathlib

theorem Conjectures.Cuts.Task2effa942ccc7cc39de69597b : (∀ (x1 : ℝ), (11 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (0 : ℕ) < x4 → x4 ≤ (1000 : ℕ) → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∃ (x11 : Finset (Fin x3)) (x12 : Finset (Fin x4)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x5 x14 x16 = x13) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro C hC m n M hm hn hn1000 hbool hrank
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let A0 : Finset (Fin m) := Finset.univ.filter (fun i => M i j₀ = (0 : ℝ))
  let A1 : Finset (Fin m) := Finset.univ.filter (fun i => M i j₀ = (1 : ℝ))
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ A0 ∪ A1 := by
    intro i _
    rcases hbool i j₀ with h0 | h1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
  have hsum : m ≤ A0.card + A1.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by
            simp only [Finset.card_univ, Fintype.card_fin]
         _ ≤ (A0 ∪ A1).card := Finset.card_le_card hcover
         _ ≤ A0.card + A1.card := Finset.card_union_le A0 A1
  have finish (A : Finset (Fin m)) (v : ℝ) (hA : ∀ i ∈ A, M i j₀ = v) (hcard : m ≤ 2 * A.card) :
      ∃ (B : Finset (Fin m)) (D : Finset (Fin n)) (w : ℝ),
        (∀ i ∈ B, ∀ j ∈ D, M i j = w) ∧
        (m : ℝ) * (n : ℝ) ≤ (B.card : ℝ) * (D.card : ℝ) *
          Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    refine ⟨A, {j₀}, v, ?_, ?_⟩
    · intro i hi j hj
      rw [Finset.mem_singleton.mp hj]
      exact hA i hi
    · have h1 : (1 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hrank
      have hrpow1 : (1 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
        Real.one_le_rpow h1 (by norm_num)
      have hexp : (11 : ℝ) ≤ C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        nlinarith
      have h2048 : (2048 : ℝ) = Real.rpow (2 : ℝ) (11 : ℝ) := by
        change (2048 : ℝ) = (2 : ℝ) ^ ((11 : ℕ) : ℝ)
        rw [Real.rpow_natCast]
        norm_num
      have hpow : (2048 : ℝ) ≤
          Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
        rw [h2048]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      have hcardR : (m : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hcard
      have hnR : (n : ℝ) ≤ 1000 := by exact_mod_cast hn1000
      have hBcard : (({j₀} : Finset (Fin n)).card : ℝ) = 1 := by simp
      rw [hBcard]
      calc
        (m : ℝ) * (n : ℝ) ≤ (2 * (A.card : ℝ)) * 1000 :=
          mul_le_mul hcardR hnR (Nat.cast_nonneg n) (by positivity)
        _ ≤ (A.card : ℝ) * 1 * 2048 := by
          have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
          linarith
        _ ≤ (A.card : ℝ) * 1 *
            Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  by_cases h0 : m ≤ 2 * A0.card
  · exact finish A0 0 (fun i hi => by dsimp only [A0] at hi; exact (Finset.mem_filter.mp hi).2) h0
  · exact finish A1 1 (fun i hi => by dsimp only [A1] at hi; exact (Finset.mem_filter.mp hi).2) (by omega)
