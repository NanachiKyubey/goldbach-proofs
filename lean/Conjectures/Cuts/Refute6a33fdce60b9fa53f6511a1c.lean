import Mathlib

theorem refutation :
    ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (2000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x10 : Fin x3) (x11 : Fin x4), x5 x10 x11 = (0 : ℝ) ∨ x5 x10 x11 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∀ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x15 : ℝ), (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧ (4 : ℕ) * (x5.rank + (1 : ℕ)) * {x16 ∈ x12.product x13 | x5 x16.1 x16.2 ≠ x15}.card ≤ x12.card * x13.card ∧ (0 : ℝ) < x1) := by
  intro h
  classical
  set A : Matrix (Fin 2001) (Fin 2001) ℝ := 1
  set R : Finset (Fin 2001) := {(0 : Fin 2001), 1}
  set C : Finset (Fin 2001) := {(0 : Fin 2001)}
  have hrank : A.rank = 2001 := by simp [A]
  have hbin : ∀ (i j : Fin 2001), A i j = 0 ∨ A i j = 1 := by
    intro i j
    by_cases hij : i = j
    · right; simp [A, hij]
    · left; simp [A, hij]
  have hp1 : (1 : ℝ) ≤ (2001 : ℝ) := by norm_num
  have hpow : (1 : ℝ) ≤ ((2001 : ℝ)).rpow (49999 / 100000 : ℝ) :=
    Real.one_le_rpow hp1 (by norm_num)
  have he : (21 : ℝ) ≤ (100000 : ℝ) * ((2001 : ℝ)).rpow (49999 / 100000 : ℝ) := by nlinarith
  have h21 : ((2 : ℝ) ^ (21 : ℕ)) ≤ Real.rpow (2 : ℝ) ((100000 : ℝ) * ((2001 : ℝ)).rpow (49999 / 100000 : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have h01 : (0 : Fin 2001) ≠ (1 : Fin 2001) := by decide
  have hR : R.card = 2 := by
    have hRdef : R = insert (0 : Fin 2001) ({1} : Finset (Fin 2001)) := rfl
    rw [hRdef, Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
  have hC : C.card = 1 := by simp [C]
  have harea : ((2001 : ℕ) : ℝ) * ((2001 : ℕ) : ℝ) ≤ (R.card : ℝ) * (C.card : ℝ) *
      Real.rpow (2 : ℝ) ((100000 : ℝ) * (A.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    rw [hrank]
    have hRc : (2 : ℝ) ≤ (R.card : ℝ) := by rw [hR]; norm_num
    have hnum : ((2001 : ℕ) : ℝ) * ((2001 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (21 : ℕ) := by norm_num
    calc ((2001 : ℕ) : ℝ) * ((2001 : ℕ) : ℝ)
        ≤ 2 * (2 : ℝ) ^ (21 : ℕ) := hnum
      _ ≤ (R.card : ℝ) * (C.card : ℝ) *
            Real.rpow (2 : ℝ) ((100000 : ℝ) * ((2001 : ℝ)).rpow (49999 / 100000 : ℝ)) := by
          rw [hC]
          have hmul : (2 : ℝ) * (2 : ℝ) ^ (21 : ℕ) ≤
              (R.card : ℝ) * Real.rpow (2 : ℝ)
                ((100000 : ℝ) * ((2001 : ℝ)).rpow (49999 / 100000 : ℝ)) :=
            mul_le_mul hRc h21 (by norm_num) (by positivity)
          linarith
  obtain ⟨b, hb, hcard, _⟩ :=
    h 100000 (by norm_num) 2001 2001 A (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hbin (by omega) R C harea
  have hsmall : R.card * C.card ≤ 2 := by
    rw [hC, hR]
  rcases hb with rfl | rfl
  · have hz : A (0 : Fin 2001) (0 : Fin 2001) = 1 := by simp [A]
    have hmem : ((0 : Fin 2001), (0 : Fin 2001)) ∈
        {x16 ∈ R.product C | A x16.1 x16.2 ≠ (0 : ℝ)} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_singleton_self _
      · rw [hz]; norm_num
    have h1 : 1 ≤ {x16 ∈ R.product C | A x16.1 x16.2 ≠ (0 : ℝ)}.card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    rw [hrank] at hcard
    omega
  · have hne : (1 : Fin 2001) ≠ 0 := by decide
    have hz : A (1 : Fin 2001) (0 : Fin 2001) = 0 := by simp [A, hne]
    have hmem : ((1 : Fin 2001), (0 : Fin 2001)) ∈
        {x16 ∈ R.product C | A x16.1 x16.2 ≠ (1 : ℝ)} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Finset.mem_singleton_self _
      · rw [hz]; norm_num
    have h1 : 1 ≤ {x16 ∈ R.product C | A x16.1 x16.2 ≠ (1 : ℝ)}.card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    rw [hrank] at hcard
    omega

theorem Conjectures.Cuts.Refute6a33fdce60b9fa53f6511a1c : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (2000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x10 : Fin x3) (x11 : Fin x4), x5 x10 x11 = (0 : ℝ) ∨ x5 x10 x11 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∀ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x15 : ℝ), (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧ (4 : ℕ) * (x5.rank + (1 : ℕ)) * {x16 ∈ x12.product x13 | x5 x16.1 x16.2 ≠ x15}.card ≤ x12.card * x13.card ∧ (0 : ℝ) < x1) := by
  first
  | exact refutation
