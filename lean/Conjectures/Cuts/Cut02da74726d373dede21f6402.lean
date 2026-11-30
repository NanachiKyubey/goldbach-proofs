import Mathlib

-- child 1 zh: 三次多项式只需处理集合大小的三次方超过 M 的 ε 次方的情形。
-- child 1 en: For cubic polynomials, it suffices to handle supports with cardinality cubed greater than M to the power epsilon.
-- child 2 zh: 四次及以上多项式只需处理集合大小的四次方超过 M 的 ε 次方的情形。
-- child 2 en: For polynomials of degree at least four, it suffices to handle supports with cardinality to the fourth power greater than M to the power epsilon.

theorem Conjectures.Cuts.Cut02da74726d373dede21f6402
    (cubicDense : ∀ (P : Polynomial ℤ), P.natDegree = 3 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
          ∀ A ⊆ Finset.Icc 1 M, (M : ℝ) ^ ε < (A.card : ℝ) ^ 3 →
            let tuples := Fintype.piFinset (fun _ : Fin 4 => A)
            let score := fun t : Fin 4 → ℕ => ∑ i : Fin 4, P.eval (t i : ℤ)
            let collisions := (tuples.product tuples).filter (fun t =>
              score t.1 = score t.2 ∧ ∀ σ : Equiv.Perm (Fin 4), t.2 ≠ t.1 ∘ σ)
            (↑(collisions.filter (fun t => ∀ i j : Fin 4, t.1 i ≠ t.2 j)).card : ℝ) ≤
              C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5)
    (higherDense : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
          ∀ A ⊆ Finset.Icc 1 M, (M : ℝ) ^ ε < (A.card : ℝ) ^ 4 →
            let tuples := Fintype.piFinset (fun _ : Fin 4 => A)
            let score := fun t : Fin 4 → ℕ => ∑ i : Fin 4, P.eval (t i : ℤ)
            let collisions := (tuples.product tuples).filter (fun t =>
              score t.1 = score t.2 ∧ ∀ σ : Equiv.Perm (Fin 4), t.2 ≠ t.1 ∘ σ)
            (↑(collisions.filter (fun t => ∀ i j : Fin 4, t.1 i ≠ t.2 j)).card : ℝ) ≤
              C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14};                     ↑{x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ)), x14.1 x15 ≠ x14.2 x16}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  intro P degree ε epsilon_pos epsilon_le_one
  let count (A : Finset ℕ) : ℕ :=
    let tuples := Fintype.piFinset (fun _ : Fin 4 => A)
    let score := fun t : Fin 4 → ℕ => ∑ i : Fin 4, P.eval (t i : ℤ)
    let collisions := (tuples.product tuples).filter (fun t =>
      score t.1 = score t.2 ∧ ∀ σ : Equiv.Perm (Fin 4), t.2 ≠ t.1 ∘ σ)
    (collisions.filter (fun t => ∀ i j : Fin 4, t.1 i ≠ t.2 j)).card
  have count_le (A : Finset ℕ) : (count A : ℝ) ≤ (A.card : ℝ) ^ 8 := by
    have bound : count A ≤ A.card ^ 8 := by
      unfold count
      refine (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans ?_)
      let tuples := Fintype.piFinset (fun _ : Fin 4 => A)
      change (tuples ×ˢ tuples).card ≤ _
      rw [Finset.card_product]
      have card_tuples : tuples.card = A.card ^ 4 := by
        simp [tuples]
      rw [card_tuples, ← pow_add]
    exact_mod_cast bound
  have extend (power extra : ℕ) (sum_powers : extra + power = 8)
      (dense : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
        ∀ A ⊆ Finset.Icc 1 M, (M : ℝ) ^ ε < (A.card : ℝ) ^ extra →
          (count A : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ power) :
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        (count A : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ power := by
    obtain ⟨C, C_pos, dense_bound⟩ := dense
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro M M_lower A A_subset
    by_cases large : (M : ℝ) ^ ε < (A.card : ℝ) ^ extra
    · calc
        _ ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ power :=
          dense_bound M M_lower A A_subset large
        _ ≤ max 1 C * (M : ℝ) ^ ε * (A.card : ℝ) ^ power :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    · calc
        _ ≤ (A.card : ℝ) ^ 8 := count_le A
        _ = (A.card : ℝ) ^ extra * (A.card : ℝ) ^ power := by rw [← pow_add, sum_powers]
        _ ≤ (M : ℝ) ^ ε * (A.card : ℝ) ^ power :=
          mul_le_mul_of_nonneg_right (le_of_not_gt large) (by positivity)
        _ ≤ max 1 C * (M : ℝ) ^ ε * (A.card : ℝ) ^ power :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (by positivity) (le_max_left _ _)) (by positivity)
  by_cases cubic : P.natDegree = 3
  · simpa only [ite_eq_left cubic] using
      (extend 5 3 (by decide) (cubicDense P cubic ε epsilon_pos epsilon_le_one))
  · have higher : 4 ≤ P.natDegree := by omega
    simpa only [ite_eq_right cubic] using
      (extend 4 4 (by decide) (higherDense P higher ε epsilon_pos epsilon_le_one))
