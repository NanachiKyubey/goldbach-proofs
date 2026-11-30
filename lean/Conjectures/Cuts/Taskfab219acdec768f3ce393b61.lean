import Mathlib

theorem Conjectures.Cuts.Taskfab219acdec768f3ce393b61 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x9;                     have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                     have x14 : (Fin (3 : ℕ) → ℕ) → Fin (4 : ℕ) → ℕ := fun (x14 : Fin (3 : ℕ) → ℕ) => ![x14 (0 : Fin (3 : ℕ)), x14 (0 : Fin (3 : ℕ)), x14 (1 : Fin (3 : ℕ)), x14 (2 : Fin (3 : ℕ))];                     have x15 : Finset ((Fin (3 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x11.product x12 | (2 : ℤ) * Polynomial.eval (↑(x15.1 (0 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x15.1 (1 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x15.1 (2 : Fin (3 : ℕ)))) x1 = x13 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (4 : ℕ))), x15.2 ≠ x14 x15.1 ∘ ⇑x16};                     ↑x15.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro x1 _ x3 hx3
  refine ⟨128, by norm_num, ?_⟩
  intro x6 h6a h6b
  have h62 : x6 = 2 := by omega
  subst h62
  intro x9 hx9
  dsimp only
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ x3 := Real.one_le_rpow (by norm_num) hx3.le
  have hsub : ({p ∈ (Fintype.piFinset fun _ : Fin 3 => x9).product
        (Fintype.piFinset fun _ : Fin 4 => x9) | (2 : ℤ) * Polynomial.eval (↑(p.1 (0 : Fin 3))) x1 +
        Polynomial.eval (↑(p.1 (1 : Fin 3))) x1 + Polynomial.eval (↑(p.1 (2 : Fin 3))) x1 =
        (∑ i : Fin 4, Polynomial.eval (↑(p.2 i)) x1) ∧
        ∀ (σ : Equiv.Perm (Fin 4)), p.2 ≠ (fun (q : Fin 3 → ℕ) => ![q 0, q 0, q 1, q 2]) p.1 ∘ ⇑σ} : Finset _).card ≤
      ((Fintype.piFinset fun _ : Fin 3 => x9).product
        (Fintype.piFinset fun _ : Fin 4 => x9)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hprod : ((Fintype.piFinset fun _ : Fin 3 => x9).product
        (Fintype.piFinset fun _ : Fin 4 => x9)).card = x9.card ^ 3 * x9.card ^ 4 := by
    have h := Finset.card_product (Fintype.piFinset fun _ : Fin 3 => x9)
      (Fintype.piFinset fun _ : Fin 4 => x9)
    have h3 : (Fintype.piFinset fun _ : Fin 3 => x9).card = x9.card ^ 3 :=
      Fintype.card_piFinset_const x9 3
    have h4 : (Fintype.piFinset fun _ : Fin 4 => x9).card = x9.card ^ 4 :=
      Fintype.card_piFinset_const x9 4
    rw [h3, h4] at h
    exact h
  have hcard : (({p ∈ (Fintype.piFinset fun _ : Fin 3 => x9).product
        (Fintype.piFinset fun _ : Fin 4 => x9) | (2 : ℤ) * Polynomial.eval (↑(p.1 (0 : Fin 3))) x1 +
        Polynomial.eval (↑(p.1 (1 : Fin 3))) x1 + Polynomial.eval (↑(p.1 (2 : Fin 3))) x1 =
        (∑ i : Fin 4, Polynomial.eval (↑(p.2 i)) x1) ∧
        ∀ (σ : Equiv.Perm (Fin 4)), p.2 ≠ (fun (q : Fin 3 → ℕ) => ![q 0, q 0, q 1, q 2]) p.1 ∘ ⇑σ} : Finset _).card : ℝ) ≤
      (x9.card : ℝ) ^ 7 := by
    have h7 : x9.card ^ 3 * x9.card ^ 4 = x9.card ^ 7 := by rw [← Nat.pow_add]
    have hle : ({p ∈ (Fintype.piFinset fun _ : Fin 3 => x9).product
        (Fintype.piFinset fun _ : Fin 4 => x9) | (2 : ℤ) * Polynomial.eval (↑(p.1 (0 : Fin 3))) x1 +
        Polynomial.eval (↑(p.1 (1 : Fin 3))) x1 + Polynomial.eval (↑(p.1 (2 : Fin 3))) x1 =
        (∑ i : Fin 4, Polynomial.eval (↑(p.2 i)) x1) ∧
        ∀ (σ : Equiv.Perm (Fin 4)), p.2 ≠ (fun (q : Fin 3 → ℕ) => ![q 0, q 0, q 1, q 2]) p.1 ∘ ⇑σ} : Finset _).card ≤
        x9.card ^ 7 := by
      refine le_trans hsub ?_
      rw [hprod, h7]
    exact_mod_cast hle
  have hc : x9.card ≤ 2 := by
    calc x9.card ≤ (Finset.Icc (1 : ℕ) 2).card := Finset.card_le_card hx9
    _ = 2 := by decide
  have hcases : x9.card = 0 ∨ x9.card = 1 ∨ x9.card = 2 := by omega
  have hR : (x9.card : ℝ) ^ 7 ≤ 128 * ((2 : ℕ) : ℝ) ^ x3 * (x9.card : ℝ) ^
      (if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
    by_cases hd : x1.natDegree = (3 : ℕ)
    · simp only [hd, ite_true]
      rcases hcases with h0 | h1c | h2c
      · rw [h0]; norm_num
      · rw [h1c]; norm_num; nlinarith
      · rw [h2c]; norm_num; nlinarith
    · simp only [hd, ite_false]
      rcases hcases with h0 | h1c | h2c
      · rw [h0]; norm_num
      · rw [h1c]; norm_num; nlinarith
      · rw [h2c]; norm_num; nlinarith
  exact le_trans hcard hR
