import Mathlib

-- child 1 en: Express the norm of the digit-box exponential product Fourier pairing against any finite set as the exact count of digit tuples landing in that set.
-- child 1 zh: 将数位盒指数乘积与任意有限集的傅里叶配对范数精确化简为落入该集合的数位元组个数。
-- child 2 en: Bound the number of varying-box base-b digit tuples landing in any finite set of even Goldbach exceptions with a uniform power saving.
-- child 2 zh: 对落入任意偶数哥德巴赫例外有限集中的可变数位盒元组个数给出一致幂次节省上界。

theorem Conjectures.Cuts.Cut68625dab134e3bae1aa2f783
    (h_fourier : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 x6 : ℕ) (x7 : ℕ → Finset ℕ) (x9 : Finset ℕ), have x10 : Finset (Fin x6 → ℕ) := Fintype.piFinset (fun (x12 : Fin x6) => x7 (↑x12 : ℕ)); ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ = (↑({f ∈ x10 | (∑ x12 : Fin x6, f x12 * x2 ^ (↑x12 : ℕ)) ∈ x9}.card) : ℝ))
    (h_comb : ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → have x10 : Finset (Fin x6 → ℕ) := Fintype.piFinset (fun (x12 : Fin x6) => x7 (↑x12 : ℕ)); (↑({f ∈ x10 | (∑ x12 : Fin x6, f x12 * x2 ^ (↑x12 : ℕ)) ∈ x9}.card) : ℝ) ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4)) := by
  intro x1 x2 hx2
  obtain ⟨x4, x5, hx4_pos, hx4_lt1, hx5_pos, hbound⟩ := h_comb x2 hx2
  refine ⟨x4, x5, hx4_pos, hx4_lt1, hx5_pos, fun x6 x7 hx7 x9 hx9 => ?_⟩
  have hf := h_fourier x2 x6 x7 x9
  have hb := hbound x6 x7 hx7 x9 hx9
  dsimp only at hf hb
  rw [hf]
  exact hb
