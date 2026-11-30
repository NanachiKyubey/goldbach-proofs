import Mathlib

-- child 1 en: Express the norm of the weighted digit-product Fourier pairing against any finite set as the exact count of digit tuples whose weighted sum lies in that set.
-- child 1 zh: 将加权数位乘积与任意有限集的傅里叶配对范数精确化简为加权和落入该集合的数位元组个数。
-- child 2 en: Bound the number of folded mirror-weight digit tuples landing in any finite set of even Goldbach exceptions by a uniform power saving in the palindromic box size.
-- child 2 zh: 对落入任意偶数哥德巴赫例外有限集中的折叠镜像加权数位元组个数给出关于回文盒大小的一致幂次节省上界。

theorem Conjectures.Cuts.Cutf4ac0d8058e052443f725922
    (h_fourier : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x10 : ℕ) (x4 : Finset ℕ) (x11 : Fin x10 → ℕ) (x12 : Finset ℕ), have x13 : Finset (Fin x10 → ℕ) := Fintype.piFinset (fun (_ : Fin x10) => x4); ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ = (↑({f ∈ x13 | (∑ x16 : Fin x10, f x16 * x11 x16) ∈ x12}.card) : ℝ))
    (h_comb : ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∀ x4 ⊆ Finset.range x2, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ); have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ)); ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → have x13 : Finset (Fin x10 → ℕ) := Fintype.piFinset (fun (_ : Fin x10) => x4); (↑({f ∈ x13 | (∑ x16 : Fin x10, f x16 * x11 x16) ∈ x12}.card) : ℝ) ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∀ x4 ⊆ Finset.range x2, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ); have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ)); ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)) := by
  intro x1 x2 hx2 x4 hx4_sub hx4_card
  obtain ⟨x7, x8, hx7_pos, hx7_lt1, hx8_pos, hbound⟩ := h_comb x2 hx2 x4 hx4_sub hx4_card
  refine ⟨x7, x8, hx7_pos, hx7_lt1, hx8_pos, fun x9 => ?_⟩
  dsimp only
  intro x12 hx12_sub hx12_exc
  let x10 : ℕ := (x9 + 1) / 2
  let x11 : Fin x10 → ℕ := fun i =>
    if 2 * (↑i : ℕ) + 1 = x9 then x2 ^ (↑i : ℕ) else x2 ^ (↑i : ℕ) + x2 ^ (x9 - 1 - (↑i : ℕ))
  have hf := h_fourier x10 x4 x11 x12
  have hb := hbound x9 x12 hx12_sub hx12_exc
  dsimp only at hf hb
  change ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤
    x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)
  rw [hf]
  exact hb
