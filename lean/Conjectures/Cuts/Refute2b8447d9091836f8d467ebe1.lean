import Mathlib

/-- Refutation of `L-goldbach-cut-869e5e336c8f3b56d06dbe8e`:
take `x2 = 1`, `x4 = 2`, `x6 = 2`.  Then `x10 = {1}`, the left-hand count is `1`
(`1 % 4 = 1`), and `1` is neither a prime plus two powers of two nor a prime plus three
powers of two (a prime `p < 2` does not exist).  So the inequality reads `2 ≤ 0`. -/
theorem neg_Task869e5e336c8f3b56d06dbe8e :
    ¬ (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∀ (x4 : ℕ),       (1 : ℕ) ≤ x4 →         ∀ (x6 : ℕ),           x4 ≤ x6 →             x6 < (2 : ℕ) * x4 →               Even x6 →                 have x10 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x6);                 ((1 : ℝ) + x2) * ↑{x11 ∈ x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card ≤ ↑{x11 ∈ Finset.filter (x1 (2 : ℕ)) x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card + ↑{x11 ∈ Finset.filter (x1 (3 : ℕ)) x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card) := by
  intro h
  have hh := h 1 one_pos 2 (by decide) 2 (by decide) (by decide) (by decide)
  simp only [] at hh
  -- the base finset
  have hbase : Finset.filter Odd (Finset.Ioo (0 : ℕ) 2) = {1} := by decide
  -- `1` is not of the form `prime + k powers of two` for `k = 2, 3`
  have hp : ∀ k : ℕ, ¬ ((fun (a b : ℕ) => ∃ (x3 : Fin (b + (1 : ℕ)))
      (x4 : Fin a → Fin (b + (1 : ℕ))), Nat.Prime ↑x3 ∧
      b = ↑x3 + ∑ x5 : Fin a, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) k 1) := by
    intro k ⟨x3, x4, hprime, _⟩
    have h2 : 2 ≤ (x3 : ℕ) := Nat.Prime.two_le hprime
    have h3 : (x3 : ℕ) < 2 := x3.isLt
    omega
  have hL : ({x11 ∈ Finset.filter Odd (Finset.Ioo (0 : ℕ) 2) | x11 % (4 : ℕ) = (1 : ℕ)} :
      Finset ℕ).card = 1 := by decide
  have hR2 : ({x11 ∈ Finset.filter
      ((fun (a b : ℕ) => ∃ (x3 : Fin (b + (1 : ℕ))) (x4 : Fin a → Fin (b + (1 : ℕ))),
        Nat.Prime ↑x3 ∧ b = ↑x3 + ∑ x5 : Fin a, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) 2)
      (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x11 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    obtain ⟨hn1, hnR⟩ := Finset.mem_filter.mp hn
    have hn1' : n = 1 := Finset.mem_singleton.mp (by rw [← hbase]; exact hn1)
    subst hn1'
    exfalso
    exact hp 2 hnR
  have hR3 : ({x11 ∈ Finset.filter
      ((fun (a b : ℕ) => ∃ (x3 : Fin (b + (1 : ℕ))) (x4 : Fin a → Fin (b + (1 : ℕ))),
        Nat.Prime ↑x3 ∧ b = ↑x3 + ∑ x5 : Fin a, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) 3)
      (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x11 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    obtain ⟨hn1, hnR⟩ := Finset.mem_filter.mp hn
    have hn1' : n = 1 := Finset.mem_singleton.mp (by rw [← hbase]; exact hn1)
    subst hn1'
    exfalso
    exact hp 3 hnR
  rw [hL, hR2, hR3] at hh
  norm_num at hh

theorem Conjectures.Cuts.Refute2b8447d9091836f8d467ebe1 : ¬ (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∀ (x4 : ℕ),       (1 : ℕ) ≤ x4 →         ∀ (x6 : ℕ),           x4 ≤ x6 →             x6 < (2 : ℕ) * x4 →               Even x6 →                 have x10 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x6);                 ((1 : ℝ) + x2) * ↑{x11 ∈ x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card ≤ ↑{x11 ∈ Finset.filter (x1 (2 : ℕ)) x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card + ↑{x11 ∈ Finset.filter (x1 (3 : ℕ)) x10 | x11 % (4 : ℕ) = (1 : ℕ)}.card) := by
  first
  | exact neg_Task869e5e336c8f3b56d06dbe8e
