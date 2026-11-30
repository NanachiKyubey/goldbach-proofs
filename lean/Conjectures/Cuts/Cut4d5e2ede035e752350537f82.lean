import Mathlib

-- child 1 zh: 字母表恰有两个数字：禁止相邻相同数字的数字盒内，任意偶数哥德巴赫例外子集至多为盒大小的 1-δ 次幂乘常数。
-- child 1 en: Two-digit alphabet: inside the neighbor-avoiding digit box, any subset of even Goldbach exceptions is bounded by a constant times the box size to the power 1 minus delta.
-- child 2 zh: 字母表至少三个数字：同样的盒内例外子集幂节省上界。
-- child 2 en: Alphabet of at least three digits: the same power-saving bound for exception subsets inside the box.

theorem Conjectures.Cuts.Cut4d5e2ede035e752350537f82
  (h₁ : by
    classical
    exact ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → D.card = 2 → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ n < b^k ∧ (∀ i < k, (n / b^(i)) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b^(i)) % b ≠ (n / b^(i+1)) % b) → ∀ R : Finset ℕ, (∀ n ∈ R, n ∈ S) → (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) → ((R.card : ℝ) ≤ C*(1+(S.card : ℝ))^(1-δ)))
  (h₂ : by
    classical
    exact ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ n < b^k ∧ (∀ i < k, (n / b^(i)) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b^(i)) % b ≠ (n / b^(i+1)) % b) → ∀ R : Finset ℕ, (∀ n ∈ R, n ∈ S) → (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) → ((R.card : ℝ) ≤ C*(1+(S.card : ℝ))^(1-δ)))
  : (by
    classical
    exact ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => (∀ i < k, (n / b^(i)) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b^(i)) % b ≠ (n / b^(i+1)) % b); (((S).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card : ℝ) ≤ C*(1+(S.card : ℝ))^(1-δ)) := by
  classical
  intro b hb D hD hcard
  by_cases hlt : D.card < 3
  · have hc : D.card = 2 := by omega
    obtain ⟨δ, C, hδ, hδ1, hC, h⟩ := h₁ b hb D hD hc
    refine ⟨δ, C, hδ, hδ1, hC, ?_⟩
    intro k
    dsimp only
    refine h k _ ?_ _ ?_ ?_
    · intro n
      constructor
      · intro hn
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hn
        exact ⟨Finset.mem_range.mp hm, hp⟩
      · rintro ⟨hm, hp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hp⟩
    · intro n hn
      exact (Finset.mem_filter.mp hn).1
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
  · have hge : 3 ≤ D.card := by omega
    obtain ⟨δ, C, hδ, hδ1, hC, h⟩ := h₂ b hb D hD hge
    refine ⟨δ, C, hδ, hδ1, hC, ?_⟩
    intro k
    dsimp only
    refine h k _ ?_ _ ?_ ?_
    · intro n
      constructor
      · intro hn
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hn
        exact ⟨Finset.mem_range.mp hm, hp⟩
      · rintro ⟨hm, hp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hp⟩
    · intro n hn
      exact (Finset.mem_filter.mp hn).1
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
