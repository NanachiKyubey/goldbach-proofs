import Mathlib

-- child 1 zh: 偶移位情形。当 H 中存在两个偶数 a 小于 b 时，对每个界 B 存在 n 大于 B，使 n 加 a 与 n 加 b 同为素数。
-- child 1 en: Even-shift case. When H contains two even elements a below b, for every bound B there is n above B with n plus a and n plus b both prime.
-- child 2 zh: 奇移位情形。当 H 中存在两个奇数 a 小于 b 时，对每个界 B 存在 n 大于 B，使 n 加 a 与 n 加 b 同为素数。
-- child 2 en: Odd-shift case. When H contains two odd elements a below b, for every bound B there is n above B with n plus a and n plus b both prime.
-- 组合理由：三元组中必有两个元素同奇偶，而两种情形互斥，所以父题对每个可容许三元组都成立。
-- Composition: among three elements two share a parity and the two cases are exclusive, so the parent statement holds for every admissible triple.

theorem Conjectures.Cuts.Cut357f56dec3ceed81852bf2b2
    (h₁ : ∀ H : Finset ℕ, H.card = 3 → (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      (∃ a ∈ H, ∃ b ∈ H, a < b ∧ Even a ∧ Even b) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b))
    (h₂ : ∀ H : Finset ℕ, H.card = 3 → (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      (∃ a ∈ H, ∃ b ∈ H, a < b ∧ Odd a ∧ Odd b) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) :
    (∀ H : Finset ℕ, H.card = 3 → (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) := by
  intro H hcard hadm B
  obtain ⟨a, b, c, hab, hac, hbc, hH⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ H := by rw [hH]; simp
  have hb : b ∈ H := by rw [hH]; simp
  have hc : c ∈ H := by rw [hH]; simp
  have mk : ∀ x y : ℕ, x ∈ H → y ∈ H → x ≠ y → (Even x ∧ Even y) ∨ (Odd x ∧ Odd y) →
      (∃ u ∈ H, ∃ v ∈ H, u < v ∧ Even u ∧ Even v) ∨
      (∃ u ∈ H, ∃ v ∈ H, u < v ∧ Odd u ∧ Odd v) := by
    intro x y hx hy hne hpar
    rcases lt_trichotomy x y with h | h | h
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨x, hx, y, hy, h, h1, h2⟩
      · exact Or.inr ⟨x, hx, y, hy, h, h1, h2⟩
    · exact absurd h hne
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨y, hy, x, hx, h, h2, h1⟩
      · exact Or.inr ⟨y, hy, x, hx, h, h2, h1⟩
  have key : (∃ u ∈ H, ∃ v ∈ H, u < v ∧ Even u ∧ Even v) ∨
      (∃ u ∈ H, ∃ v ∈ H, u < v ∧ Odd u ∧ Odd v) := by
    rcases Nat.even_or_odd a with hae | hao <;>
    rcases Nat.even_or_odd b with hbe | hbo <;>
    rcases Nat.even_or_odd c with hce | hco
    · exact mk a b ha hb hab (Or.inl ⟨hae, hbe⟩)
    · exact mk a b ha hb hab (Or.inl ⟨hae, hbe⟩)
    · exact mk a c ha hc hac (Or.inl ⟨hae, hce⟩)
    · exact mk b c hb hc hbc (Or.inr ⟨hbo, hco⟩)
    · exact mk b c hb hc hbc (Or.inl ⟨hbe, hce⟩)
    · exact mk a c ha hc hac (Or.inr ⟨hao, hco⟩)
    · exact mk a b ha hb hab (Or.inr ⟨hao, hbo⟩)
    · exact mk a b ha hb hab (Or.inr ⟨hao, hbo⟩)
  rcases key with ⟨x, hx, y, hy, hxy, hxe, hye⟩ | ⟨x, hx, y, hy, hxy, hxo, hyo⟩
  · exact h₁ H hcard hadm ⟨x, hx, y, hy, hxy, hxe, hye⟩ B
  · exact h₂ H hcard hadm ⟨x, hx, y, hy, hxy, hxo, hyo⟩ B
