import Mathlib

-- child 1 zh: 将解析例外集限制到 m ≡ 4 (mod 6) 的 Chen–Chen 剩余类。
-- child 1 en: Restrict the analytic exceptional set to the Chen–Chen class m ≡ 4 (mod 6).
-- child 2 zh: 将解析例外集限制到 m ≡ 0 (mod 6) 的普通与剥因子混合剩余类。
-- child 2 en: Restrict the analytic exceptional set to the mixed class m ≡ 0 (mod 6).
-- child 3 zh: 将解析例外集限制到 m ≡ 2 (mod 6) 的双剥因子剩余类。
-- child 3 en: Restrict the analytic exceptional set to the doubly stripped class m ≡ 2 (mod 6).

theorem Conjectures.Cuts.Cutf52b1836598c596f8ddb1b55
    (h₁ : by
      classical
      let R : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}
      let s : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ)
      let c : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (a + (2 : ℕ)) / (3 : ℕ) else a + (2 : ℕ)
      let A : ℕ → ℕ → Prop := fun a u =>
        (3 : ℕ) < (18 : ℕ) * u + a ∧ Nat.Prime ((18 : ℕ) * u + a) ∧
          (s a * u + c a).primeFactorsList.length ≤ (2 : ℕ)
      exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, (2 : ℕ) ≤ X → (1000000 : ℕ) < X →
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧
          ∀ m ∈ Finset.Icc (4 : ℕ) X, m ∉ E → m % (6 : ℕ) = (4 : ℕ) →
            ∀ a ∈ R, ∀ b ∈ R, (a + b) % (18 : ℕ) = m % (18 : ℕ) →
              ∃ u v : ℕ, A a u ∧ A b v ∧
                (18 : ℕ) * u + a + ((18 : ℕ) * v + b) = m)
    (h₂ : by
      classical
      let R : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}
      let s : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ)
      let c : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (a + (2 : ℕ)) / (3 : ℕ) else a + (2 : ℕ)
      let A : ℕ → ℕ → Prop := fun a u =>
        (3 : ℕ) < (18 : ℕ) * u + a ∧ Nat.Prime ((18 : ℕ) * u + a) ∧
          (s a * u + c a).primeFactorsList.length ≤ (2 : ℕ)
      exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, (2 : ℕ) ≤ X → (1000000 : ℕ) < X →
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧
          ∀ m ∈ Finset.Icc (4 : ℕ) X, m ∉ E → m % (6 : ℕ) = (0 : ℕ) →
            ∀ a ∈ R, ∀ b ∈ R, (a + b) % (18 : ℕ) = m % (18 : ℕ) →
              ∃ u v : ℕ, A a u ∧ A b v ∧
                (18 : ℕ) * u + a + ((18 : ℕ) * v + b) = m)
    (h₃ : by
      classical
      let R : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}
      let s : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ)
      let c : ℕ → ℕ := fun a => if a % (3 : ℕ) = (1 : ℕ) then (a + (2 : ℕ)) / (3 : ℕ) else a + (2 : ℕ)
      let A : ℕ → ℕ → Prop := fun a u =>
        (3 : ℕ) < (18 : ℕ) * u + a ∧ Nat.Prime ((18 : ℕ) * u + a) ∧
          (s a * u + c a).primeFactorsList.length ≤ (2 : ℕ)
      exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, (2 : ℕ) ≤ X → (1000000 : ℕ) < X →
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧
          ∀ m ∈ Finset.Icc (4 : ℕ) X, m ∉ E → m % (6 : ℕ) = (2 : ℕ) →
            ∀ a ∈ R, ∀ b ∈ R, (a + b) % (18 : ℕ) = m % (18 : ℕ) →
              ∃ u v : ℕ, A a u ∧ A b v ∧
                (18 : ℕ) * u + a + ((18 : ℕ) * v + b) = m) :
    (have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => if x2 % (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ); have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ); have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6)); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (1000000 : ℕ) < x7 → ∃ (x10 : Finset ℕ), ↑x10.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧ ∀ x11 ∈ Finset.Icc (4 : ℕ) x7, x11 ∉ x10 → Even x11 → ∀ x15 ∈ x1, ∀ x17 ∈ x1, (x15 + x17) % (18 : ℕ) = x11 % (18 : ℕ) → (∀ (x20 : ℕ), Nat.Prime x20 → (5 : ℕ) ≤ x20 → ∀ (x23 : ZMod x20), ∃ (x24 : ZMod x20), x5 x20 x15 x24 * x5 x20 x17 (x23 - x24) ≠ (0 : ZMod x20)) → ∃ (x21 : ℕ) (x22 : ℕ), x4 x15 x21 ∧ x4 x17 x22 ∧ (18 : ℕ) * x21 + x15 + ((18 : ℕ) * x22 + x17) = x11) := by
  classical
  dsimp only
  dsimp only at h₁ h₂ h₃
  rcases h₁ with ⟨C₁, hC₁, h₁⟩
  rcases h₂ with ⟨C₂, hC₂, h₂⟩
  rcases h₃ with ⟨C₃, hC₃, h₃⟩
  refine ⟨C₁ + C₂ + C₃, add_pos (add_pos hC₁ hC₂) hC₃, fun X hX hXhi => ?_⟩
  obtain ⟨E₁, hE₁, hm₁⟩ := h₁ X hX hXhi
  obtain ⟨E₂, hE₂, hm₂⟩ := h₂ X hX hXhi
  obtain ⟨E₃, hE₃, hm₃⟩ := h₃ X hX hXhi
  let E : Finset ℕ := E₁ ∪ E₂ ∪ E₃
  refine ⟨E, ?_, ?_⟩
  · have hcard_nat : E.card ≤ E₁.card + E₂.card + E₃.card := by
      dsimp only [E]
      calc
        (E₁ ∪ E₂ ∪ E₃).card ≤ (E₁ ∪ E₂).card + E₃.card :=
          Finset.card_union_le _ _
        _ ≤ E₁.card + E₂.card + E₃.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    calc
      (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
        exact_mod_cast hcard_nat
      _ ≤ C₁ * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) +
          C₂ * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) +
          C₃ * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by
        exact add_le_add (add_le_add hE₁ hE₂) hE₃
      _ = (C₁ + C₂ + C₃) * (X : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by ring
  · intro m hm hme _ a ha b hb hab _
    have hne₁ : m ∉ E₁ := by
      intro h
      apply hme
      simp only [E, Finset.mem_union]
      exact Or.inl (Or.inl h)
    have hne₂ : m ∉ E₂ := by
      intro h
      apply hme
      simp only [E, Finset.mem_union]
      exact Or.inl (Or.inr h)
    have hne₃ : m ∉ E₃ := by
      intro h
      apply hme
      simp only [E, Finset.mem_union]
      exact Or.inr h
    have hmod : m % (6 : ℕ) = 0 ∨ m % (6 : ℕ) = 2 ∨ m % (6 : ℕ) = 4 := by
      rcases ‹Even m› with ⟨k, hk⟩
      omega
    rcases hmod with h0 | h2 | h4
    · exact hm₂ m hm hne₂ h0 a ha b hb hab
    · exact hm₃ m hm hne₃ h2 a ha b hb hab
    · exact hm₁ m hm hne₁ h4 a ha b hb hab
