import Mathlib

-- child 1 zh: 利用中国剩余定理将模 6 余 4 条件与模 91 互素可容许级数对统一提升为模 546 互素可容许级数对。
-- child 1 en: Lift mod 6 target congruence and mod 91 admissible residue pairs into unified mod 546 coprime admissible pairs via CRT.
-- child 2 zh: 对统一单模数 546 的任意互素可容许算术级数对，双陈素数表示的例外子集满足幂节省上界。
-- child 2 en: Power-saving exceptional subset bound for two-Chen representations in unified admissible residue pairs modulo 546.

theorem Conjectures.Cuts.Cutbbce2a09a436709268688f80
    (h₁ : ∀ a b : ℕ, a < 91 → b < 91 → (a * (a + 2) * b * (b + 2)).Coprime 91 →
      ∃ A B : ℕ, A < 546 ∧ B < 546 ∧ (A * (A + 2) * B * (B + 2)).Coprime 546 ∧
        A % 91 = a ∧ B % 91 = b ∧
        (∀ n : ℕ, (n % 6 = 4 ∧ (a + b) % 91 = n % 91) → (A + B) % 546 = n % 546))
    (h₂ : let ch := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2;
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ A B : ℕ, A < 546 → B < 546 → (A * (A + 2) * B * (B + 2)).Coprime 546 →
          ∀ E : Finset ℕ, E ⊆ Finset.Icc X (2 * X) →
            (∀ n ∈ E, (A + B) % 546 = n % 546 ∧
              ¬ ∃ p q : ℕ, ch p ∧ ch q ∧ p + q = n ∧ p % 546 = A ∧ q % 546 = B) →
            (E.card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 x8 : ℕ), x7 < (91 : ℕ) → x8 < (91 : ℕ) → (x7 * (x7 + (2 : ℕ)) * x8 * (x8 + (2 : ℕ))).Coprime (91 : ℕ) → ∀ x12 ⊆ Finset.Icc x5 ((2 : ℕ) * x5), (∀ x14 ∈ x12, x14 % (6 : ℕ) = (4 : ℕ) ∧ (x7 + x8) % (91 : ℕ) = x14 % (91 : ℕ) ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), x1 x16 ∧ x1 x17 ∧ x16 + x17 = x14 ∧ x16 % (91 : ℕ) = x7 ∧ x17 % (91 : ℕ) = x8) → ↑x12.card ≤ x3 * ↑x5 ^ ((1 : ℝ) - x2)) := by
  dsimp only
  obtain ⟨δ, C, hδ0, hδ1, hC, T, hT⟩ := h₂
  refine ⟨δ, C, hδ0, hδ1, hC, T, ?_⟩
  intro X hX a b ha hb hcop91 E hEsub hEbad
  obtain ⟨A, B, hA546, hB546, hcop546, hA91, hB91, hMod546⟩ := h₁ a b ha hb hcop91
  refine hT X hX A B hA546 hB546 hcop546 E hEsub ?_
  intro n hn
  obtain ⟨hn6, hsum91, hNot91⟩ := hEbad n hn
  refine ⟨hMod546 n ⟨hn6, hsum91⟩, ?_⟩
  rintro ⟨p, q, hp, hq, hpq, hp546, hq546⟩
  have hp91 : p % 91 = a := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 91 ∣ 546), hp546, hA91]
  have hq91 : q % 91 = b := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 91 ∣ 546), hq546, hB91]
  exact hNot91 ⟨p, q, hp, hq, hpq, hp91, hq91⟩
