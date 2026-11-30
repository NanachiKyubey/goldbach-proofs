import Mathlib

-- child 1 zh: 例外偶数中模 6 余 2 的一类，在倍增区间内仍为 o(sqrt X)。
-- child 1 en: The residue class 2 modulo 6 of exceptional even targets is o(sqrt X) in each dyadic interval.
-- child 2 zh: 例外偶数中模 6 余 4 的一类，在倍增区间内仍为 o(sqrt X)。
-- child 2 en: The residue class 4 modulo 6 of exceptional even targets is o(sqrt X) in each dyadic interval.

theorem Conjectures.Cuts.Cutb7b36932354b3038e42ade99
    (h₁ : have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ x7 % (6 : ℕ) = (2 : ℕ)}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ))
    (h₂ : have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ x7 % (6 : ℕ) = (4 : ℕ)}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ)) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ ¬(3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨N₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨N₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro X hX
  have hA := H₁ X (le_of_max_le_left hX)
  have hB := H₂ X (le_of_max_le_right hX)
  set A : Set ℕ := {x7 : ℕ | x7 ∈ (↑(Finset.Ioc X (2 * X)) : Set ℕ) ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ x7 % (6 : ℕ) = (2 : ℕ)} with hAdef
  set B : Set ℕ := {x7 : ℕ | x7 ∈ (↑(Finset.Ioc X (2 * X)) : Set ℕ) ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ x7 % (6 : ℕ) = (4 : ℕ)} with hBdef
  set S : Set ℕ := {x7 : ℕ | x7 ∈ (↑(Finset.Ioc X (2 * X)) : Set ℕ) ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ¬(3 : ℕ) ∣ x7} with hSdef
  have hfin : (A ∪ B).Finite := by
    apply Set.Finite.subset (Finset.finite_toSet (Finset.Ioc X (2 * X)))
    intro n hn
    rw [hAdef, hBdef] at hn
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hn
    rcases hn with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h
  have hsub : S ⊆ A ∪ B := by
    intro n hn
    rw [hSdef] at hn
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨hI, ⟨hby, hev, hno⟩, h3⟩ := hn
    rw [hAdef, hBdef]
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rcases hev with ⟨k, hk⟩
    subst hk
    have hgg : Even (k + k) := ⟨k, rfl⟩
    have hmod : (k + k) % 6 = 2 ∨ (k + k) % 6 = 4 := by omega
    rcases hmod with h2 | h4
    · exact Or.inl ⟨hI, ⟨hby, hgg, hno⟩, h2⟩
    · exact Or.inr ⟨hI, ⟨hby, hgg, hno⟩, h4⟩
  calc (S.ncard : ℝ) ≤ ((A ∪ B).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
        exact_mod_cast Set.ncard_union_le A B
    _ ≤ ε / 2 * √(↑X : ℝ) + ε / 2 * √(↑X : ℝ) := by linarith only [hA, hB]
    _ = ε * √(↑X : ℝ) := by ring
