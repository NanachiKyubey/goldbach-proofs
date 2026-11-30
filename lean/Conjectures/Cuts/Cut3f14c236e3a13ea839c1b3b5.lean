import Mathlib

theorem Conjectures.Cuts.Cut3f14c236e3a13ea839c1b3b5
    (h₁ : ∀ n ≥ 4, n % 4 = 0 →
      ∃ e ∈ {e ∈ Finset.Icc (1 : ℕ) n | (1 : ℕ) ≤ e ∧ ((2 : ℕ) ^ e) ^ (2 : ℕ) ≤ n},
        ({p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - (2 : ℕ) ^ e - p) ∧
          p + (n - (2 : ℕ) ^ e - p) ≤ (3 : ℕ) * p ∧
          (3 : ℕ) * p ≤ (2 : ℕ) * (p + (n - (2 : ℕ) ^ e - p))}.card ≠ 0))
    (h₂ : ∀ n ≥ 4, n % 4 = 2 →
      ∃ e ∈ {e ∈ Finset.Icc (1 : ℕ) n | (1 : ℕ) ≤ e ∧ ((2 : ℕ) ^ e) ^ (2 : ℕ) ≤ n},
        ({p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - (2 : ℕ) ^ e - p) ∧
          p + (n - (2 : ℕ) ^ e - p) ≤ (3 : ℕ) * p ∧
          (3 : ℕ) * p ≤ (2 : ℕ) * (p + (n - (2 : ℕ) ^ e - p))}.card ≠ 0)) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 →
      {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧
        {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧
          Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧
          x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧
          (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)}.card <
        {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card ∧
        (0 : ℕ) ≤ x2) := by
  refine ⟨4, ?_⟩
  intro n hn heven
  rcases heven with ⟨k, hk⟩
  let E : Finset ℕ := {e ∈ Finset.Icc (1 : ℕ) n | (1 : ℕ) ≤ e ∧ ((2 : ℕ) ^ e) ^ (2 : ℕ) ≤ n}
  let B : Finset ℕ := {e ∈ Finset.Icc (1 : ℕ) n | (1 : ℕ) ≤ e ∧ ((2 : ℕ) ^ e) ^ (2 : ℕ) ≤ n ∧
    {p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - (2 : ℕ) ^ e - p) ∧
      p + (n - (2 : ℕ) ^ e - p) ≤ (3 : ℕ) * p ∧
      (3 : ℕ) * p ≤ (2 : ℕ) * (p + (n - (2 : ℕ) ^ e - p))}.card = 0}
  change B.card < E.card ∧ 0 ≤ n
  constructor
  · have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
    have hex : ∃ e ∈ E,
        ({p ∈ Finset.range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - (2 : ℕ) ^ e - p) ∧
          p + (n - (2 : ℕ) ^ e - p) ≤ (3 : ℕ) * p ∧
          (3 : ℕ) * p ≤ (2 : ℕ) * (p + (n - (2 : ℕ) ^ e - p))}.card ≠ 0) := by
      rcases hmod with hmod | hmod
      · obtain ⟨e, he, hp⟩ := h₁ n hn hmod
        exact ⟨e, he, hp⟩
      · obtain ⟨e, he, hp⟩ := h₂ n hn hmod
        exact ⟨e, he, hp⟩
    obtain ⟨e, heE, hpe⟩ := hex
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro e' heB
      simp only [B, Finset.mem_filter] at heB
      rcases heB with ⟨heIcc, ⟨hepos, hebound, hzero⟩⟩
      simp only [E, Finset.mem_filter]
      exact ⟨heIcc, ⟨hepos, hebound⟩⟩
    · intro hEq
      have heNotB : e ∉ B := by
        simp only [B, Finset.mem_filter]
        rintro ⟨_, ⟨_, ⟨_, hzero⟩⟩⟩
        exact hpe hzero
      have heB : e ∈ B := hEq.symm ▸ heE
      exact heNotB heB
  · omega
