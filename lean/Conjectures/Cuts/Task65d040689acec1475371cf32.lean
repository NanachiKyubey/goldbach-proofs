import Mathlib

theorem Conjectures.Cuts.Task65d040689acec1475371cf32 : ((∀ (x1 x2 x3 : ℕ), x1 = x2 ^ (2 : ℕ) + x3 ^ (2 : ℕ) + (1 : ℕ) → x2 < x1.sqrt + (1 : ℕ) ∧ x3 < x1.sqrt + (1 : ℕ) ∧ x1 ≤ x2 ^ (2 : ℕ) + x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x2 ^ (2 : ℕ) + x3 ^ (2 : ℕ) + (1 : ℕ) ≤ x1) ∧ ∀ x1 < (18 : ℕ), Even x1 → x1 % (9 : ℕ) ≠ (5 : ℕ) → x1 % (9 : ℕ) ≠ (8 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), x6 < (18 : ℕ) ∧ x7 < (18 : ℕ) ∧ x6.Coprime (18 : ℕ) ∧ x7.Coprime (18 : ℕ) ∧ (x6 + x7) % (18 : ℕ) = x1 ∧ (∃ (x8 : ℕ) (x9 : ℕ), x8 < (18 : ℕ) ∧ x9 < (18 : ℕ) ∧ (x8 ^ (2 : ℕ) + x9 ^ (2 : ℕ) + (1 : ℕ)) % (18 : ℕ) = x6) ∧ ∃ (x8 : ℕ) (x9 : ℕ), x8 < (18 : ℕ) ∧ x9 < (18 : ℕ) ∧ (x8 ^ (2 : ℕ) + x9 ^ (2 : ℕ) + (1 : ℕ)) % (18 : ℕ) = x7) := by
  constructor
  · intro p a b hp
    have ha : a < p.sqrt + 1 := by
      have h : a * a ≤ p := by nlinarith
      have hs := Nat.le_sqrt.mpr h
      omega
    have hb : b < p.sqrt + 1 := by
      have h : b * b ≤ p := by nlinarith
      have hs := Nat.le_sqrt.mpr h
      omega
    exact ⟨ha, hb, by omega, by omega⟩
  · have hFin : ∀ r ∈ Finset.range 18, Even r → r % 9 ≠ 5 → r % 9 ≠ 8 →
        ∃ u ∈ Finset.range 18, ∃ v ∈ Finset.range 18,
          u.Coprime 18 ∧ v.Coprime 18 ∧ (u + v) % 18 = r ∧
          (∃ a ∈ Finset.range 18, ∃ b ∈ Finset.range 18, (a ^ 2 + b ^ 2 + 1) % 18 = u) ∧
          (∃ a ∈ Finset.range 18, ∃ b ∈ Finset.range 18, (a ^ 2 + b ^ 2 + 1) % 18 = v) := by
      decide
    intro r hr18 hrEven hr5 hr8
    obtain ⟨u, hu, v, hv, huc, hvc, hsum, ⟨a₁, ha₁, b₁, hb₁, huSq⟩, ⟨a₂, ha₂, b₂, hb₂, hvSq⟩⟩ :=
      hFin r (Finset.mem_range.mpr hr18) hrEven hr5 hr8
    exact ⟨u, v, Finset.mem_range.mp hu, Finset.mem_range.mp hv, huc, hvc, hsum,
      ⟨a₁, b₁, Finset.mem_range.mp ha₁, Finset.mem_range.mp hb₁, huSq⟩,
      ⟨a₂, b₂, Finset.mem_range.mp ha₂, Finset.mem_range.mp hb₂, hvSq⟩⟩
