import Mathlib

theorem Conjectures.Cuts.Task264bc24b726f0f4e57b498e9 : (∀ x1 < (91 : ℕ), (∃ (x3 : ℕ) (x4 : ℕ), x3 < (91 : ℕ) ∧ x4 < (91 : ℕ) ∧ (x3 * (x3 + (2 : ℕ)) * x4 * (x4 + (2 : ℕ))).Coprime (91 : ℕ) ∧ (x3 + x4) % (91 : ℕ) = x1 ∧ (∃ (x5 : ℕ), x5 ^ (3 : ℕ) % (7 : ℕ) = x3 % (7 : ℕ)) ∧ ∃ (x5 : ℕ), x5 ^ (3 : ℕ) % (13 : ℕ) = x4 % (13 : ℕ)) ↔ x1 % (7 : ℕ) ≠ (6 : ℕ) ∧ ∃ (x3 : ℕ) (x4 : ℕ), x3 < (91 : ℕ) ∧ x4 < (91 : ℕ) ∧ (x3 * (x3 + (2 : ℕ)) * x4 * (x4 + (2 : ℕ))).Coprime (91 : ℕ) ∧ (x3 + x4) % (91 : ℕ) = x1 ∧ (∀ (x5 : ℕ), x5 % (91 : ℕ) = x3 → ∃ (x7 : ℕ), x7 ^ (3 : ℕ) % (7 : ℕ) = x5 % (7 : ℕ)) ∧ ∀ (x5 : ℕ), x5 % (91 : ℕ) = x4 → ∃ (x7 : ℕ), x7 ^ (3 : ℕ) % (13 : ℕ) = x5 % (13 : ℕ)) := by
  have hNo6 : ∀ u₀ ∈ Finset.range 7, ∀ a₀ ∈ Finset.range 7, ∀ b₀ ∈ Finset.range 7,
      u₀ ^ 3 % 7 = a₀ → (a₀ * (a₀ + 2) * b₀ * (b₀ + 2)) % 7 ≠ 0 → (a₀ + b₀) % 7 ≠ 6 := by
    decide
  have hTable : ∀ r ∈ Finset.range 91, r % 7 ≠ 6 →
      let a7 := if r % 7 = 1 then 6 else 1
      let b7 := (r + 7 - a7) % 7
      let b13 := if r % 13 = 1 ∨ r % 13 = 12 then 8 else 1
      let a13 := (r + 13 - b13) % 13
      let a := (78 * a7 + 14 * a13) % 91
      let b := (78 * b7 + 14 * b13) % 91
      let u := a7
      let v := if r % 13 = 1 ∨ r % 13 = 12 then 2 else 1
      a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
        (a + b) % 91 = r ∧ u ^ 3 % 7 = a % 7 ∧ v ^ 3 % 13 = b % 13 := by
    decide
  intro r hr
  constructor
  · rintro ⟨a, b, _, _, hcop, hsum, ⟨u, hu⟩, _⟩
    have hr7 : r % 7 ≠ 6 := by
      have hu0 : (u % 7) ^ 3 % 7 = a % 7 := by rw [← Nat.pow_mod, hu]
      have hnz : ((a % 7) * ((a % 7) + 2) * (b % 7) * ((b % 7) + 2)) % 7 ≠ 0 := by
        intro hzero
        have hmod : (a * (a + 2) * b * (b + 2)) % 7 = 0 := by
          simpa [Nat.mul_mod, Nat.add_mod] using hzero
        have hdvd : 7 ∣ a * (a + 2) * b * (b + 2) := Nat.dvd_of_mod_eq_zero hmod
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) hdvd (by decide : 7 ∣ 91) hcop
      have hsum7 : ((a % 7) + (b % 7)) % 7 = r % 7 := by
        rw [← Nat.add_mod, ← Nat.mod_mod_of_dvd (a + b) (by decide : 7 ∣ 91), hsum]
      rw [← hsum7]
      exact hNo6 (u % 7) (Finset.mem_range.mpr (Nat.mod_lt u (by decide)))
        (a % 7) (Finset.mem_range.mpr (Nat.mod_lt a (by decide)))
        (b % 7) (Finset.mem_range.mpr (Nat.mod_lt b (by decide))) hu0 hnz
    refine ⟨hr7, ?_⟩
    have ht := hTable r (Finset.mem_range.mpr hr) hr7
    dsimp only at ht
    rcases ht with ⟨ha91, hb91, hcop', hsum', hu7, hv13⟩
    refine ⟨_, _, ha91, hb91, hcop', hsum', ?_, ?_⟩
    · intro p hp
      have hp7 : p % 7 = ((78 * (if r % 7 = 1 then 6 else 1) +
          14 * ((r + 13 - if r % 13 = 1 ∨ r % 13 = 12 then 8 else 1) % 13)) % 91) % 7 := by
        rw [← Nat.mod_mod_of_dvd p (by decide : 7 ∣ 91), hp]
      exact ⟨if r % 7 = 1 then 6 else 1, hu7.trans hp7.symm⟩
    · intro q hq
      have hq13 : q % 13 = ((78 * ((r + 7 - if r % 7 = 1 then 6 else 1) % 7) +
          14 * if r % 13 = 1 ∨ r % 13 = 12 then 8 else 1) % 91) % 13 := by
        rw [← Nat.mod_mod_of_dvd q (by decide : 13 ∣ 91), hq]
      exact ⟨if r % 13 = 1 ∨ r % 13 = 12 then 2 else 1, hv13.trans hq13.symm⟩
  · rintro ⟨_, a, b, ha, hb, hcop, hsum, hpLift, hqLift⟩
    exact ⟨a, b, ha, hb, hcop, hsum,
      hpLift a (Nat.mod_eq_of_lt ha), hqLift b (Nat.mod_eq_of_lt hb)⟩
