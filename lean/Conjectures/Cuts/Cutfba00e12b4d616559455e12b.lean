import Mathlib

-- child 1 zh: 完整区间版本（数字集含上半数字、至少三个数字）的哥猜例外幂节省——真正的解析核。
-- child 1 en: The full-range version (upper-half digit present, at least three digits) of the power-saving Goldbach exception bound; this is the analytic core.
-- child 2 zh: 允许词计数的归一化：完整区间的数字串个数不超过数字集大小乘以上半区间的数字串个数加一。
-- child 2 en: Normalization by the number of admissible words: the full-range word count is at most the digit-set size times one plus the half-range count.

theorem Conjectures.Cuts.Cutfba00e12b4d616559455e12b
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x4 ∈ x3, x1 / (2 : ℕ) ≤ x4) → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑(((Finset.range (x1 ^ x9)).filter (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1)).filter (fun x10 => Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11))).card ≤ x8 * ((1 : ℝ) + ↑((Finset.range (x1 ^ x9)).filter (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1)).card) ^ ((1 : ℝ) - x7))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (∃ x4 ∈ x3, x1 / (2 : ℕ) ≤ x4) → ∀ (x9 : ℕ), (1 : ℝ) + ↑((Finset.range (x1 ^ x9)).filter (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1)).card ≤ (2 * (x3.card : ℝ)) * (1 + ↑((Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9)).filter (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1)).card)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), ↑{x11 ∈ {x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  intro x1 hx1 x3 hx3 hc2 hc3 hupper
  obtain ⟨dlt, C0, hd0, hd1, hC0, hbound⟩ := h₁ x1 hx1 x3 hx3 hc2 hc3 hupper
  have hDpos : (0 : ℝ) < (x3.card : ℝ) := by
    have : 0 < x3.card := by omega
    exact_mod_cast this
  refine ⟨dlt, C0 * (2 * (x3.card : ℝ)) ^ (1 - dlt), hd0, hd1, ?_, ?_⟩
  · exact mul_pos hC0 (Real.rpow_pos_of_pos (by linarith) _)
  · intro k
    set Sf : Finset ℕ := (Finset.range (x1 ^ k)).filter
      (fun x10 => (∀ x11 < k, x10 / x1 ^ x11 % x1 ∈ x3) ∧
        ∀ x11 < k, x11 + (1 : ℕ) < k → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) with hSf
    set Sh : Finset ℕ := (Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter
      (fun x10 => (∀ x11 < k, x10 / x1 ^ x11 % x1 ∈ x3) ∧
        ∀ x11 < k, x11 + (1 : ℕ) < k → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) with hSh
    set Bf : Finset ℕ := Sf.filter
      (fun x10 => Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)) with hBf
    set Bh : Finset ℕ := Sh.filter
      (fun x10 => Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)) with hBh
    have hsub : Sh ⊆ Sf := by
      intro n hn
      rw [hSh] at hn
      rw [hSf]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2, (Finset.mem_filter.mp hn).2⟩
    have hbad : Bh ⊆ Bf := by
      intro n hn
      rw [hBh] at hn
      rw [hBf]
      exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
    have hcard : Bh.card ≤ Bf.card := Finset.card_le_card hbad
    have hcardR : (Bh.card : ℝ) ≤ (Bf.card : ℝ) := by exact_mod_cast hcard
    have hb : (Bf.card : ℝ) ≤ C0 * (1 + (Sf.card : ℝ)) ^ (1 - dlt) := by
      rw [hBf, hSf]
      exact hbound k
    have hc : (1 : ℝ) + (Sf.card : ℝ) ≤ (2 * (x3.card : ℝ)) * (1 + (Sh.card : ℝ)) := by
      rw [hSf, hSh]
      exact h₂ x1 hx1 x3 hx3 hc2 hupper k
    have hexp : (0 : ℝ) ≤ 1 - dlt := by linarith
    have hmono : ((1 : ℝ) + (Sf.card : ℝ)) ^ (1 - dlt) ≤
        ((2 * (x3.card : ℝ)) * (1 + (Sh.card : ℝ))) ^ (1 - dlt) :=
      Real.rpow_le_rpow (by positivity) hc hexp
    have hsplit : ((2 * (x3.card : ℝ)) * (1 + (Sh.card : ℝ))) ^ (1 - dlt) =
        (2 * (x3.card : ℝ)) ^ (1 - dlt) * ((1 : ℝ) + (Sh.card : ℝ)) ^ (1 - dlt) :=
      Real.mul_rpow (by positivity) (by positivity)
    calc (Bh.card : ℝ) ≤ (Bf.card : ℝ) := hcardR
      _ ≤ C0 * (1 + (Sf.card : ℝ)) ^ (1 - dlt) := hb
      _ ≤ C0 * ((2 * (x3.card : ℝ)) * (1 + (Sh.card : ℝ))) ^ (1 - dlt) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hC0)
      _ = C0 * (2 * (x3.card : ℝ)) ^ (1 - dlt) * ((1 : ℝ) + (Sh.card : ℝ)) ^ (1 - dlt) := by
          rw [hsplit]; ring
