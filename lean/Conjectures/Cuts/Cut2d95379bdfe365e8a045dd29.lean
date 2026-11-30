import Mathlib

-- child 1 zh: 完整区间解析核（|D| ≥ 3 且含 ≥ floor(b/2) 的数字）。
-- child 1 en: The full-range analytic core (at least three digits, one of them at least floor(b/2)).
-- child 2 zh: 归一化计数：若数字集含 d 满足 2d ≥ b，则完整区间词数被数字集大小乘以上半区间词数控制。
-- child 2 en: Normalized counting: if the digit set contains d with 2d >= b, the full-range word count is controlled by the digit-set size times the half-range count.

theorem Conjectures.Cuts.Cut2d95379bdfe365e8a045dd29
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), ↑(((Finset.range (x1 ^ x11)).filter (fun x13 => (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card ≤ x10 * ((1 : ℝ) + ↑((Finset.range (x1 ^ x11)).filter (fun x13 => (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card) ^ ((1 : ℝ) - x9))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x8 ∈ x3, x1 ≤ (2 : ℕ) * x8) → ∀ (x11 : ℕ), (1 : ℝ) + ↑((Finset.range (x1 ^ x11)).filter (fun x13 => (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card ≤ (2 * (x3.card : ℝ)) * (1 + ↑((Finset.Ico (x1 ^ x11 / (2 : ℕ)) (x1 ^ x11)).filter (fun x13 => (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → (∃ x8 ∈ x3, x1 ≤ (2 : ℕ) * x8) → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (2 : ℕ) ≤ x11 → ↑{x13 ∈ {x13 ∈ Finset.Ico (x1 ^ x11 / (2 : ℕ)) (x1 ^ x11) | (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1} | Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card ≤ x10 * ((1 : ℝ) + ↑{x13 ∈ Finset.Ico (x1 ^ x11 / (2 : ℕ)) (x1 ^ x11) | (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x9)) := by
  intro x1 hx1 x3 hx3 hc2 hc3 hupper hclean
  obtain ⟨dlt, C0, hd0, hd1, hC0, hbound⟩ := h₁ x1 hx1 x3 hx3 hc2 hc3 hupper
  have hDpos : (0 : ℝ) < (x3.card : ℝ) := by
    have : 0 < x3.card := by omega
    exact_mod_cast this
  refine ⟨dlt, C0 * (2 * (x3.card : ℝ)) ^ (1 - dlt), hd0, hd1, ?_, ?_⟩
  · exact mul_pos hC0 (Real.rpow_pos_of_pos (by linarith) _)
  · intro k hk2
    have hsub : ((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)) ⊆ ((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)) := by
      intro n hn
      have h1 := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp h1.1).2, h1.2⟩
    have hbadsub : (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))) ⊆ (((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))) := by
      intro n hn
      have h1 := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hsub h1.1, h1.2⟩
    have hcard : ((((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card : ℝ) ≤ ((((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hbadsub
    have hb : ((((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card : ℝ) ≤ C0 * (1 + (((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ)) ^ (1 - dlt) := hbound k
    have hc := h₂ x1 hx1 x3 hx3 hc2 hc3 hclean k
    have hexp : (0 : ℝ) ≤ 1 - dlt := by linarith
    have hmono : ((1 : ℝ) + (((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ)) ^ (1 - dlt) ≤
        ((2 * (x3.card : ℝ)) * (1 + (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ))) ^ (1 - dlt) :=
      Real.rpow_le_rpow (by positivity) hc hexp
    have hsplit : ((2 * (x3.card : ℝ)) * (1 + (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ))) ^ (1 - dlt) =
        (2 * (x3.card : ℝ)) ^ (1 - dlt) * ((1 : ℝ) + (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ)) ^ (1 - dlt) :=
      Real.mul_rpow (by positivity) (by positivity)
    calc ((((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card : ℝ) ≤ ((((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).filter (fun x13 => Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14))).card : ℝ) := hcard
      _ ≤ C0 * (1 + (((Finset.range (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ)) ^ (1 - dlt) := hb
      _ ≤ C0 * ((2 * (x3.card : ℝ)) * (1 + (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ))) ^ (1 - dlt) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hC0)
      _ = C0 * (2 * (x3.card : ℝ)) ^ (1 - dlt) * ((1 : ℝ) + (((Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter (fun x13 => (∀ x14 < k, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < k, x14 + (1 : ℕ) < k → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1)).card : ℝ)) ^ (1 - dlt) := by
          rw [hsplit]; ring
