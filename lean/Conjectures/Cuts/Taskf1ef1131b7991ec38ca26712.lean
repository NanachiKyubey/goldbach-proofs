import Mathlib

namespace Conjectures.Cuts.Taskf1ef1131b7991ec38ca26712_aux

/-- Base-`b` digits of a number below `b ^ n`, all at most `(b-1)/2`: the number is
below `b ^ n / 2`, and it reaches `b ^ n / 2` only when every digit equals `(b-1)/2`. -/
lemma bound_aux {b m n : ℕ} (hb : 2 ≤ b) (hm : m < b ^ n)
    (hd : ∀ j < n, 2 * (m / b ^ j % b) + 1 ≤ b) :
    2 * m + 1 ≤ b ^ n ∧ (2 * m + 1 = b ^ n → ∀ j < n, 2 * (m / b ^ j % b) + 1 = b) := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | succ n ih =>
    have hb0 : 0 < b := by omega
    have hq : m / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb0, ← pow_succ]
      exact hm
    have h2r : 2 * (m % b) + 1 ≤ b := by
      have := hd 0 (Nat.succ_pos n)
      simpa using this
    have hdig : ∀ j < n, 2 * ((m / b) / b ^ j % b) + 1 ≤ b := by
      intro j hj
      have h := hd (j + 1) (by omega)
      have hpow : b ^ (j + 1) = b * b ^ j := by ring
      rw [hpow, ← Nat.div_div_eq_div_mul] at h
      exact h
    obtain ⟨h1, h2⟩ := ih (m := m / b) hq hdig
    have hdm : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
    have hdecomp : 2 * m + 1 = b * (2 * (m / b)) + 2 * (m % b) + 1 := by
      have hring : b * (2 * (m / b)) = 2 * (b * (m / b)) := by ring
      omega
    have hring2 : b * (2 * (m / b)) + b = b * (2 * (m / b) + 1) := by ring
    have hpow : b ^ (n + 1) = b * b ^ n := by ring
    have hchain1 : 2 * m + 1 ≤ b * (2 * (m / b) + 1) := by omega
    have hchain2 : b * (2 * (m / b) + 1) ≤ b * b ^ n := Nat.mul_le_mul_left b h1
    refine ⟨by omega, ?_⟩
    intro heq j hj
    have hA : b * (2 * (m / b) + 1) = b * b ^ n := by omega
    have hB : 2 * (m / b) + 1 = b ^ n := Nat.eq_of_mul_eq_mul_left hb0 hA
    have hC : 2 * (m % b) + 1 = b := by omega
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      simpa using hC
    · have hj' : j - 1 < n := by omega
      have hstep := h2 hB (j - 1) hj'
      have hp2 : b ^ (j - 1 + 1) = b * b ^ (j - 1) := by ring
      have hjeq : j - 1 + 1 = j := by omega
      rw [hjeq] at hp2
      rw [Nat.div_div_eq_div_mul, ← hp2] at hstep
      exact hstep

end Conjectures.Cuts.Taskf1ef1131b7991ec38ca26712_aux

theorem Conjectures.Cuts.Taskf1ef1131b7991ec38ca26712 :
∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → (¬∃ x8 ∈ x3, x1 ≤ (2 : ℕ) * x8) → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (2 : ℕ) ≤ x11 → ↑{x13 ∈ {x13 ∈ Finset.Ico (x1 ^ x11 / (2 : ℕ)) (x1 ^ x11) | (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1} | Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + (1 : ℕ)), Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card ≤ x10 * ((1 : ℝ) + ↑{x13 ∈ Finset.Ico (x1 ^ x11 / (2 : ℕ)) (x1 ^ x11) | (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧ ∀ x14 < x11, x14 + (1 : ℕ) < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x9) := by
  intro x1 hx1 x3 _ _ _ _ hnoreach
  have hA : ∀ d ∈ x3, 2 * d + 1 ≤ x1 := by
    intro d hd
    by_contra h
    exact hnoreach ⟨d, hd, by omega⟩
  refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x11 hx11
  have hempty : {x13 ∈ Finset.Ico (x1 ^ x11 / 2) (x1 ^ x11) |
      (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧
      ∀ x14 < x11, x14 + 1 < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + 1) % x1} = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    obtain ⟨⟨hlo, hhi⟩, hdig, hne⟩ := hm
    obtain ⟨hb1, hrig⟩ :=
      Conjectures.Cuts.Taskf1ef1131b7991ec38ca26712_aux.bound_aux hx1 hhi
        (fun j hj => hA _ (hdig j hj))
    by_cases heq : 2 * m + 1 = x1 ^ x11
    · have h0 := hrig heq 0 (by omega)
      have h1d := hrig heq 1 (by omega)
      have hne01 : m / x1 ^ 0 % x1 ≠ m / x1 ^ (0 + 1) % x1 := hne 0 (by omega) (by omega)
      simp at h0 h1d hne01
      omega
    · have hdiv : 2 * (x1 ^ x11 / 2) + x1 ^ x11 % 2 = x1 ^ x11 := Nat.div_add_mod (x1 ^ x11) 2
      have hmod : x1 ^ x11 % 2 < 2 := Nat.mod_lt _ (by omega)
      omega
  have hcard1 : {x13 ∈ Finset.Ico (x1 ^ x11 / 2) (x1 ^ x11) |
      (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧
      ∀ x14 < x11, x14 + 1 < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + 1) % x1}.card = 0 := by
    rw [hempty]; rfl
  have hcard2 : {x13 ∈ {x13 ∈ Finset.Ico (x1 ^ x11 / 2) (x1 ^ x11) |
      (∀ x14 < x11, x13 / x1 ^ x14 % x1 ∈ x3) ∧
      ∀ x14 < x11, x14 + 1 < x11 → x13 / x1 ^ x14 % x1 ≠ x13 / x1 ^ (x14 + 1) % x1} |
      Even x13 ∧ ¬∃ x14 ∈ Finset.range (x13 + 1), Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card = 0 := by
    rw [hempty]; simp
  rw [hcard1, hcard2]
  simp
