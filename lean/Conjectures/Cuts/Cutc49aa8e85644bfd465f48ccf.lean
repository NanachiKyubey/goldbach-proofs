import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间内，高次素数幂对孪生冯·曼戈尔特相关和的贡献为 o(X)。
-- child 1 en: The higher prime power contribution to the dyadic von Mangoldt twin correlation is o(X).
-- child 2 zh: 对任意大的 X，二倍区间内的冯·曼戈尔特孪生相关和可达到 c * X 的正线性下界。
-- child 2 en: The dyadic von Mangoldt twin correlation has a positive linear lower bound along unbounded X.

theorem Conjectures.Cuts.Cutc49aa8e85644bfd465f48ccf
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
      ∑ n ∈ {n ∈ Finset.Ioc X (2 * X) | ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))},
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) ≤ ε * (X : ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
      c * (X : ℝ) ≤ ∑ n ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨c, hc, hcorr⟩ := h₂
  obtain ⟨N₀, herr⟩ := h₁ (c / 2) (by linarith)
  refine ⟨c / 8, by linarith, ?_⟩
  intro B
  obtain ⟨X, hXgt, hsum⟩ := hcorr (max B (max N₀ 4))
  have hBX : B < X := (le_max_left B (max N₀ 4)).trans_lt hXgt
  have hLower : max N₀ 4 ≤ X := (le_max_right B (max N₀ 4)).trans hXgt.le
  have hN₀X : N₀ ≤ X := (le_max_left N₀ 4).trans hLower
  have h4X : 4 ≤ X := (le_max_right N₀ 4).trans hLower
  let I := Finset.Ioc X (2 * X)
  let P := {n ∈ I | Nat.Prime n ∧ Nat.Prime (n + 2)}
  let weight (n : ℕ) := ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)
  change c * (X : ℝ) ≤ ∑ n ∈ I, weight n at hsum
  rw [← Finset.sum_filter_add_sum_filter_not I (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))
    weight] at hsum
  have herror := herr X hN₀X
  change (∑ n ∈ {n ∈ I | ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))}, weight n) ≤
    (c / 2) * (X : ℝ) at herror
  have h4Real : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h4X
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [h4Real])
  have hSquare : 2 * (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
    have hProduct := mul_nonneg (show 0 ≤ (X : ℝ) by positivity)
      (show 0 ≤ (X : ℝ) - 4 by linarith only [h4Real])
    nlinarith only [h4Real, hProduct]
  have hWeightBound (m : ℕ) (hm : 0 < m) (hmX : m ≤ 2 * X + 2) :
      ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log (X : ℝ) := by
    have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmReal : (m : ℝ) ≤ 2 * (X : ℝ) + 2 := by exact_mod_cast hmX
    have hLogBound := Real.log_le_log hmPos (hmReal.trans hSquare)
    rw [Real.log_pow, Nat.cast_ofNat] at hLogBound
    exact ArithmeticFunction.vonMangoldt_le_log.trans hLogBound
  have hprime : (∑ n ∈ P, weight n) ≤ (P.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ n ∈ P, 4 * Real.log (X : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hnLower, hnUpper⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        calc
          weight n ≤ (2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) :=
            mul_le_mul (hWeightBound n (by omega) (by omega))
              (hWeightBound (n + 2) (by omega) (by omega))
              ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by norm_num) hlog.le)
          _ = 4 * Real.log (X : ℝ) ^ 2 := by ring
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcount : (c / 2) * (X : ℝ) ≤ (P.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
    change c * (X : ℝ) ≤ (∑ n ∈ P, weight n) +
      ∑ n ∈ {n ∈ I | ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))}, weight n at hsum
    nlinarith only [hsum, herror, hprime]
  refine ⟨X, hBX, ?_⟩
  change c / 8 * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ (P.card : ℝ)
  rw [div_le_iff₀ (sq_pos_of_pos hlog)]
  nlinarith only [hcount]
