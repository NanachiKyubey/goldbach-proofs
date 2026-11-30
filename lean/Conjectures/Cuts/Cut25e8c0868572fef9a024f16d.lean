import Mathlib

-- child 1 zh: 对切换三因子半素数计数证明均匀筛上界，主项系数为切换积分。
-- child 1 en: Prove the uniform sieve upper bound for switched three-factor semiprime counts with the switching integral as its main coefficient.
-- child 2 zh: 计算切换积分，得到端点对数比值。
-- child 2 en: Evaluate the switching integral as the logarithm of the endpoint ratio.
theorem Conjectures.Cuts.Cut25e8c0868572fef9a024f16d
    (hSieve :
      ∀ [_dec : (P : Prop) → Decidable P],
      ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          (((Finset.Ico (2 : ℕ) N).filter
            (fun p : ℕ => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧
              ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
                (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤
            ((8 : ℝ) * (∫ t in τ..(1 / 2 : ℝ), 1 / t + 1 / (1 - t)) + η) *
              (((∏' (p : Nat.Primes),
                    if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1) *
                  ∏ p ∈ N.primeFactors.filter (2 < ·),
                    (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                (N : ℝ) / (Real.log (N : ℝ)) ^ 2))
    (hIntegral :
      ∀ τ : ℝ, 1 / 3 < τ → τ < 1 / 2 →
        (∫ t in τ..(1 / 2 : ℝ), 1 / t + 1 / (1 - t)) =
          Real.log ((1 - τ) / τ)) :
    (letI := Classical.propDecidable
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1
    let Θ : ℕ → ℝ :=
      fun N => (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((Finset.Ico (2 : ℕ) N).filter
          (fun p : ℕ => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧
            ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
              (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤
          ((8 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N) := by
  intro C2 Θ τ ε η hτLo hτHi hεPos hεLo hη
  letI := Classical.propDecidable
  obtain ⟨N₀, hN₀⟩ :=
    hSieve τ ε η hτLo hτHi hεPos hεLo hη
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  have hBound := hN₀ N hN hEven
  rw [hIntegral τ hτLo hτHi] at hBound
  simpa only [Θ, C2] using hBound
