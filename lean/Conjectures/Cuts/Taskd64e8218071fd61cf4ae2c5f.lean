import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

theorem Conjectures.Cuts.Taskd64e8218071fd61cf4ae2c5f : ∀ (x1 : ℕ), (∫ (x2 : ℝ) in (0 : ℝ)..(1 : ℝ), {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ) ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(Nat.log (2 : ℕ) (x1 + (2 : ℕ))) ^ (2 : ℕ) / (↑x4 * ↑x1)}.indicator (fun (x3 : ℝ) => (∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), (if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * -↑x1 * x3) * Complex.I)) x2).re + (∫ (x2 : ℝ) in (0 : ℝ)..(1 : ℝ), {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ) ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(Nat.log (2 : ℕ) (x1 + (2 : ℕ))) ^ (2 : ℕ) / (↑x4 * ↑x1)}ᶜ.indicator (fun (x3 : ℝ) => (∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), (if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * -↑x1 * x3) * Complex.I)) x2).re = ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)), (if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ)) * if Nat.Prime (x1 - x2) then Real.log (↑x1 - ↑x2) else (0 : ℝ) := by
  intro n
  let w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
  have conv : (∑ k ∈ Finset.range (n + 1), w k * w (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log (k : ℝ) else 0) *
        (if (n-k).Prime then Real.log ((n:ℝ) - k) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
    simp only [w, Nat.cast_sub hkn]
  rw [← conv]
  have h := congrArg Complex.re (Conjectures.Goldbach.FourSevenths.Coefficient n)
  simpa only [w, Complex.add_re, Complex.ofReal_re, Nat.cast_pow, Nat.cast_ofNat,
    apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, mul_assoc] using h