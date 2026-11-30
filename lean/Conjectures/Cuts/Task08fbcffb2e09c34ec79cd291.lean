import Mathlib
import Conjectures.Goldbach.MixedB13ShortEvenMean

open Filter
open scoped Topology

private theorem shortSqrtMean (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hshort : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n ≥ T, Even n → ∀ H : ℕ,
      n ≤ H ^ 2 → H ≤ n →
      (∑ j ∈ Finset.range (H + 1), a (n + 2 * j)) / ((H + 1 : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (-(13 / 512 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, Even n →
      (∑ j ∈ Finset.range (n.sqrt + 1), a (n + 2 * j)) / ((n.sqrt + 1 : ℕ) : ℝ) ≤ ε := by
  obtain ⟨C, hC, T, hT⟩ := hshort
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(13 / 512 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 512)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 2 * (C * (n : ℝ) ^ (-(13 / 512 : ℝ)))) atTop (𝓝 0) := by
    simpa using (hpow.const_mul C).const_mul 2
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 2, hlim.eventually_le_const hε]
    with n hn h₂ he
  intro heven
  have h := hT n hn heven (n.sqrt + 1) (Nat.lt_succ_sqrt' n).le
    (Nat.sqrt_lt_self (by omega : 1 < n))
  have hs := (div_le_iff₀ (by positivity)).mp h
  rw [Finset.sum_range_succ] at hs
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (∑ j ∈ Finset.range (n.sqrt + 1), a (n + 2 * j)) + a (n + 2 * (n.sqrt + 1)) :=
      le_add_of_nonneg_right (ha _)
    _ ≤ _ := hs
    _ ≤ (C * (n : ℝ) ^ (-(13 / 512 : ℝ))) * (2 * ((n.sqrt + 1 : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n.sqrt]
    _ = (2 * (C * (n : ℝ) ^ (-(13 / 512 : ℝ)))) * ((n.sqrt + 1 : ℕ) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem Conjectures.Cuts.Task08fbcffb2e09c34ec79cd291 : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x9 x13 x13.sqrt ≤ x9 x13 x13 + x10) := by
  intro cutoff low phase weight band arcs coeff a avg ε hε
  have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
  have hshort : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n ≥ T, Even n → ∀ H : ℕ,
      n ≤ H ^ 2 → H ≤ n →
      (∑ j ∈ Finset.range (H + 1), a (n + 2 * j)) / ((H + 1 : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (-(13 / 512 : ℝ)) := by
    obtain ⟨C, hC, T, hT⟩ := Conjectures.Goldbach.MixedB13ShortEvenMean
    exact ⟨C, hC, T, fun n hn he H hs hH => hT n H hn he hs hH⟩
  obtain ⟨T, hT⟩ := shortSqrtMean a ha hshort ε hε
  refine ⟨T, ?_⟩
  intro n hn he
  have hlong : 0 ≤ avg n n := div_nonneg
    (Finset.sum_nonneg fun j _ => ha _) (by positivity)
  exact (hT n hn he).trans (le_add_of_nonneg_left hlong)
