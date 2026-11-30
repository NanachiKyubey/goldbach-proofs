import Mathlib
import Conjectures.Goldbach.Type2MovingDiagonalMoment
import Conjectures.Goldbach.ContinuousParseval

open Finset MeasureTheory GoldbachTransitionSquare

private theorem band_energy_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ U L B : ℕ,
      (∑ m ∈ range (n + 1), (band U L B ArithmeticFunction.vonMangoldt m)^2) ≤
        K * (n : ℝ)^(513 / 512 : ℝ) := by
  obtain ⟨C, hC, hdiv⟩ := TypeTwoDiagonal.fine_divisor_envelope
  let D : ℝ := 3072 * C^2
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hDp : 0 < D := by dsimp [D]; positivity
  refine ⟨2 * D^2, by positivity, ?_⟩
  intro n hn U L B
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  let z := TypeTwoDiagonal.scale n
  have hz : 0 ≤ z := by dsimp [z, TypeTwoDiagonal.scale]; positivity
  have hlog : Real.log (n : ℝ) ≤ 3072 * z :=
    (Real.log_le_rpow_div (x := (n : ℝ)) (Nat.cast_nonneg n)
      (by norm_num : (0 : ℝ) < 1 / 3072)).trans_eq (by dsimp [z, TypeTwoDiagonal.scale]; ring)
  have hw : (C * z)^2 * Real.log (n : ℝ) ≤ D * z^3 :=
    (mul_le_mul_of_nonneg_left hlog (sq_nonneg (C * z))).trans_eq (by dsimp [D]; ring)
  have hw0 : 0 ≤ (C * z)^2 * Real.log (n : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg hn1)
  have hb := band_l2 n U L B hn (hdiv n)
    (fun b => le_of_eq (abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := b))))
  change (∑ m ∈ range (n + 1), (band U L B ArithmeticFunction.vonMangoldt m)^2) ≤
    (n + 1 : ℕ) * ((C * z)^2 * Real.log (n : ℝ))^2 at hb
  have hpow : z^6 = (n : ℝ)^(1 / 512 : ℝ) := by
    have h := TypeTwoDiagonal.scale_power n 6
    norm_num at h
    simpa only [z, one_div] using h
  have hexp : (n : ℝ) * z^6 = (n : ℝ)^(513 / 512 : ℝ) := by
    calc
      _ = (n : ℝ)^(1 : ℝ) * (n : ℝ)^(1 / 512 : ℝ) := by rw [hpow, Real.rpow_one]
      _ = (n : ℝ)^((1 : ℝ) + 1 / 512) := (Real.rpow_add hnp _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (n + 1 : ℕ) * ((C * z)^2 * Real.log (n : ℝ))^2 := hb
    _ ≤ (n + 1 : ℕ) * (D * z^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2) (Nat.cast_nonneg _)
    _ ≤ (2 * (n : ℝ)) * (D * z^3)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      push_cast
      linarith
    _ = 2 * D^2 * ((n : ℝ) * z^6) := by ring
    _ = _ := by rw [hexp]


theorem Conjectures.Cuts.Task06b479dcd2cbd464050fb173 : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x8 ≤ x9 → x9 ≤ (3 : ℕ) * x8 → Even x9 → ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x5 x9 (x1 x9 (1 / 3 : ℝ)) (x1 x9 (2 / 3 : ℝ)) x14‖ ^ (2 : ℕ) ≤ x6 * (↑x8 : ℝ) ^ (260 / 512 : ℝ) * (↑(x8.sqrt + (1 : ℕ)) : ℝ)) := by
  intro x1 x2 x3 x4 x5
  obtain ⟨K, hK, hbound⟩ := band_energy_bound
  refine ⟨K * (3 : ℝ)^(513 / 512 : ℝ), by positivity, 1, ?_⟩
  intro X n hX hXn hnX hnEven
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX1
  have hn : 1 ≤ n := hX.trans hXn
  have hp := Conjectures.Goldbach.ContinuousParseval n
    (band (x2 n) (x1 n (1 / 3)) (x1 n (2 / 3)) ArithmeticFunction.vonMangoldt)
  change (∫ t in (0 : ℝ)..1, ‖x5 n (x1 n (1 / 3)) (x1 n (2 / 3)) t‖^2) =
    ∑ m ∈ range (n + 1),
      (band (x2 n) (x1 n (1 / 3)) (x1 n (2 / 3)) ArithmeticFunction.vonMangoldt m)^2 at hp
  rw [hp]
  have hscale : (n : ℝ)^(513 / 512 : ℝ) ≤
      (3 : ℝ)^(513 / 512 : ℝ) * (X : ℝ)^(513 / 512 : ℝ) := by
    calc
      _ ≤ (3 * (X : ℝ))^(513 / 512 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnX) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
  have hpower : (X : ℝ)^(513 / 512 : ℝ) ≤
      (X : ℝ)^(260 / 512 : ℝ) * (X.sqrt + 1 : ℕ) := by
    calc
      _ ≤ (X : ℝ)^((260 / 512 : ℝ) + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ)^(260 / 512 : ℝ) * Real.sqrt (X : ℝ) := by
        rw [Real.rpow_add hXp, Real.sqrt_eq_rpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_add, Nat.cast_one] using (Real.real_sqrt_le_nat_sqrt_succ (a := X)))
        (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  calc
    _ ≤ K * (n : ℝ)^(513 / 512 : ℝ) := hbound n hn _ _ _
    _ ≤ K * ((3 : ℝ)^(513 / 512 : ℝ) * (X : ℝ)^(513 / 512 : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale hK.le
    _ = (K * (3 : ℝ)^(513 / 512 : ℝ)) * (X : ℝ)^(513 / 512 : ℝ) := by ring
    _ ≤ (K * (3 : ℝ)^(513 / 512 : ℝ)) *
        ((X : ℝ)^(260 / 512 : ℝ) * (X.sqrt + 1 : ℕ)) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by ring
