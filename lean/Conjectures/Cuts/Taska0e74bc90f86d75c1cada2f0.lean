import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

/-!
Short-window twin-prime cut: for every `x1 > 0` and all large `X`, the von Mangoldt
contamination of the strict window `(X, 51 X / 50)` coming from indices that are not twin
primes is at most `x1 * X`.

Route: the accepted `Conjectures.TwinPrimes.SharpWindowContamination` bounds the normalized
contamination by `C * log(2+X)^3 / √X`, so the unnormalized sum is at most
`C * log(2+X)^3 * √X`; the growth lemma below (adapted from the accepted
`L-twin-primes-cut-41287dcb348940361406fd06` proof) shows that any fixed multiple of
`log(2+X)^3 * √X` is eventually below `x1 * X`.
-/

namespace Conjectures.Cuts.Taska0e74bc90f86d75c1cada2f0_aux

/-- The sum over a single filter with a conjunction equals the sum over the two nested
filters. -/
lemma sum_single_filter (X : ℕ) :
    (∑ n ∈ Finset.range (2*X+1) with X < n ∧ 50*n < 51*X ∧ ¬(Nat.Prime n ∧ Nat.Prime (n+2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2))
      = (((Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X)).filter
          (fun n => ¬(Nat.Prime n ∧ Nat.Prime (n+2)))).sum
          (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> tauto

/-- Any fixed multiple of `log(2+X)^3 √X` is eventually absorbed by `x1 * X`.  Write
`Z = X^{1/8}` (three nested square roots, so `Z^8 = X` and `Z^4 = √X`); for `X ≥ 4`,
`log(2+X) ≤ 2 log X = 16 log Z ≤ 16 Z`, so it suffices that `Z ≥ 4096 K / x1`.
Adapted from the accepted `L-twin-primes-cut-41287dcb348940361406fd06` proof. -/
lemma growth (x1 K : ℝ) (hx1 : 0 < x1) (hK : 0 ≤ K) :
    ∃ x3 : ℕ, ∀ x4 : ℕ, x3 ≤ x4 →
      K * Real.log (2+(x4:ℝ))^3 * Real.sqrt (x4:ℝ) ≤ x1 * (x4:ℝ) := by
  set A : ℝ := 4096 * K / x1 with hAdef
  have hA : 0 ≤ A := by positivity
  obtain ⟨x3, hx3⟩ := exists_nat_ge (max 4 (A ^ 8))
  refine ⟨x3, fun x4 hx4 => ?_⟩
  have hx3x4 : (x3:ℝ) ≤ (x4:ℝ) := by exact_mod_cast hx4
  have hX4 : (4:ℝ) ≤ (x4:ℝ) := le_trans (le_max_left _ _) (le_trans hx3 hx3x4)
  have hXA : A ^ 8 ≤ (x4:ℝ) := le_trans (le_max_right _ _) (le_trans hx3 hx3x4)
  have hX0 : (0:ℝ) ≤ (x4:ℝ) := by positivity
  set X : ℝ := (x4:ℝ)
  set Z : ℝ := Real.sqrt (Real.sqrt (Real.sqrt X))
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hZ2 : Z ^ 2 = Real.sqrt (Real.sqrt X) := by
    rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hZ4 : Z ^ 4 = Real.sqrt X := by
    calc Z ^ 4 = (Z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt X)) ^ 2 := by rw [hZ2]
      _ = Real.sqrt X := by rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hZ8 : Z ^ 8 = X := by
    calc Z ^ 8 = (Z ^ 4) ^ 2 := by ring
      _ = (Real.sqrt X) ^ 2 := by rw [hZ4]
      _ = X := by rw [sq]; exact Real.mul_self_sqrt hX0
  have hZpos : 0 < Z := by
    by_contra h
    have hle : Z ≤ 0 := le_of_not_gt h
    have hz : Z = 0 := le_antisymm hle hZ0
    have h0 : Z ^ 8 = 0 := by rw [hz]; ring
    linarith [hZ8]
  have hZA : A ≤ Z := by
    have hstep : Real.sqrt (A ^ 8) ≤ Real.sqrt X := Real.sqrt_le_sqrt hXA
    have hstep2 : Real.sqrt (Real.sqrt (A ^ 8)) ≤ Real.sqrt (Real.sqrt X) :=
      Real.sqrt_le_sqrt hstep
    have hstep3 : Real.sqrt (Real.sqrt (Real.sqrt (A ^ 8))) ≤ Z :=
      Real.sqrt_le_sqrt hstep2
    have e1 : Real.sqrt (A ^ 8) = A ^ 4 := by
      have h : A ^ 8 = (A ^ 4) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e2 : Real.sqrt (A ^ 4) = A ^ 2 := by
      have h : A ^ 4 = (A ^ 2) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e3 : Real.sqrt (A ^ 2) = A := Real.sqrt_sq hA
    rw [e1, e2, e3] at hstep3
    exact hstep3
  have hx1A : 4096 * K ≤ x1 * Z := by
    have h1 : x1 * A ≤ x1 * Z := mul_le_mul_of_nonneg_left hZA (le_of_lt hx1)
    have h2 : x1 * A = 4096 * K := by
      rw [hAdef]
      field_simp
    linarith
  have hlogZ : Real.log Z ≤ Z := le_trans (Real.log_le_sub_one_of_pos hZpos) (by linarith)
  have hlogX : Real.log X ≤ 8 * Z := by
    calc Real.log X = Real.log (Z ^ 8) := by rw [hZ8]
      _ = 8 * Real.log Z := Real.log_pow Z 8
      _ ≤ 8 * Z := by gcongr
  have hlog2 : Real.log (2 + X) ≤ 16 * Z := by
    have hle : 2 + X ≤ X ^ 2 := by nlinarith
    calc Real.log (2 + X) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log X := Real.log_pow X 2
      _ ≤ 16 * Z := by linarith
  have hlog2nn : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have hlog3 : Real.log (2 + X)^3 ≤ (16 * Z)^3 := pow_le_pow_left₀ hlog2nn hlog2 3
  have hmain : K * Real.log (2 + X)^3 * Real.sqrt X ≤ x1 * X := by
    calc K * Real.log (2 + X)^3 * Real.sqrt X
        = K * Real.log (2 + X)^3 * Z ^ 4 := by rw [hZ4]
      _ ≤ K * (16 * Z)^3 * Z ^ 4 := by
          have h : K * Real.log (2 + X)^3 ≤ K * (16 * Z)^3 :=
            mul_le_mul_of_nonneg_left hlog3 hK
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = 4096 * K * Z ^ 7 := by ring
      _ ≤ x1 * Z * Z ^ 7 := mul_le_mul_of_nonneg_right hx1A (by positivity)
      _ = x1 * Z ^ 8 := by ring
      _ = x1 * X := by rw [hZ8]
  exact hmain

end Conjectures.Cuts.Taska0e74bc90f86d75c1cada2f0_aux

theorem Conjectures.Cuts.Taska0e74bc90f86d75c1cada2f0 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∑ x6 ∈ Finset.range ((2 : ℕ) * x4 + (1 : ℕ)) with x4 < x6 ∧ (50 : ℕ) * x6 < (51 : ℕ) * x4 ∧ ¬(Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))), ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x6 + (2 : ℕ)) ≤ x1 * ↑x4 := by
  intro x1 hx1
  have hSW := Conjectures.TwinPrimes.SharpWindowContamination
  dsimp only at hSW
  obtain ⟨C, hCpos, hC⟩ := hSW
  obtain ⟨x3, hx3⟩ := Conjectures.Cuts.Taska0e74bc90f86d75c1cada2f0_aux.growth x1 C hx1 (le_of_lt hCpos)
  refine ⟨max x3 2, fun x4 hx4 => ?_⟩
  have hx4x3 : x3 ≤ x4 := le_trans (le_max_left _ _) hx4
  have hx42 : 2 ≤ x4 := le_trans (le_max_right _ _) hx4
  have hX : (0:ℝ) < (x4:ℝ) := by exact_mod_cast (show 0 < x4 by omega)
  -- the normalized bound of the accepted module, rewritten with our single filter
  have hnorm := hC x4 hx42
  rw [← Conjectures.Cuts.Taska0e74bc90f86d75c1cada2f0_aux.sum_single_filter x4] at hnorm
  have hbound : (∑ x6 ∈ Finset.range ((2 : ℕ) * x4 + (1 : ℕ)) with x4 < x6 ∧ (50 : ℕ) * x6 < (51 : ℕ) * x4 ∧ ¬(Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))), ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x6 + (2 : ℕ)))
      ≤ C * Real.log (2+(x4:ℝ))^3 * Real.sqrt (x4:ℝ) := by
    have h1 := (div_le_iff₀ hX).mp hnorm
    have hrhs : C * Real.log (2+(x4:ℝ))^3 / Real.sqrt (x4:ℝ) * (x4:ℝ)
        = C * Real.log (2+(x4:ℝ))^3 * Real.sqrt (x4:ℝ) := by
      have hsq : Real.sqrt (x4:ℝ) * Real.sqrt (x4:ℝ) = (x4:ℝ) :=
        Real.mul_self_sqrt (le_of_lt hX)
      have hne : Real.sqrt (x4:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX)
      calc C * Real.log (2+(x4:ℝ))^3 / Real.sqrt (x4:ℝ) * (x4:ℝ)
          = C * Real.log (2+(x4:ℝ))^3 / Real.sqrt (x4:ℝ) * (Real.sqrt (x4:ℝ) * Real.sqrt (x4:ℝ)) := by
            rw [hsq]
        _ = C * Real.log (2+(x4:ℝ))^3 * Real.sqrt (x4:ℝ) := by
            field_simp
    rw [hrhs] at h1
    exact h1
  exact le_trans hbound (hx3 x4 hx4x3)
