import Mathlib
import Conjectures.Cuts.Task6868986e1a80d3206e249a8f

open Filter

-- 命题见 goldbach-proofs/lean/Conjectures/Cuts/Cuta3eea633a6457c0d2e24d3f0.lean
-- 点态界、素数幂误差和标量比较见 goldbach-proofs/lean/Conjectures/Cuts/Task6868986e1a80d3206e249a8f.lean
theorem Conjectures.Cuts.Task2c8631bfd5cfd38509726abc : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)) := by
  intro η hη
  obtain ⟨T₁, hFull⟩ := Conjectures.Cuts.Task6868986e1a80d3206e249a8f (η / 2) (half_pos hη)
  obtain ⟨T₂, hError⟩ := FrozenFromCorrection.prime_power_error
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨T₃, hPower⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (half_pos hη)).comp hCast).eventually_ge_atTop (4 : ℝ))
  refine ⟨max T₁ (max (T₂ + 1) T₃), ?_⟩
  intro N q hN hTwo a x hq hqN hc hx hb
  let B := Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|)
  let F := (N : ℝ) / Real.sqrt B
  let A := (N : ℝ) ^ (η / 2)
  let phase (m : ℕ) := Complex.exp ((↑((2 : ℝ) * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I)
  let S := ∑ m ∈ Finset.range N, (ArithmeticFunction.vonMangoldt m : ℂ) * phase m
  let P := ∑ m ∈ Finset.range N with Nat.Prime m,
    (ArithmeticFunction.vonMangoldt m : ℂ) * phase m
  have hComplete : ‖S‖ ≤ A * F := by
    simpa only [S, phase, A, F, B, mul_div_assoc] using
      hFull N q (by omega) hTwo a x hq hqN hc hx hb
  have hFour : 4 ≤ A := hPower N (by omega)

  -- sumThrough 含右端点，所以取 N - 1 与 Finset.range N 对齐。
  have hRange : N - 1 + 1 = N := by omega
  have hSumFull : FrozenFromCorrection.sumThrough (N - 1) ArithmeticFunction.vonMangoldt x = S := by
    simp only [FrozenFromCorrection.sumThrough, hRange, S, phase, mul_assoc]
  have hSumPrime : FrozenFromCorrection.sumThrough (N - 1) FrozenFromCorrection.primeWeight x = P := by
    simp only [FrozenFromCorrection.sumThrough, hRange, P, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m _
    by_cases hm : Nat.Prime m
    · simp [FrozenFromCorrection.primeWeight, hm, ArithmeticFunction.vonMangoldt_apply_prime hm,
        phase, mul_assoc]
    · simp [FrozenFromCorrection.primeWeight, hm]

  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hqPos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hBpos : 0 < B := hqPos.trans_le (le_max_left _ _)
  have hF : 0 ≤ F := div_nonneg hNpos.le (Real.sqrt_nonneg B)
  -- 小 B 条件给出 N^(2/3) ≤ N^(19/24) ≤ N / √B。
  have hSqrt : Real.sqrt B ≤ (N : ℝ) ^ (5 / 24 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((N : ℝ) ^ (5 / 12 : ℝ)) := Real.sqrt_le_sqrt hb
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
        norm_num
  have hScale : (N : ℝ) ^ (19 / 24 : ℝ) ≤ F := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hBpos)).2
    calc
      _ ≤ (N : ℝ) ^ (19 / 24 : ℝ) * (N : ℝ) ^ (5 / 24 : ℝ) :=
        mul_le_mul_of_nonneg_left hSqrt (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hNpos]
        norm_num
  have hSmall : (N : ℝ) ^ (2 / 3 : ℝ) ≤ F :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hScale
  have hDifference := hError (N - 1) (by omega) x
  rw [hSumFull, hSumPrime] at hDifference
  have hErrorBound : ‖S - P‖ ≤ F := by
    calc
      _ ≤ ((N - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := hDifference
      _ ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Nat.sub_le N 1)) (by norm_num)
      _ ≤ F := hSmall
  have hPrimeBound : ‖P‖ ≤ (A + 1) * F := by
    calc
      ‖P‖ = ‖S - (S - P)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖S‖ + ‖S - P‖ := norm_sub_le _ _
      _ ≤ A * F + F := add_le_add hComplete hErrorBound
      _ = (A + 1) * F := by rw [add_mul, one_mul]
  have hSquare : A * A = (N : ℝ) ^ η := by
    dsimp [A]
    rw [← Real.rpow_add hNpos, show η / 2 + η / 2 = η by ring]
  change 2 * ‖P‖ ≤ (N : ℝ) ^ η * (N : ℝ) / Real.sqrt B
  calc
    _ ≤ 2 * ((A + 1) * F) := mul_le_mul_of_nonneg_left hPrimeBound (by norm_num)
    _ = (2 * (A + 1)) * F := by rw [mul_assoc]
    _ ≤ (4 * A) * F := mul_le_mul_of_nonneg_right (by linarith only [hFour]) hF
    _ ≤ (A * A) * F := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFour (by linarith only [hFour])) hF
    _ = _ := by simp only [hSquare, F, mul_div_assoc]
