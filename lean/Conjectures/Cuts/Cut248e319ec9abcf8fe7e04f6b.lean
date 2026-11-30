import Mathlib

-- child 1 zh: 对任意 n ≥ 4，区间 [n/2, n/2 + n/8) 上冯·曼戈尔特哥德巴赫卷积与纯素数对数权卷积之差不超过 8 √n (log n)^2（初等素数幂污染界）。
-- child 1 en: For every n >= 4, the difference between the von Mangoldt and prime-log Goldbach convolutions over [n/2, n/2 + n/8) is at most 8 * sqrt n * (log n)^2 (elementary prime-power contamination bound).
-- child 2 zh: 对充分大的 k ≥ 12，将纯素数权替换为冯·曼戈尔特权后，区间 [n/2, n/2 + n/8) 上的哥德巴赫和减去块均值乘积之和满足下界 -15 n / 1024。
-- child 2 en: For all sufficiently large k >= 12, the von Mangoldt Goldbach sum on [n/2, n/2 + n/8) minus the sum of von Mangoldt cell-mean products is at least -15 * n / 1024.

open Filter Finset
open scoped Topology

theorem Conjectures.Cuts.Cut248e319ec9abcf8fe7e04f6b
    (hPrimePow :
      ∀ (n : ℕ), 4 ≤ n →
        (∑ m ∈ Finset.Ico (n / 2) (n / 2 + n / 8),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
        (∑ m ∈ Finset.Ico (n / 2) (n / 2 + n / 8),
          (if Nat.Prime m then Real.log (m : ℝ) else 0) *
            (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
        (8 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ))
    (hMangoldt :
      ∃ (K : ℕ), ∀ k ≥ K, (12 : ℕ) ≤ k →
        have n : ℕ := (2 : ℕ) ^ k;
        have H : ℕ := (2 : ℕ) ^ (k - k / (4 : ℕ));
        have B : ℕ := (2 : ℕ) ^ (k / (4 : ℕ) - (3 : ℕ));
        have p : ℕ → ℕ → ℕ := fun j t => n / (2 : ℕ) + j * H + t;
        -(15 : ℝ) * (n : ℝ) / (1024 : ℝ) ≤
          (∑ m ∈ Finset.Ico (n / (2 : ℕ)) (n / (2 : ℕ) + n / (8 : ℕ)),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
          ∑ j ∈ Finset.range B,
            ((∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (p j s)) *
              ∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (n - p j s)) / (H : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     (12 : ℕ) ≤ x3 →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       -↑x6 / (64 : ℝ) ≤ ∑ x12 ∈ Finset.Ico (x6 / (2 : ℕ)) (x6 / (2 : ℕ) + x6 / (8 : ℕ)), x1 x12 * x1 (x6 - x12) - ∑ x12 ∈ Finset.range x8, ((∑ x13 ∈ Finset.range x7, x10 x12 x13) * ∑ x13 ∈ Finset.range x7, x11 x12 x13) / ↑x7) := by
  dsimp only at hMangoldt ⊢
  obtain ⟨K, hK⟩ := hMangoldt
  have hl := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 8192 by norm_num)
  rw [Filter.eventually_atTop] at hl
  obtain ⟨R, hR⟩ := hl
  refine ⟨max K (max 12 ⌈R⌉₊), ?_⟩
  intro k hk hk12
  set n : ℕ := (2 : ℕ) ^ k
  set H : ℕ := (2 : ℕ) ^ (k - k / 4)
  set B : ℕ := (2 : ℕ) ^ (k / 4 - 3)
  have hK_le : K ≤ k := le_trans (le_max_left _ _) hk
  have hman := hK k hK_le hk12
  have hn4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [n] using this
  have hpp := hPrimePow n hn4
  have hw_nonneg : ∀ m : ℕ, (0 : ℝ) ≤ if Nat.Prime m then Real.log (m : ℝ) else 0 := by
    intro m
    split_ifs with hm
    · exact Real.log_nonneg (by exact_mod_cast hm.one_lt.le)
    · exact le_rfl
  have hw_le_lam : ∀ m : ℕ,
      (if Nat.Prime m then Real.log (m : ℝ) else 0) ≤ ArithmeticFunction.vonMangoldt m := by
    intro m
    split_ifs with hm
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hm]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hM_le :
      (∑ j ∈ Finset.range B,
        ((∑ s ∈ Finset.range H, if Nat.Prime (n / 2 + j * H + s) then Real.log ((n / 2 + j * H + s : ℕ) : ℝ) else 0) *
          ∑ s ∈ Finset.range H, if Nat.Prime (n - (n / 2 + j * H + s)) then Real.log ((n - (n / 2 + j * H + s) : ℕ) : ℝ) else 0) / (H : ℝ)) ≤
      ∑ j ∈ Finset.range B,
        ((∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (n / 2 + j * H + s)) *
          ∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (n - (n / 2 + j * H + s))) / (H : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    have hA_nonneg : (0 : ℝ) ≤ ∑ s ∈ Finset.range H,
        if Nat.Prime (n / 2 + j * H + s) then Real.log ((n / 2 + j * H + s : ℕ) : ℝ) else 0 :=
      Finset.sum_nonneg fun s _ => hw_nonneg _
    have hB_nonneg : (0 : ℝ) ≤ ∑ s ∈ Finset.range H,
        if Nat.Prime (n - (n / 2 + j * H + s)) then Real.log ((n - (n / 2 + j * H + s) : ℕ) : ℝ) else 0 :=
      Finset.sum_nonneg fun s _ => hw_nonneg _
    have hA_le : (∑ s ∈ Finset.range H,
        if Nat.Prime (n / 2 + j * H + s) then Real.log ((n / 2 + j * H + s : ℕ) : ℝ) else 0) ≤
        ∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (n / 2 + j * H + s) :=
      Finset.sum_le_sum fun s _ => hw_le_lam _
    have hB_le : (∑ s ∈ Finset.range H,
        if Nat.Prime (n - (n / 2 + j * H + s)) then Real.log ((n - (n / 2 + j * H + s) : ℕ) : ℝ) else 0) ≤
        ∑ s ∈ Finset.range H, ArithmeticFunction.vonMangoldt (n - (n / 2 + j * H + s)) :=
      Finset.sum_le_sum fun s _ => hw_le_lam _
    exact mul_le_mul hA_le hB_le hB_nonneg (le_trans hA_nonneg hA_le)
  have hkR : R ≤ (n : ℝ) := by
    have hk_le_n : k ≤ n := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hceil : ⌈R⌉₊ ≤ k := le_trans (le_max_right 12 _) (le_trans (le_max_right K _) hk)
    exact le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans hceil hk_le_n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hbd := hR (n : ℝ) hkR
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlogn_nonneg 2),
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)),
    ← Real.sqrt_eq_rpow] at hbd
  have hlog2_eq : Real.log (n : ℝ) ^ (2 : ℝ) = (Real.log (n : ℝ)) ^ (2 : ℕ) := Real.rpow_two _
  rw [hlog2_eq] at hbd
  have htail : (8 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) ≤ (n : ℝ) / 1024 := by
    have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 8 * √(n : ℝ))
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (8 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ)
        ≤ 8 * √(n : ℝ) * ((1 / 8192 : ℝ) * √(n : ℝ)) := hmul
      _ = (√(n : ℝ) * √(n : ℝ)) / 1024 := by ring
      _ = (n : ℝ) / 1024 := by rw [hsq]
  linarith
