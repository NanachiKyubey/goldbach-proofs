import Mathlib

-- child 1 zh: 证明偶数位宽的 Fourier 配对界。所有回文位权均成对出现。
-- child 1 en: Bound the Fourier pairing at even widths, where every digit weight is paired with its mirror.
-- child 2 zh: 证明奇数位宽的 Fourier 配对界，保留未配对的中心数字因子。
-- child 2 en: Bound the Fourier pairing at odd widths, including the unpaired middle digit factor.

theorem Conjectures.Cuts.Cut5fb0ea8953e3ce0873887cba
    (hEven : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   Even x9 → ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)))
    (hOdd : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   Odd x9 → ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7))) : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ) (x8 : ℝ),           (0 : ℝ) < x7 ∧             x7 < (1 : ℝ) ∧               (0 : ℝ) < x8 ∧                 ∀ (x9 : ℕ),                   have x10 : ℕ := (x9 + (1 : ℕ)) / (2 : ℕ);                   have x11 : Fin x10 → ℕ := fun (x11 : Fin x10) => if (2 : ℕ) * (↑x11 : ℕ) + (1 : ℕ) = x9 then x2 ^ (↑x11 : ℕ) else x2 ^ (↑x11 : ℕ) + x2 ^ (x9 - (1 : ℕ) - (↑x11 : ℕ));                   ∀ x12 ⊆ Finset.range (x2 ^ x9), (∀ x14 ∈ x12, Even x14 ∧ ¬∃ (x16 : ℕ) (x17 : ℕ), Nat.Prime x16 ∧ Nat.Prime x17 ∧ x16 + x17 = x14) → ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ ≤ x8 * ((1 : ℝ) + (↑(x4.card ^ x10) : ℝ)) ^ ((1 : ℝ) - x7)) := by
  intro _ b hb digits hDigits hSize
  obtain ⟨de, Ce, hde, hdeOne, hCe, he⟩ := hEven b hb digits hDigits hSize
  obtain ⟨do', Co, hdo, _, hCo, ho⟩ := hOdd b hb digits hDigits hSize
  let d := min de do'
  have hd : 0 < d := lt_min hde hdo
  have hdOne : d < 1 := (min_le_left de do').trans_lt hdeOne
  refine ⟨d, Ce + Co, hd, hdOne, add_pos hCe hCo, ?_⟩
  have widen (y u C e : ℝ) (hy : 1 ≤ y) (hC : 0 ≤ C) (hSum : C ≤ Ce + Co)
      (he : d ≤ e) (hu : u ≤ C * y ^ (1 - e)) :
      u ≤ (Ce + Co) * y ^ (1 - d) := by
    have hpow : y ^ (1 - e) ≤ y ^ (1 - d) :=
      Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_left he 1)
    have hpos : 0 ≤ y ^ (1 - d) := Real.rpow_nonneg (by linarith) _
    exact hu.trans ((mul_le_mul_of_nonneg_left hpow hC).trans
      (mul_le_mul_of_nonneg_right hSum hpos))
  intro k _ _ E hE hBad
  have hbase : (1 : ℝ) ≤ 1 + (↑(digits.card ^ ((k + 1) / 2)) : ℝ) :=
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  rcases Nat.even_or_odd k with hk | hk
  · exact widen _ _ Ce de hbase hCe.le (by linarith) (min_le_left _ _)
      (he k hk E hE hBad)
  · exact widen _ _ Co do' hbase hCo.le (by linarith) (min_le_right _ _)
      (ho k hk E hE hBad)
