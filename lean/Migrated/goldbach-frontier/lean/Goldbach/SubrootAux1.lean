import Mathlib

/-!
# Goldbach.Subroot, part 1: the real-variable estimates

Pure real analysis for the deduction
`energy bound + progression bound + dense progression from energy ⟹ sub-square-root bound`.

Notation: `t = log X`, `L = log (2X) = t + log 2`, `S = √X` (so `log S = t/2`),
`η = 1 / (2 (c + 1))`, `M` the cardinality of the exceptional set, `K` the energy parameter,
`Hr` the length of the progression.

* `eventually_log_le_rpow`: `a + b log (t + log 2) ≤ t^η` for all large `t`.
* `exists_threshold`: one threshold `t₀` beyond which every "large `X`" inequality holds.
* `log_K_le`: `log K ≤ 2 t^η` when `M > S exp(-t^η)` and `K = max 2 (C_E S L^{B_E} / M)`.
* `log_H_le`: `log H ≤ 3 (log C_P + c log K + B_P log L)` when
  `H ≤ K^c C_P H^{2/3} L^{B_P}`.
* `log_M_le`: `log M ≤ 8 c² 3^c t^{1/2}`.
* `core_false`: the contradiction.

Mathlib only.
-/

namespace Goldbach.Subroot

open Filter

/-- `a + b · log (t + log 2) ≤ t^η` for all large `t`. -/
theorem eventually_log_le_rpow (a b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, a + b * Real.log (t + Real.log 2) ≤ t ^ η := by
  have hb1 : (0 : ℝ) < 1 / (2 * (b + 1)) := by positivity
  have h1 : ∀ᶠ t : ℝ in atTop, ‖Real.log t‖ ≤ 1 / (2 * (b + 1)) * ‖t ^ η‖ :=
    (isLittleO_log_rpow_atTop hη).bound hb1
  have h2 : ∀ᶠ t : ℝ in atTop, 2 * (a + b * Real.log 2) ≤ t ^ η :=
    (tendsto_rpow_atTop hη).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with t ht1 ht2 ht
  have ht0 : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hpow : 0 ≤ t ^ η := Real.rpow_nonneg ht0.le _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at ht1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log (t + Real.log 2) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hbc : b * (1 / (2 * (b + 1))) ≤ 1 / 2 := by
    have hb2 : (0 : ℝ) < 2 * (b + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ hb2]
    linarith
  have hb2 : b * Real.log t ≤ t ^ η / 2 := by
    calc b * Real.log t ≤ b * (1 / (2 * (b + 1)) * t ^ η) :=
          mul_le_mul_of_nonneg_left ht1 hb
      _ = b * (1 / (2 * (b + 1))) * t ^ η := by ring
      _ ≤ 1 / 2 * t ^ η := mul_le_mul_of_nonneg_right hbc hpow
      _ = t ^ η / 2 := by ring
  have hmul : b * Real.log (t + Real.log 2) ≤ b * (Real.log 2 + Real.log t) :=
    mul_le_mul_of_nonneg_left hle hb
  have hexp : b * (Real.log 2 + Real.log t) = b * Real.log 2 + b * Real.log t := by ring
  linarith

/-- One threshold for all the "large `X`" inequalities of the deduction, in the variable
`t = log X`. -/
theorem exists_threshold (c CE CP : ℝ) (BE BP : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      Real.log CE + BE * Real.log (t + Real.log 2) ≤ t ^ η ∧
      3 * Real.log CP + 3 * BP * Real.log (t + Real.log 2) ≤ t ^ η ∧
      4 ≤ t ^ (1 / 2 : ℝ) ∧
      4 * (8 * c ^ 2 * (3 : ℝ) ^ c) ≤ t ^ (1 / 2 : ℝ) := by
  have h1 := eventually_log_le_rpow (Real.log CE) BE η (Nat.cast_nonneg _) hη
  have h2 := eventually_log_le_rpow (3 * Real.log CP) (3 * BP) η (by positivity) hη
  have h3 : ∀ᶠ t : ℝ in atTop, (4 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have h4 : ∀ᶠ t : ℝ in atTop, 4 * (8 * c ^ 2 * (3 : ℝ) ^ c) ≤ t ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  exact ⟨max 1 t₁, le_max_left _ _, fun t ht => ht₁ t (le_trans (le_max_right _ _) ht)⟩

/-- Step (i): the energy parameter `K = max 2 (C_E S L^{B_E} / M)` has `log K ≤ 2 t^η`
as soon as `M > S exp(-t^η)`. -/
theorem log_K_le {CE S L M t η : ℝ} {BE : ℕ} (hCE : 0 < CE) (hS : 0 < S) (hL : 0 < L)
    (hpow1 : 1 ≤ t ^ η)
    (hb : Real.log CE + BE * Real.log L ≤ t ^ η)
    (hM : S * Real.exp (-(t ^ η)) < M) :
    Real.log (max 2 (CE * S * L ^ BE / M)) ≤ 2 * t ^ η := by
  have hM0 : 0 < M := lt_trans (mul_pos hS (Real.exp_pos _)) hM
  have hK0 : (0 : ℝ) < max 2 (CE * S * L ^ BE / M) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hLB : 0 < L ^ BE := pow_pos hL _
  have h1 : CE * L ^ BE ≤ Real.exp (t ^ η) := by
    rw [← Real.log_le_iff_le_exp (mul_pos hCE hLB), Real.log_mul hCE.ne' hLB.ne', Real.log_pow]
    exact hb
  have h3 : Real.exp (t ^ η) * Real.exp (-(t ^ η)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * t ^ η) = Real.exp (t ^ η) * Real.exp (t ^ η) := by
    rw [← Real.exp_add, two_mul]
  have hE0 : 0 < Real.exp (t ^ η) := Real.exp_pos _
  have hE1 : 0 < Real.exp (-(t ^ η)) := Real.exp_pos _
  rw [Real.log_le_iff_le_exp hK0]
  refine max_le ?_ ?_
  · have h := Real.add_one_le_exp (2 * t ^ η)
    linarith
  · rw [div_le_iff₀ hM0, h2]
    calc CE * S * L ^ BE
        = CE * L ^ BE * (S * (Real.exp (t ^ η) * Real.exp (-(t ^ η)))) := by
          rw [h3]; ring
      _ ≤ Real.exp (t ^ η) * (S * (Real.exp (t ^ η) * Real.exp (-(t ^ η)))) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg hS.le (mul_nonneg hE0.le hE1.le))
      _ = Real.exp (t ^ η) * Real.exp (t ^ η) * (S * Real.exp (-(t ^ η))) := by ring
      _ ≤ Real.exp (t ^ η) * Real.exp (t ^ η) * M :=
          mul_le_mul_of_nonneg_left hM.le (mul_nonneg hE0.le hE0.le)

/-- Step (iii): from `H ≤ K^c · C_P H^{2/3} L^{B_P}` we get
`log H ≤ 3 (log C_P + c log K + B_P log L)`. -/
theorem log_H_le {c CP K L Hr : ℝ} {BP : ℕ} (hCP : 0 < CP) (hK : 0 < K) (hL : 0 < L)
    (hH1 : 1 ≤ Hr) (hH : Hr ≤ K ^ c * (CP * Hr ^ (2 / 3 : ℝ) * L ^ BP)) :
    Real.log Hr ≤ 3 * (Real.log CP + c * Real.log K + BP * Real.log L) := by
  have hH0 : 0 < Hr := by linarith
  have hKc : 0 < K ^ c := Real.rpow_pos_of_pos hK c
  have hHp : 0 < Hr ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hH0 _
  have hLp : 0 < L ^ BP := pow_pos hL _
  have h1 := Real.log_le_log hH0 hH
  rw [Real.log_mul hKc.ne' (mul_pos (mul_pos hCP hHp) hLp).ne',
    Real.log_mul (mul_pos hCP hHp).ne' hLp.ne', Real.log_mul hCP.ne' hHp.ne',
    Real.log_rpow hK, Real.log_rpow hH0, Real.log_pow] at h1
  linarith

/-- Step (iv): `log M ≤ c (1 + log K)^c (1 + log H) ≤ 8 c² 3^c t^{1/2}`. -/
theorem log_M_le {c η t K Hr M : ℝ} (hc : 1 ≤ c) (hη0 : 0 < η) (hηc : η * c + η = 1 / 2)
    (ht : 1 ≤ t) (hK2 : 2 ≤ K) (hH1 : 1 ≤ Hr)
    (hKlog : Real.log K ≤ 2 * t ^ η) (hHlog : Real.log Hr ≤ 7 * c * t ^ η)
    (hlogM : Real.log M ≤ c * (1 + Real.log K) ^ c * (1 + Real.log Hr)) :
    Real.log M ≤ 8 * c ^ 2 * (3 : ℝ) ^ c * t ^ (1 / 2 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have ht0 : 0 < t := by linarith
  have hpow1 : 1 ≤ t ^ η := Real.one_le_rpow ht hη0.le
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlogH : 0 ≤ Real.log Hr := Real.log_nonneg hH1
  have h1 : (1 + Real.log K) ^ c ≤ (3 : ℝ) ^ c * t ^ (η * c) := by
    calc (1 + Real.log K) ^ c ≤ (3 * t ^ η) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc0.le
      _ = (3 : ℝ) ^ c * (t ^ η) ^ c :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ = (3 : ℝ) ^ c * t ^ (η * c) := by rw [← Real.rpow_mul ht0.le]
  have hct : 1 ≤ c * t ^ η := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hpow1)]
  have h2 : 1 + Real.log Hr ≤ 8 * c * t ^ η := by linarith
  have h3 : t ^ (η * c) * t ^ η = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht0, hηc]
  have h4 : 0 ≤ (3 : ℝ) ^ c * t ^ (η * c) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ht0.le _)
  calc Real.log M ≤ c * (1 + Real.log K) ^ c * (1 + Real.log Hr) := hlogM
    _ ≤ c * ((3 : ℝ) ^ c * t ^ (η * c)) * (8 * c * t ^ η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hc0.le) h2 (by linarith)
          (mul_nonneg hc0.le h4)
    _ = 8 * c ^ 2 * (3 : ℝ) ^ c * (t ^ (η * c) * t ^ η) := by ring
    _ = 8 * c ^ 2 * (3 : ℝ) ^ c * t ^ (1 / 2 : ℝ) := by rw [h3]

/-- The contradiction: the data produced by the three hypotheses cannot coexist with
`M > S exp(-t^η)` once `t = log X` is beyond the threshold. -/
theorem core_false {c η CE CP t S L M K Hr : ℝ} {BE BP : ℕ}
    (hc : 1 ≤ c) (hη : η = 1 / (2 * (c + 1))) (hCE : 0 < CE) (hCP : 0 < CP)
    (ht1 : 1 ≤ t) (hL : L = t + Real.log 2)
    (hb : Real.log CE + BE * Real.log L ≤ t ^ η)
    (hcc : 3 * Real.log CP + 3 * BP * Real.log L ≤ t ^ η)
    (hd : 4 ≤ t ^ (1 / 2 : ℝ))
    (he : 4 * (8 * c ^ 2 * (3 : ℝ) ^ c) ≤ t ^ (1 / 2 : ℝ))
    (hS : 0 < S) (hSlog : Real.log S = t / 2)
    (hM : S * Real.exp (-(t ^ η)) < M)
    (hK : K = max 2 (CE * S * L ^ BE / M))
    (hH1 : 1 ≤ Hr)
    (hlogM : Real.log M ≤ c * (1 + Real.log K) ^ c * (1 + Real.log Hr))
    (hH : Hr ≤ K ^ c * (CP * Hr ^ (2 / 3 : ℝ) * L ^ BP)) : False := by
  have hc0 : 0 < c := by linarith
  have ht0 : 0 < t := by linarith
  have hc1 : (0 : ℝ) < 2 * (c + 1) := by linarith
  have hη0 : 0 < η := by rw [hη]; exact one_div_pos.mpr hc1
  have hηmul : η * (2 * (c + 1)) = 1 := by
    rw [hη]; exact one_div_mul_cancel hc1.ne'
  have hηc : η * c + η = 1 / 2 := by linarith
  have hη2 : η ≤ 1 / 2 := by
    have h := mul_nonneg hη0.le hc0.le
    linarith
  have hpow1 : 1 ≤ t ^ η := Real.one_le_rpow ht1 hη0.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by rw [hL]; linarith
  have hK2 : 2 ≤ K := by rw [hK]; exact le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKlog : Real.log K ≤ 2 * t ^ η := by
    rw [hK]; exact log_K_le hCE hS hL0 hpow1 hb hM
  have hHlog0 : Real.log Hr ≤ 3 * (Real.log CP + c * Real.log K + BP * Real.log L) :=
    log_H_le hCP hK0 hL0 hH1 hH
  have hHlog : Real.log Hr ≤ 7 * c * t ^ η := by
    have h1 : c * Real.log K ≤ c * (2 * t ^ η) := mul_le_mul_of_nonneg_left hKlog hc0.le
    have h2 : 0 ≤ (c - 1) * t ^ η := mul_nonneg (sub_nonneg.mpr hc) (by linarith)
    have h3 : (c - 1) * t ^ η = c * t ^ η - t ^ η := by ring
    have h4 : c * (2 * t ^ η) = 2 * (c * t ^ η) := by ring
    linarith
  have hMup : Real.log M ≤ 8 * c ^ 2 * (3 : ℝ) ^ c * t ^ (1 / 2 : ℝ) :=
    log_M_le hc hη0 hηc ht1 hK2 hH1 hKlog hHlog hlogM
  have hMlow : t / 2 - t ^ η < Real.log M := by
    have h := Real.log_lt_log (mul_pos hS (Real.exp_pos _)) hM
    rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp, hSlog] at h
    linarith
  have hs : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht0]; norm_num
  have h5 : t ^ η ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hη2
  have hs0 : 0 ≤ t ^ (1 / 2 : ℝ) := by linarith
  have h6 : t ^ (1 / 2 : ℝ) * 4 ≤ t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hd hs0
  have h7 : 4 * (8 * c ^ 2 * (3 : ℝ) ^ c) * t ^ (1 / 2 : ℝ) ≤
      t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right he hs0
  rw [hs] at h6 h7
  have h8 : 4 * (8 * c ^ 2 * (3 : ℝ) ^ c) * t ^ (1 / 2 : ℝ) =
      4 * (8 * c ^ 2 * (3 : ℝ) ^ c * t ^ (1 / 2 : ℝ)) := by ring
  linarith

end Goldbach.Subroot
