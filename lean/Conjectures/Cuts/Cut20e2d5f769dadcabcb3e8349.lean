import Mathlib

-- L-goldbach-cut-0d216ac305b48f09fe95bd67, module Conjectures.Cuts.Cut20e2d5f769dadcabcb3e8349.
-- Decomposition following Theorem 1 of Huixi Li and Zhixin Liu (arXiv:2610.26756):
-- replace the smoothed prime sum by the smoothed von Mangoldt sum, isolate the
-- elementary low-amplitude fourth moment, and leave the minor-arc large-value core.
-- child 1 zh: 平滑素数和与平滑冯曼戈尔特和之差在单位区间上的四阶矩最终至多为常数乘 X 的平方乘 log X 的四次方。
-- child 1 en: The fourth moment on the unit interval of the difference between the smoothed prime sum and the smoothed von Mangoldt sum is eventually at most a constant times X squared times log X to the fourth power.
-- child 2 zh: 平滑冯曼戈尔特和在振幅不超过 X 的 3/4 次幂的区域上的四阶矩最终至多为常数乘 X 的 5/2 次幂乘 log X。
-- child 2 en: The fourth moment of the smoothed von Mangoldt sum on the low-amplitude region where its norm is at most X to the 3/4 power is eventually at most a constant times X to the 5/2 power times log X.
-- child 3 zh: 存在允许的分母指数，使平滑冯曼戈尔特和在次弧且振幅超过 X 的 3/4 次幂的区域上的四阶矩最终至多为常数乘 X 的 5/2 次幂乘 log X 的一百次方。
-- child 3 en: For some admissible denominator exponent, the fourth moment of the smoothed von Mangoldt sum on the minor arcs restricted to the large-value region where its norm exceeds X to the 3/4 power is eventually at most a constant times X to the 5/2 power times log X to the 100th power.

theorem Conjectures.Cuts.Cut20e2d5f769dadcabcb3e8349
    (h₁ : have w : ℕ → ℕ → ℝ := fun (X : ℕ) (n : ℕ) => (((16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ))).smoothTransition); have Sp : ℕ → ℝ → ℂ := fun (X : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (X + (1 : ℕ)) with Nat.Prime n, (↑(Real.log (↑n : ℝ) * w X n) : ℂ) * (fourier (↑n : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have Sl : ℕ → ℝ → ℂ := fun (X : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (X + (1 : ℕ)), (↑(ArithmeticFunction.vonMangoldt n * w X n) : ℂ) * (fourier (↑n : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N : ℕ), ∀ X ≥ N, intervalIntegral (fun (t : ℝ) => ‖Sp X t - Sl X t‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ C * (↑X : ℝ) ^ (2 : ℕ) * Real.log (↑X : ℝ) ^ (4 : ℕ))
    (h₂ : have Sl : ℕ → ℝ → ℂ := fun (X : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (X + (1 : ℕ)), (↑(ArithmeticFunction.vonMangoldt n * (((16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ))).smoothTransition)) : ℂ) * (fourier (↑n : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N : ℕ), ∀ X ≥ N, intervalIntegral (({t : ℝ | ‖Sl X t‖ ≤ (↑X : ℝ) ^ (3 / 4 : ℝ)}).indicator fun (t : ℝ) => ‖Sl X t‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ C * (↑X : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑X : ℝ))
    (h₃ : have Sl : ℕ → ℝ → ℂ := fun (X : ℕ) (t : ℝ) => ∑ n ∈ Finset.range (X + (1 : ℕ)), (↑(ArithmeticFunction.vonMangoldt n * (((16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑n : ℝ) / (↑X : ℝ))).smoothTransition)) : ℂ) * (fourier (↑n : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have maj : ℝ → ℕ → Set ℝ := fun (κ : ℝ) (X : ℕ) => ⋃ (q : ℕ), ⋃ (a : ℤ), if (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑X : ℝ) ^ κ ∧ a.natAbs.Coprime q then Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑X : ℝ) ^ κ / ((↑q : ℝ) * (↑X : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑X : ℝ) ^ κ / ((↑q : ℝ) * (↑X : ℝ))) else ∅; ∃ (κ : ℝ), (4 / 9 : ℝ) < κ ∧ κ < (9 / 20 : ℝ) ∧ ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N : ℕ), ∀ X ≥ N, intervalIntegral (((maj κ X)ᶜ ∩ {t : ℝ | (↑X : ℝ) ^ (3 / 4 : ℝ) < ‖Sl X t‖}).indicator fun (t : ℝ) => ‖Sl X t‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ C * (↑X : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑X : ℝ) ^ (100 : ℕ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral ((x2 x3 x6)ᶜ.indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  let w : ℕ → ℕ → ℝ := fun X n =>
    ((16 : ℝ) * ((n : ℝ) / (X : ℝ)) - 1).smoothTransition *
      (15 - (16 : ℝ) * ((n : ℝ) / (X : ℝ))).smoothTransition
  let Sp : ℕ → ℝ → ℂ := fun X t =>
    ∑ n ∈ Finset.range (X + 1) with Nat.Prime n,
      ((Real.log (n : ℝ) * w X n : ℝ) : ℂ) *
        (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) (t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))
  let Sl : ℕ → ℝ → ℂ := fun X t =>
    ∑ n ∈ Finset.range (X + 1),
      ((ArithmeticFunction.vonMangoldt n * w X n : ℝ) : ℂ) *
        (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) (t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))
  let maj : ℝ → ℕ → Set ℝ := fun κ X =>
    ⋃ (q : ℕ), ⋃ (a : ℤ),
      if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a.natAbs.Coprime q then
        Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ)))
          ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ)))
      else ∅
  change ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
    intervalIntegral (fun t : ℝ => ‖Sp X t - Sl X t‖ ^ 4) 0 1 MeasureTheory.volume ≤
      C * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4 at h₁
  change ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
    intervalIntegral (({t : ℝ | ‖Sl X t‖ ≤ (X : ℝ) ^ (3 / 4 : ℝ)}).indicator
      (fun t : ℝ => ‖Sl X t‖ ^ 4)) 0 1 MeasureTheory.volume ≤
      C * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) at h₂
  change ∃ κ : ℝ, (4 / 9 : ℝ) < κ ∧ κ < (9 / 20 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
    intervalIntegral (((maj κ X)ᶜ ∩ {t : ℝ | (X : ℝ) ^ (3 / 4 : ℝ) < ‖Sl X t‖}).indicator
      (fun t : ℝ => ‖Sl X t‖ ^ 4)) 0 1 MeasureTheory.volume ≤
      C * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 at h₃
  change ∃ κ : ℝ, (4 / 9 : ℝ) < κ ∧ κ < (9 / 20 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
    intervalIntegral ((maj κ X)ᶜ.indicator (fun t : ℝ => ‖Sp X t‖ ^ 4)) 0 1 MeasureTheory.volume ≤
      C * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := h₂
  obtain ⟨κ, hκ₁, hκ₂, C₃, hC₃, N₃, hN₃⟩ := h₃
  refine ⟨κ, hκ₁, hκ₂, 8 * (C₁ + C₂ + C₃), by positivity, max 3 (max N₁ (max N₂ N₃)), ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXN₁ : N₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXN₂ : N₂ ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hXN₃ : N₃ ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hcont_fourier : ∀ n : ℕ, Continuous (fun t : ℝ =>
      (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) (t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))) := by
    intro n
    exact (fourier (n : ℤ)).continuous.comp continuous_quotient_mk'
  have hcont_Sp : Continuous (Sp X) := by
    dsimp only [Sp]
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (hcont_fourier n)
  have hcont_Sl : Continuous (Sl X) := by
    dsimp only [Sl]
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (hcont_fourier n)
  have hmeas_maj : MeasurableSet (maj κ X) := by
    dsimp only [maj]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  let lowSet : Set ℝ := {t : ℝ | ‖Sl X t‖ ≤ (X : ℝ) ^ (3 / 4 : ℝ)}
  let hiSet : Set ℝ := {t : ℝ | (X : ℝ) ^ (3 / 4 : ℝ) < ‖Sl X t‖}
  have hmeas_low : MeasurableSet lowSet :=
    measurableSet_le hcont_Sl.norm.measurable measurable_const
  have hmeas_hi : MeasurableSet hiSet :=
    measurableSet_lt measurable_const hcont_Sl.norm.measurable
  have hpow4 : ∀ u v : ℂ, ‖u‖ ^ 4 ≤ 8 * ‖u - v‖ ^ 4 + 8 * ‖v‖ ^ 4 := by
    intro u v
    have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - v) v
    have ha : 0 ≤ ‖u - v‖ := norm_nonneg _
    have hb : 0 ≤ ‖v‖ := norm_nonneg _
    have h4 : ‖u‖ ^ 4 ≤ (‖u - v‖ + ‖v‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg u) htri 4
    nlinarith [sq_nonneg (‖u - v‖ - ‖v‖), sq_nonneg (‖u - v‖), sq_nonneg (‖v‖), mul_nonneg ha hb]
  let fL : ℝ → ℝ := (maj κ X)ᶜ.indicator (fun t => ‖Sp X t‖ ^ 4)
  let g₁ : ℝ → ℝ := fun t => ‖Sp X t - Sl X t‖ ^ 4
  let g₂ : ℝ → ℝ := lowSet.indicator (fun t => ‖Sl X t‖ ^ 4)
  let g₃ : ℝ → ℝ := ((maj κ X)ᶜ ∩ hiSet).indicator (fun t => ‖Sl X t‖ ^ 4)
  have hint_fL : IntervalIntegrable fL MeasureTheory.volume 0 1 := by
    have hbase := (hcont_Sp.norm.pow 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨hbase.1.indicator hmeas_maj.compl, hbase.2.indicator hmeas_maj.compl⟩
  have hint_g₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 1 :=
    ((hcont_Sp.sub hcont_Sl).norm.pow 4).intervalIntegrable 0 1
  have hint_g₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 1 := by
    have hbase := (hcont_Sl.norm.pow 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨hbase.1.indicator hmeas_low, hbase.2.indicator hmeas_low⟩
  have hint_g₃ : IntervalIntegrable g₃ MeasureTheory.volume 0 1 := by
    have hbase := (hcont_Sl.norm.pow 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨hbase.1.indicator (hmeas_maj.compl.inter hmeas_hi),
      hbase.2.indicator (hmeas_maj.compl.inter hmeas_hi)⟩
  have hpoint : ∀ t : ℝ, fL t ≤ 8 * g₁ t + 8 * g₂ t + 8 * g₃ t := by
    intro t
    have hg₁ : 0 ≤ g₁ t := by dsimp only [g₁]; positivity
    have hg₂ : 0 ≤ g₂ t := Set.indicator_nonneg (fun _ _ => by positivity) t
    have hg₃ : 0 ≤ g₃ t := Set.indicator_nonneg (fun _ _ => by positivity) t
    by_cases hm : t ∈ (maj κ X)ᶜ
    · dsimp only [fL]
      rw [Set.indicator_of_mem hm]
      by_cases hlow : t ∈ lowSet
      · have hval : g₂ t = ‖Sl X t‖ ^ 4 := Set.indicator_of_mem hlow _
        have h4 := hpow4 (Sp X t) (Sl X t)
        linarith
      · have hhi : t ∈ hiSet :=
          lt_of_not_ge (show ¬ (‖Sl X t‖ ≤ (X : ℝ) ^ (3 / 4 : ℝ)) from hlow)
        have hval : g₃ t = ‖Sl X t‖ ^ 4 :=
          Set.indicator_of_mem (show t ∈ (maj κ X)ᶜ ∩ hiSet from ⟨hm, hhi⟩) _
        have h4 := hpow4 (Sp X t) (Sl X t)
        linarith
    · dsimp only [fL]
      rw [Set.indicator_of_notMem hm]
      linarith
  have hint_rhs : IntervalIntegrable (fun t => 8 * g₁ t + 8 * g₂ t + 8 * g₃ t)
      MeasureTheory.volume 0 1 :=
    ((hint_g₁.const_mul 8).add (hint_g₂.const_mul 8)).add (hint_g₃.const_mul 8)
  have hint_bound : intervalIntegral fL 0 1 MeasureTheory.volume ≤
      8 * intervalIntegral g₁ 0 1 MeasureTheory.volume +
        8 * intervalIntegral g₂ 0 1 MeasureTheory.volume +
        8 * intervalIntegral g₃ 0 1 MeasureTheory.volume := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_fL hint_rhs
      (fun t _ => hpoint t)
    have hsplit : intervalIntegral (fun t => 8 * g₁ t + 8 * g₂ t + 8 * g₃ t)
        0 1 MeasureTheory.volume =
        8 * intervalIntegral g₁ 0 1 MeasureTheory.volume +
          8 * intervalIntegral g₂ 0 1 MeasureTheory.volume +
          8 * intervalIntegral g₃ 0 1 MeasureTheory.volume := by
      rw [intervalIntegral.integral_add ((hint_g₁.const_mul 8).add (hint_g₂.const_mul 8))
        (hint_g₃.const_mul 8)]
      rw [intervalIntegral.integral_add (hint_g₁.const_mul 8) (hint_g₂.const_mul 8)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have hb₁ : intervalIntegral g₁ 0 1 MeasureTheory.volume ≤
      C₁ * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4 := hN₁ X hXN₁
  have hb₂ : intervalIntegral g₂ 0 1 MeasureTheory.volume ≤
      C₂ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) := hN₂ X hXN₂
  have hb₃ : intervalIntegral g₃ 0 1 MeasureTheory.volume ≤
      C₃ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 := hN₃ X hXN₃
  have hXr3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith))
  have hXpow : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ (5 / 2 : ℝ) := by
    have h2 : (X : ℝ) ^ (2 : ℕ) = (X : ℝ) ^ (2 : ℝ) := by norm_cast
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num)
  have hlog4 : Real.log (X : ℝ) ^ 4 ≤ Real.log (X : ℝ) ^ 100 :=
    pow_le_pow_right₀ hlog1 (by norm_num)
  have hlog100 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 100 :=
    le_self_pow₀ hlog1 (by norm_num)
  have ht₁ : C₁ * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4 ≤
      C₁ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 := by
    have hmul : (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4 ≤
        (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 :=
      mul_le_mul hXpow hlog4 (by positivity) (by positivity)
    calc
      C₁ * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4 = C₁ * ((X : ℝ) ^ 2 * Real.log (X : ℝ) ^ 4) := by
        ring
      _ ≤ C₁ * ((X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100) :=
        mul_le_mul_of_nonneg_left hmul hC₁.le
      _ = C₁ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 := by ring
  have ht₂ : C₂ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ≤
      C₂ * (X : ℝ) ^ (5 / 2 : ℝ) * Real.log (X : ℝ) ^ 100 := by
    have hnn : 0 ≤ C₂ * (X : ℝ) ^ (5 / 2 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hlog100 hnn
  change intervalIntegral fL 0 1 MeasureTheory.volume ≤ _
  linarith
