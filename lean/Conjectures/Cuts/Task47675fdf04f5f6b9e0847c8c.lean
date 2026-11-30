import Mathlib
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

open scoped BigOperators

namespace Conjectures.Cuts.Task47675fdf04f5f6b9e0847c8c_aux

lemma norm_mangoldt_exp_sum_le (N : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Ioc (0 : ℕ) N, ↑(ArithmeticFunction.vonMangoldt n) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Ioc (0 : ℕ) N,
      ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ Real.log (N : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := Finset.mem_Ioc.mp hn |>.1
    have hnN : n ≤ N := Finset.mem_Ioc.mp hn |>.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
  calc ∑ n ∈ Finset.Ioc (0 : ℕ) N,
        ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖
      ≤ ∑ _n ∈ Finset.Ioc (0 : ℕ) N, Real.log (N : ℝ) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        simp

lemma sum_eq_weightedSum (N : ℕ) (θ : ℝ) :
    (∑ n ∈ Finset.Ioc (0 : ℕ) N, ↑(ArithmeticFunction.vonMangoldt n) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)) =
    OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 N)
      (fun k => OAI.Problem337.VaughanBilinear.phase (θ * k)) ArithmeticFunction.vonMangoldt := by
  dsimp [OAI.Problem337.Vaughan.weightedSum, OAI.Problem337.VaughanBilinear.phase]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Real.fourierChar_apply, mul_comm θ (k : ℝ)]
  congr 1
  push_cast
  ring

end Conjectures.Cuts.Task47675fdf04f5f6b9e0847c8c_aux

theorem Conjectures.Cuts.Task47675fdf04f5f6b9e0847c8c :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ),       ∃ (x4 : ℕ),         ∀ (x5 x6 : ℕ) (x7 : ℤ) (x8 : ℝ),           x4 ≤ x5 →             (2 : ℕ) ≤ x5 →               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x7.natAbs.Coprime x6 →                     have x14 : ℝ := |x8 - ↑x7 / ↑x6|;                     have x15 : ℝ := Max.max (↑x6) (↑x6 * ↑x5 * x14);                     x14 ≤ (1 : ℝ) / (↑x6 * √↑x5) → x15 ≤ ↑x5 ^ (9 / 20 : ℝ) → ∀ x18 ≤ x5, x18 < (2 : ℕ) * Max.max (x6 ^ (2 : ℕ)) x3 → ‖∑ x21 ∈ Finset.Ioc (0 : ℕ) x18, ↑(ArithmeticFunction.vonMangoldt x21) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x21 * x8) * Complex.I)‖ ≤ ↑x5 ^ x1 * (↑x5 / √x15) := by
  intro x1 hx1 x3
  have hδ1 : 0 < (x1 + 1 / 40) / 2 := by linarith
  have hδ2 : 0 < (x1 + 11 / 200) / 8 := by linarith
  obtain ⟨n1, hn1⟩ := exists_nat_gt (16 : ℝ)
  obtain ⟨n2, hn2⟩ := exists_nat_gt ((2 * (x3 : ℝ)) ^ (4 / 3 : ℝ))
  obtain ⟨n3, hn3⟩ := exists_nat_gt ((1 / ((x1 + 1 / 40) / 2)) ^ (2 / (x1 + 1 / 40)))
  obtain ⟨n4, hn4⟩ := exists_nat_gt
    ((97200 / ((x1 + 11 / 200) / 8) ^ 4) ^ (2 / (x1 + 11 / 200)))
  refine ⟨max (max n1 n2) (max n3 n4), ?_⟩
  intro x5 x6 x7 x8 hx4 hx5 hq hq2 hcop x14 x15 hx14 hx15 x18 hL1 hL2
  have hn1x : n1 ≤ x5 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx4)
  have hn2x : n2 ≤ x5 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx4)
  have hn3x : n3 ≤ x5 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx4)
  have hn4x : n4 ≤ x5 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx4)
  have hX16 : (16 : ℝ) ≤ (x5 : ℝ) := hn1.le.trans (by exact_mod_cast hn1x)
  have hXb : (2 * (x3 : ℝ)) ^ (4 / 3 : ℝ) ≤ (x5 : ℝ) := hn2.le.trans (by exact_mod_cast hn2x)
  have hXc : (1 / ((x1 + 1 / 40) / 2)) ^ (2 / (x1 + 1 / 40)) ≤ (x5 : ℝ) :=
    hn3.le.trans (by exact_mod_cast hn3x)
  have hXd : (97200 / ((x1 + 11 / 200) / 8) ^ 4) ^ (2 / (x1 + 11 / 200)) ≤ (x5 : ℝ) :=
    hn4.le.trans (by exact_mod_cast hn4x)
  have hXpos : (0 : ℝ) < (x5 : ℝ) := by linarith
  have hX1 : (1 : ℝ) ≤ (x5 : ℝ) := by linarith
  have hqpos : (0 : ℝ) < (x6 : ℝ) := by exact_mod_cast hq
  have hq1nat : 1 ≤ x6 := hq
  have hq1 : (1 : ℝ) ≤ (x6 : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_le.mpr hq1nat
  have hqB : (x6 : ℝ) ≤ x15 := le_max_left _ _
  have hB0 : (0 : ℝ) < x15 := lt_of_lt_of_le hqpos hqB
  have hqX : (x6 : ℝ) ≤ (x5 : ℝ) ^ (9 / 20 : ℝ) := hqB.trans hx15
  have hX940 : (x5 : ℝ) ^ (9 / 20 : ℝ) ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hX34pos : (0 : ℝ) < (x5 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hL1r : (x18 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hL1
  -- the right-hand side is at least x5^(x1+31/40)
  have hsqrtB : Real.sqrt x15 ≤ (x5 : ℝ) ^ (9 / 40 : ℝ) := by
    have h1 : Real.sqrt x15 ≤ Real.sqrt ((x5 : ℝ) ^ (9 / 20 : ℝ)) := Real.sqrt_le_sqrt hx15
    have h2 : Real.sqrt ((x5 : ℝ) ^ (9 / 20 : ℝ)) = (x5 : ℝ) ^ (9 / 40 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
      norm_num
    exact h1.trans_eq h2
  have hdiv : (x5 : ℝ) / (x5 : ℝ) ^ (9 / 40 : ℝ) ≤ (x5 : ℝ) / Real.sqrt x15 :=
    div_le_div_of_nonneg_left hXpos.le (Real.sqrt_pos.mpr hB0) hsqrtB
  have hXdiv : (x5 : ℝ) / (x5 : ℝ) ^ (9 / 40 : ℝ) = (x5 : ℝ) ^ (31 / 40 : ℝ) := by
    calc _ = (x5 : ℝ) ^ (1 : ℝ) * (x5 : ℝ) ^ (-(9 / 40 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le, Real.rpow_one]
      _ = (x5 : ℝ) ^ ((1 : ℝ) + -(9 / 40 : ℝ)) := (Real.rpow_add hXpos _ _).symm
      _ = _ := by norm_num
  have hRHS : (x5 : ℝ) ^ (x1 + 31 / 40) ≤ (x5 : ℝ) ^ x1 * ((x5 : ℝ) / Real.sqrt x15) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hXpos.le x1)
    rw [hXdiv, ← Real.rpow_add hXpos] at hmul
    exact hmul
  suffices hS : ‖∑ x21 ∈ Finset.Ioc (0 : ℕ) x18, ↑(ArithmeticFunction.vonMangoldt x21) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑x21 * x8) * Complex.I)‖ ≤
      (x5 : ℝ) ^ (x1 + 31 / 40) by
    exact hS.trans hRHS
  rcases Nat.eq_zero_or_pos x18 with rfl | hLpos
  · simp
    positivity
  have hLposr : (0 : ℝ) < (x18 : ℝ) := by exact_mod_cast hLpos
  have hL1r' : (1 : ℝ) ≤ (x18 : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_le.mpr hLpos
  by_cases hcase : (x18 : ℝ) ≤ (x5 : ℝ) ^ (3 / 4 : ℝ)
  · -- short sum: the trivial bound
    have htriv := Conjectures.Cuts.Task47675fdf04f5f6b9e0847c8c_aux.norm_mangoldt_exp_sum_le x18 x8
    have hlogLX : Real.log (x18 : ℝ) ≤ Real.log (x5 : ℝ) := Real.log_le_log hLposr hL1r
    have hlogX : Real.log (x5 : ℝ) ≤
        (x5 : ℝ) ^ ((x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2) :=
      Real.log_le_rpow_div hXpos.le hδ1
    have hXc' : ((x1 + 1 / 40) / 2)⁻¹ ≤ (x5 : ℝ) ^ ((x1 + 1 / 40) / 2) := by
      have hid : ((1 / ((x1 + 1 / 40) / 2)) ^ (2 / (x1 + 1 / 40))) ^ ((x1 + 1 / 40) / 2) =
          1 / ((x1 + 1 / 40) / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        have hexp : (2 / (x1 + 1 / 40)) * ((x1 + 1 / 40) / 2) = 1 := by field_simp
        rw [hexp, Real.rpow_one]
      have h := Real.rpow_le_rpow (by positivity) hXc
        (by linarith : (0 : ℝ) ≤ (x1 + 1 / 40) / 2)
      rw [hid] at h
      simpa only [one_div] using h
    have h1 : (x18 : ℝ) * Real.log (x18 : ℝ) ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) * Real.log (x5 : ℝ) :=
      mul_le_mul hcase hlogLX (Real.log_nonneg hL1r') hX34pos.le
    have h2 : (x5 : ℝ) ^ (3 / 4 : ℝ) * Real.log (x5 : ℝ) ≤
        (x5 : ℝ) ^ (3 / 4 : ℝ) * ((x5 : ℝ) ^ ((x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2)) :=
      mul_le_mul_of_nonneg_left hlogX hX34pos.le
    have h3 : (x5 : ℝ) ^ (3 / 4 : ℝ) * ((x5 : ℝ) ^ ((x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2)) =
        (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2) := by
      calc _ = ((x5 : ℝ) ^ (3 / 4 : ℝ) * (x5 : ℝ) ^ ((x1 + 1 / 40) / 2)) /
          ((x1 + 1 / 40) / 2) := by ring
        _ = _ := by rw [Real.rpow_add hXpos]
    have h4 : (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2) ≤
        (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) * (x5 : ℝ) ^ ((x1 + 1 / 40) / 2) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hXc' (Real.rpow_nonneg hXpos.le _)
    have h5 : (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) * (x5 : ℝ) ^ ((x1 + 1 / 40) / 2) =
        (x5 : ℝ) ^ (x1 + 31 / 40) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    exact htriv.trans (calc (x18 : ℝ) * Real.log (x18 : ℝ)
        ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) * Real.log (x5 : ℝ) := h1
      _ ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) * ((x5 : ℝ) ^ ((x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2)) := h2
      _ = (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) / ((x1 + 1 / 40) / 2) := h3
      _ ≤ (x5 : ℝ) ^ (3 / 4 + (x1 + 1 / 40) / 2) * (x5 : ℝ) ^ ((x1 + 1 / 40) / 2) := h4
      _ = (x5 : ℝ) ^ (x1 + 31 / 40) := h5)
  · -- long sum: the Vaughan estimate
    have hcase' : (x5 : ℝ) ^ (3 / 4 : ℝ) < (x18 : ℝ) := lt_of_not_ge hcase
    have h2x3 : 2 * (x3 : ℝ) ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) := by
      have hid : ((2 * (x3 : ℝ)) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = 2 * (x3 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
          Real.rpow_one]
      have h := Real.rpow_le_rpow (by positivity) hXb (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rwa [hid] at h
    have h2x3L : 2 * x3 < x18 := by
      have : 2 * (x3 : ℝ) < (x18 : ℝ) := lt_of_le_of_lt h2x3 hcase'
      exact_mod_cast this
    have hmax : Max.max (x6 ^ (2 : ℕ)) x3 = x6 ^ (2 : ℕ) := by
      have : x3 < Max.max (x6 ^ (2 : ℕ)) x3 := by omega
      omega
    have hL2q : x18 < 2 * x6 ^ (2 : ℕ) := by
      rw [hmax] at hL2
      exact hL2
    have hL2qr : (x18 : ℝ) ≤ 2 * (x6 : ℝ) ^ (2 : ℕ) := by
      have : (x18 : ℝ) ≤ ((2 * x6 ^ (2 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_lt hL2q
      push_cast at this
      exact this
    have hqL : (x6 : ℝ) ≤ (x18 : ℝ) := hqX.trans (hX940.trans hcase'.le)
    have hqLnat : x6 ≤ x18 := by exact_mod_cast hqL
    have hqr2 : (x6 : ℝ) ^ (2 : ℕ) ≤ (x5 : ℝ) := by exact_mod_cast hq2
    have hqsqrt : (x6 : ℝ) ≤ Real.sqrt (x5 : ℝ) := (Real.le_sqrt hqpos.le hXpos.le).mpr hqr2
    have happrox : |x8 - (x7 : ℝ) / (x6 : ℝ)| ≤ 1 / (x6 : ℝ) ^ 2 := by
      refine hx14.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      have hmul : (x6 : ℝ) * (x6 : ℝ) ≤ (x6 : ℝ) * Real.sqrt (x5 : ℝ) :=
        mul_le_mul_of_nonneg_left hqsqrt hqpos.le
      nlinarith [show (x6 : ℝ) ^ 2 = (x6 : ℝ) * (x6 : ℝ) by ring]
    have hcop' : IsCoprime (x7 : ℤ) ((x6 : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop
    have hlogX16 : Real.log (16 : ℝ) ≤ Real.log (x5 : ℝ) := Real.log_le_log (by norm_num) hX16
    have hlogXge : 4 * Real.log 2 ≤ Real.log (x5 : ℝ) := by
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith
    have hlog1 : (1 : ℝ) ≤ Real.log (x18 : ℝ) := by
      have h1 : Real.log ((x5 : ℝ) ^ (3 / 4 : ℝ)) < Real.log (x18 : ℝ) :=
        Real.log_lt_log hX34pos hcase'
      have h2 : Real.log ((x5 : ℝ) ^ (3 / 4 : ℝ)) = 3 / 4 * Real.log (x5 : ℝ) :=
        Real.log_rpow hXpos _
      linarith [Real.log_two_gt_d9]
    have hpow : (2 : ℝ) ≤ (x18 : ℝ) ^ (2 / 5 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (6 / 5 : ℝ) := by
        have hh := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 : ℝ) ≤ 6 / 5)
        rwa [Real.rpow_one] at hh
      have h2 : (2 : ℝ) ^ (6 / 5 : ℝ) = (16 : ℝ) ^ (3 / 10 : ℝ) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by
              have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
              rw [h4, Real.rpow_natCast]; norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h3 : (16 : ℝ) ^ (3 / 10 : ℝ) ≤ (x5 : ℝ) ^ (3 / 10 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hX16 (by norm_num)
      have h4 : (x5 : ℝ) ^ (3 / 10 : ℝ) ≤ (x18 : ℝ) ^ (2 / 5 : ℝ) := by
        have h5 : ((x5 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 / 5 : ℝ) = (x5 : ℝ) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_mul hXpos.le]
          norm_num
        rw [← h5]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hcase'.le (by norm_num)
      linarith
    have hV := OAI.Problem337.Vaughan.vonMangoldt_sum_log_bound x8 x7 x6 hq hcop' happrox
      x18 hqLnat hpow hlog1
    rw [Conjectures.Cuts.Task47675fdf04f5f6b9e0847c8c_aux.sum_eq_weightedSum x18 x8]
    refine hV.trans ?_
    unfold OAI.Problem337.Vaughan.approximationEnvelope
    have hqr : Real.sqrt (x6 : ℝ) = (x6 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hq32 : (x6 : ℝ) ^ (3 / 2 : ℝ) ≤ (x5 : ℝ) ^ (27 / 40 : ℝ) := by
      calc (x6 : ℝ) ^ (3 / 2 : ℝ) ≤ ((x5 : ℝ) ^ (9 / 20 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hqpos.le hqX (by norm_num)
        _ = (x5 : ℝ) ^ (27 / 40 : ℝ) := by
          rw [← Real.rpow_mul hXpos.le]
          norm_num
    have hX2740 : (x5 : ℝ) ^ (27 / 40 : ℝ) ≤ (x5 : ℝ) ^ (18 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have t1 : (x18 : ℝ) / Real.sqrt (x6 : ℝ) ≤ 2 * (x5 : ℝ) ^ (18 / 25 : ℝ) := by
      have hstep : (x18 : ℝ) / Real.sqrt (x6 : ℝ) ≤ 2 * (x6 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hqr]
        calc (x18 : ℝ) / (x6 : ℝ) ^ (1 / 2 : ℝ)
            ≤ 2 * (x6 : ℝ) ^ (2 : ℕ) / (x6 : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          _ = 2 * ((x6 : ℝ) ^ (2 : ℕ) / (x6 : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (x6 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_two (x6 : ℝ), div_eq_mul_inv, ← Real.rpow_neg hqpos.le,
                ← Real.rpow_add hqpos]
              norm_num
      exact hstep.trans (mul_le_mul_of_nonneg_left (hq32.trans hX2740) (by norm_num))
    have t2 : (x18 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 * (x5 : ℝ) ^ (18 / 25 : ℝ) := by
      have hstep : (x18 : ℝ) ^ (4 / 5 : ℝ) ≤ (2 * (x6 : ℝ) ^ (2 : ℕ)) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow hLposr.le hL2qr (by norm_num)
      have hstep2 : (2 * (x6 : ℝ) ^ (2 : ℕ)) ^ (4 / 5 : ℝ) =
          (2 : ℝ) ^ (4 / 5 : ℝ) * (x6 : ℝ) ^ (8 / 5 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_two (x6 : ℝ),
          ← Real.rpow_mul hqpos.le]
        norm_num
      have h2le : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
        have hh := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (4 / 5 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at hh
      have hq85 : (x6 : ℝ) ^ (8 / 5 : ℝ) ≤ (x5 : ℝ) ^ (18 / 25 : ℝ) := by
        calc (x6 : ℝ) ^ (8 / 5 : ℝ) ≤ ((x5 : ℝ) ^ (9 / 20 : ℝ)) ^ (8 / 5 : ℝ) :=
            Real.rpow_le_rpow hqpos.le hqX (by norm_num)
          _ = (x5 : ℝ) ^ (18 / 25 : ℝ) := by
            rw [← Real.rpow_mul hXpos.le]
            norm_num
      calc (x18 : ℝ) ^ (4 / 5 : ℝ) ≤ (2 : ℝ) ^ (4 / 5 : ℝ) * (x6 : ℝ) ^ (8 / 5 : ℝ) := by
            rw [← hstep2]; exact hstep
        _ ≤ 2 * (x5 : ℝ) ^ (18 / 25 : ℝ) :=
            mul_le_mul h2le hq85 (Real.rpow_nonneg hqpos.le _) (by norm_num)
    have t3 : Real.sqrt ((x18 : ℝ) * (x6 : ℝ)) ≤ 2 * (x5 : ℝ) ^ (18 / 25 : ℝ) := by
      have hstep : Real.sqrt ((x18 : ℝ) * (x6 : ℝ)) ≤
          Real.sqrt ((2 * (x6 : ℝ) ^ (2 : ℕ)) * (x6 : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hL2qr hqpos.le)
      have hsq : Real.sqrt ((x6 : ℝ) ^ (2 : ℕ)) = (x6 : ℝ) := by
        rw [sq]
        exact Real.sqrt_mul_self hqpos.le
      have hstep2 : Real.sqrt ((2 * (x6 : ℝ) ^ (2 : ℕ)) * (x6 : ℝ)) =
          Real.sqrt 2 * (x6 : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : Real.sqrt ((2 * (x6 : ℝ) ^ (2 : ℕ)) * (x6 : ℝ)) =
            Real.sqrt 2 * ((x6 : ℝ) * Real.sqrt (x6 : ℝ)) := by
          rw [Real.sqrt_mul (by positivity) (x6 : ℝ),
            Real.sqrt_mul (by norm_num) ((x6 : ℝ) ^ (2 : ℕ)), hsq]
          ring
        have h2 : (x6 : ℝ) * Real.sqrt (x6 : ℝ) = (x6 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [hqr]
          calc (x6 : ℝ) * (x6 : ℝ) ^ (1 / 2 : ℝ)
              = (x6 : ℝ) ^ (1 : ℝ) * (x6 : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = (x6 : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hqpos _ _).symm
            _ = (x6 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
        rw [h1, h2]
      have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      calc Real.sqrt ((x18 : ℝ) * (x6 : ℝ)) ≤ Real.sqrt 2 * (x6 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← hstep2]; exact hstep
        _ ≤ 2 * (x5 : ℝ) ^ (18 / 25 : ℝ) :=
            mul_le_mul hsq2 (hq32.trans hX2740) (Real.rpow_nonneg hqpos.le _) (by norm_num)
    have hE : (x18 : ℝ) / Real.sqrt (x6 : ℝ) + (x18 : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt ((x18 : ℝ) * (x6 : ℝ)) ≤ 6 * (x5 : ℝ) ^ (18 / 25 : ℝ) := by
      linarith
    have hlogLX : Real.log (x18 : ℝ) ≤ Real.log (x5 : ℝ) := Real.log_le_log hLposr hL1r
    have hlogX : Real.log (x5 : ℝ) ≤
        (x5 : ℝ) ^ ((x1 + 11 / 200) / 8) / ((x1 + 11 / 200) / 8) :=
      Real.log_le_rpow_div hXpos.le hδ2
    have hlog4 : (Real.log (x18 : ℝ)) ^ (4 : ℕ) ≤
        ((x5 : ℝ) ^ ((x1 + 11 / 200) / 8) / ((x1 + 11 / 200) / 8)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.log_nonneg hL1r') (hlogLX.trans hlogX) 4
    have hXd' : 97200 / ((x1 + 11 / 200) / 8) ^ 4 ≤ (x5 : ℝ) ^ ((x1 + 11 / 200) / 2) := by
      have hid : ((97200 / ((x1 + 11 / 200) / 8) ^ 4) ^ (2 / (x1 + 11 / 200))) ^
          ((x1 + 11 / 200) / 2) = 97200 / ((x1 + 11 / 200) / 8) ^ 4 := by
        rw [← Real.rpow_mul (by positivity)]
        have hexp : (2 / (x1 + 11 / 200)) * ((x1 + 11 / 200) / 2) = 1 := by field_simp
        rw [hexp, Real.rpow_one]
      have h := Real.rpow_le_rpow (by positivity) hXd
        (by linarith : (0 : ℝ) ≤ (x1 + 11 / 200) / 2)
      rwa [hid] at h
    have hpow4 : ((x5 : ℝ) ^ ((x1 + 11 / 200) / 8) / ((x1 + 11 / 200) / 8)) ^ (4 : ℕ) =
        (x5 : ℝ) ^ ((x1 + 11 / 200) / 2) / ((x1 + 11 / 200) / 8) ^ 4 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1
      ring
    have hA : 16200 * (Real.log (x18 : ℝ)) ^ (4 : ℕ) *
        ((x18 : ℝ) / Real.sqrt (x6 : ℝ) + (x18 : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt ((x18 : ℝ) * (x6 : ℝ))) ≤
        16200 * ((x5 : ℝ) ^ ((x1 + 11 / 200) / 8) / ((x1 + 11 / 200) / 8)) ^ (4 : ℕ) *
          (6 * (x5 : ℝ) ^ (18 / 25 : ℝ)) := by
      gcongr
    have hB : 16200 * ((x5 : ℝ) ^ ((x1 + 11 / 200) / 8) / ((x1 + 11 / 200) / 8)) ^ (4 : ℕ) *
        (6 * (x5 : ℝ) ^ (18 / 25 : ℝ)) =
        (97200 / ((x1 + 11 / 200) / 8) ^ 4) *
          ((x5 : ℝ) ^ ((x1 + 11 / 200) / 2) * (x5 : ℝ) ^ (18 / 25 : ℝ)) := by
      rw [hpow4]
      ring
    have hC : (97200 / ((x1 + 11 / 200) / 8) ^ 4) *
        ((x5 : ℝ) ^ ((x1 + 11 / 200) / 2) * (x5 : ℝ) ^ (18 / 25 : ℝ)) ≤
        (x5 : ℝ) ^ ((x1 + 11 / 200) / 2) *
          ((x5 : ℝ) ^ ((x1 + 11 / 200) / 2) * (x5 : ℝ) ^ (18 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_right hXd' (by positivity)
    have hD : (x5 : ℝ) ^ ((x1 + 11 / 200) / 2) *
        ((x5 : ℝ) ^ ((x1 + 11 / 200) / 2) * (x5 : ℝ) ^ (18 / 25 : ℝ)) =
        (x5 : ℝ) ^ (x1 + 31 / 40) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      congr 1
      ring
    exact hA.trans (hB.trans_le (hC.trans hD.le))
