import Mathlib

open Finset

private theorem centerPsiTruncated (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxN : x ≤ N) :
    Chebyshev.psi x = ∑ k ∈ Icc 1 N,
      if (k:ℝ) ≤ x then ArithmeticFunction.vonMangoldt k else 0 := by
  classical
  unfold Chebyshev.psi
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_Ioc, mem_filter, mem_Icc, Nat.le_floor_iff hx]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨⟨hk, by exact_mod_cast h.trans hxN⟩, h⟩
  · exact fun h => ⟨h.1.1, h.2⟩

private theorem centerBandMass (N : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    Chebyshev.psi b - Chebyshev.psi a =
      ∑ k ∈ Icc 1 N, if a < (k:ℝ) ∧ (k:ℝ) ≤ b then ArithmeticFunction.vonMangoldt k else 0 := by
  classical
  rw [centerPsiTruncated N b (ha.trans hab) hb, centerPsiTruncated N a ha (hab.trans hb),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> grind

private theorem centerSineFloor {r z : ℝ} (hr : 0 ≤ r) (hrz : r ≤ z) (hzr : z ≤ 1-r) :
    Real.sin (Real.pi*r)^2 ≤ Real.sin (Real.pi*z)^2 := by
  have hp := Real.pi_pos
  have hn : 0 ≤ Real.sin (Real.pi*r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le hr) (by nlinarith [mul_nonneg hp.le (show 0 ≤ 1-r by linarith)])
  apply pow_le_pow_left₀ hn _ 2
  by_cases h : z ≤ 1/2
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [mul_nonneg hp.le hr]
    · nlinarith [mul_le_mul_of_nonneg_left h hp.le]
    · exact mul_le_mul_of_nonneg_left hrz hp.le
  · rw [← Real.sin_pi_sub (Real.pi*z)]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [mul_nonneg hp.le hr]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hp.le]
    · nlinarith [mul_le_mul_of_nonneg_left hzr hp.le]

private theorem centerPsiError (x : ℝ) (hx : (10:ℝ)^20 ≤ x) :
    Real.log 2 + Real.log (x+2) + 2*Real.sqrt x*Real.log x ≤ x/200 := by
  have hx0 : 0 < x := by linarith
  let u := Real.sqrt (Real.sqrt x)
  have hu : (10000:ℝ) ≤ u := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hu2 : u^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hs2 := Real.sq_sqrt hx0.le
  have hlogu := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
  have hlog : Real.log x ≤ 4*u := by
    dsimp [u] at hlogu
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0.le] at hlogu
    linarith
  have hexp : Real.log x ≤ Real.sqrt x/2000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith)]
  have herr := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * Real.sqrt x by positivity)
  have hlog2 := Real.log_two_lt_d9
  have hlogx2 : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hsle : Real.sqrt x ≤ x := by
    nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x-1)]
  nlinarith

private theorem centerPsiBandLower (N : ℕ) (hN : (10:ℝ)^20 ≤ (N:ℝ))
    (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    (b-2*a)*Real.log 2 - (N:ℝ)/200 ≤ Chebyshev.psi b - Chebyshev.psi a := by
  have he := centerPsiError N hN
  have hl := Chebyshev.psi_ge' (x := b) (by linarith)
  have hu := Chebyshev.theta_le_log4_mul_x (x := a) (by linarith)
  have hd := Chebyshev.psi_sub_theta_le ha
  have hh := Real.log_le_log (by linarith : 0 < b+2) (by linarith : b+2 ≤ (N:ℝ)+2)
  have hcompare : Real.sqrt a * Real.log a ≤ Real.sqrt (N:ℝ) * Real.log (N:ℝ) :=
    mul_le_mul (Real.sqrt_le_sqrt (hab.trans hb)) (Real.log_le_log (by linarith) (hab.trans hb))
      (Real.log_nonneg ha) (Real.sqrt_nonneg _)
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hu
  nlinarith

theorem centerArithmeticMass (N : ℕ)
    (hN : (2^13-2)*2^61+4*10^18 < N) :
    (N:ℝ)/8 ≤ ∑ k ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2 := by
  classical
  have hNum : (10:ℝ)^20 ≤ (N:ℝ) := by exact_mod_cast (show 10^20 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  let a := (N:ℝ)/6
  let b := 5*(N:ℝ)/6
  let c := (N:ℝ)/4
  let d := 3*(N:ℝ)/4
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : b ≤ N := by dsimp [b]; linarith
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hcd : c ≤ d := by dsimp [c,d]; linarith
  have hd : d ≤ N := by dsimp [d]; linarith
  have h1 := centerPsiBandLower N hNum a b ha hab hb
  have h2 := centerPsiBandLower N hNum c d hc hcd hd
  have hm :
      (∑ k ∈ Icc 1 N, ((if a < (k:ℝ) ∧ (k:ℝ) ≤ b then ArithmeticFunction.vonMangoldt k else 0) +
        (if c < (k:ℝ) ∧ (k:ℝ) ≤ d then ArithmeticFunction.vonMangoldt k else 0))) ≤
      ∑ k ∈ Icc 1 N, 4 * (ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2) := by
    apply Finset.sum_le_sum
    intro k _
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have h6 (hk : a < (k:ℝ) ∧ (k:ℝ) ≤ b) : (1/4:ℝ) ≤ Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2 := by
      obtain ⟨hlo,hhi⟩ := hk
      dsimp [a,b] at hlo hhi
      have hh := centerSineFloor (r := (1/6:ℝ)) (z := (k:ℝ)/N) (by norm_num)
        ((le_div_iff₀ hN0).mpr (by linarith)) ((div_le_iff₀ hN0).mpr (by linarith))
      rw [show Real.pi * (1/6) = Real.pi/6 by ring, Real.sin_pi_div_six] at hh
      rw [show Real.pi * ((k:ℝ)/N) = Real.pi*(k:ℝ)/N by ring] at hh
      norm_num at hh ⊢
      exact hh
    have h4 (hk : c < (k:ℝ) ∧ (k:ℝ) ≤ d) : (1/2:ℝ) ≤ Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2 := by
      obtain ⟨hlo,hhi⟩ := hk
      dsimp [c,d] at hlo hhi
      have hh := centerSineFloor (r := (1/4:ℝ)) (z := (k:ℝ)/N) (by norm_num)
        ((le_div_iff₀ hN0).mpr (by linarith)) ((div_le_iff₀ hN0).mpr (by linarith))
      rw [show Real.pi * (1/4) = Real.pi/4 by ring, Real.sin_pi_div_four] at hh
      rw [show Real.pi * ((k:ℝ)/N) = Real.pi*(k:ℝ)/N by ring] at hh
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    by_cases hs : a < (k:ℝ) ∧ (k:ℝ) ≤ b
    · rw [ite_eq_left hs]
      by_cases ht : c < (k:ℝ) ∧ (k:ℝ) ≤ d
      · rw [ite_eq_left ht]
        nlinarith only [mul_nonneg hΛ (sub_nonneg.mpr (h4 ht))]
      · rw [ite_eq_right ht]
        nlinarith only [mul_nonneg hΛ (sub_nonneg.mpr (h6 hs))]
    · rw [ite_eq_right hs]
      by_cases ht : c < (k:ℝ) ∧ (k:ℝ) ≤ d
      · rw [ite_eq_left ht]
        nlinarith only [hΛ, mul_nonneg hΛ (sub_nonneg.mpr (h4 ht))]
      · rw [ite_eq_right ht, zero_add]
        positivity
  rw [Finset.sum_add_distrib, ← centerBandMass N a b (by linarith) hab hb,
    ← centerBandMass N c d (by linarith) hcd hd, ← Finset.mul_sum] at hm
  dsimp [a,b,c,d] at h1 h2 hm
  have hlog := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) hN0.le
  nlinarith


theorem Conjectures.Cuts.Task2fa8e1f8e5fd2339118b30ff : ∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     have x3 : ℕ → ℝ := fun (x3 : ℕ) => ArithmeticFunction.vonMangoldt x3 * Real.sin (Real.pi * ↑x3 / ↑x1) ^ (2 : ℕ);     ↑x1 / (8 : ℝ) ≤ ∑ x4 ∈ Finset.Icc (1 : ℕ) x1, x3 x4 :=
  centerArithmeticMass
