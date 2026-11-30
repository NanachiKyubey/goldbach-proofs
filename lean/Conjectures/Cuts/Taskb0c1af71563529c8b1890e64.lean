import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.ExplicitPsiSubTheta

open Nat Finset Chebyshev

private lemma root_bound (x : ℝ) (hx : 0 ≤ x) (k a A : ℕ) (hk : 0 < k)
    (hcap : x < ((a:ℝ)+1)^k) (hA : 0 < A) (covers : ∀ i : Fin a, i.val+1 ∣ A) :
    psi (x ^ (k:ℝ)⁻¹) ≤ Real.log A := by
  have hr := (Real.rpow_inv_lt_iff_of_pos hx (show 0 ≤ (a:ℝ)+1 by positivity)
    (show 0 < (k:ℝ) by exact_mod_cast hk)).mpr (by simpa only [Real.rpow_natCast] using hcap)
  have hf : ⌊x^(k:ℝ)⁻¹⌋₊ ≤ a := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt' (Nat.succ_ne_zero a)).mpr
    simpa only [Nat.cast_succ] using hr
  have hdiv : Nat.lcmUpto a ∣ A := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    have h := covers ⟨i-1,by omega⟩
    simpa [Nat.sub_add_cancel hl] using h
  calc
    _ = psi (⌊x^(k:ℝ)⁻¹⌋₊ : ℕ) := psi_eq_psi_coe_floor _
    _ ≤ psi (a:ℕ) := psi_mono (by exact_mod_cast hf)
    _ = _ := psi_eq_log_lcmUpto a
    _ ≤ Real.log (A:ℝ) := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos a)
      (by exact_mod_cast Nat.le_of_dvd hA hdiv)

private lemma block_bound (x : ℝ) (lo hi a b c y j e A B C : ℕ)
    (hlo : (lo:ℝ) ≤ x) (hhi : x ≤ (hi:ℝ))
    (hs : hi < (a+1)^2) (hc : hi < (b+1)^3) (hf : hi < (c+1)^5)
    (hy : y^2 ≤ lo) (hj : 2^j ≤ lo)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (cA : ∀ i : Fin a, i.val+1 ∣ A) (cB : ∀ i : Fin b, i.val+1 ∣ B)
    (cC : ∀ i : Fin c, i.val+1 ∣ C) (hprod : A*B*C ≤ 2^e) (he : 8*e ≤ 3*y*j) :
    psi x - theta x ≤ (3/8:ℝ)*Real.sqrt x*Real.log x := by
  have hx : 0 ≤ x := (Nat.cast_nonneg lo).trans hlo
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hyR : (y:ℝ) ≤ Real.sqrt x := (Real.le_sqrt (Nat.cast_nonneg y) hx).mpr
    ((by exact_mod_cast hy : (y:ℝ)^2 ≤ (lo:ℝ)).trans hlo)
  have hjR : (j:ℝ)*Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((by exact_mod_cast hj : (2:ℝ)^j ≤ (lo:ℝ)).trans hlo)
  have hh : Real.log (A:ℝ) + Real.log (B:ℝ) + Real.log (C:ℝ) ≤ e * Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hprod)
  have ha := root_bound x hx 2 a A (by decide) (hhi.trans_lt (by exact_mod_cast hs)) hA cA
  have hb := root_bound x hx 3 b B (by decide) (hhi.trans_lt (by exact_mod_cast hc)) hB cB
  have hcc := root_bound x hx 5 c C (by decide) (hhi.trans_lt (by exact_mod_cast hf)) hC cC
  have hl := psi_sub_theta_le_psi_add_psi_add_psi x
  have heR : (8:ℝ)*e ≤ 3*y*j := by exact_mod_cast he
  have hfin := mul_le_mul hyR hjR (mul_nonneg (Nat.cast_nonneg _) h2.le) (Real.sqrt_nonneg x)
  nlinarith only [hl, ha, hb, hcc, hh, hfin, mul_le_mul_of_nonneg_right heR h2.le]

private lemma large_bound (x : ℝ) (hx : (262144:ℝ) ≤ x) :
    psi x - theta x ≤ (3/8:ℝ)*Real.sqrt x*Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ x by linarith)
  have hl : 9*Real.log 4 ≤ Real.log x := by
    have h := Real.log_le_log (show (0:ℝ) < 4^9 by norm_num) (show (4:ℝ)^9 ≤ x by norm_num; exact hx)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hroot : (8:ℝ) ≤ x^(1/6:ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num : (0:ℝ)<6)).mpr
    norm_num
    exact hx
  have hmul := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx0 (1/3:ℝ))
  rw [← Real.rpow_add (by linarith), show (1/3:ℝ)+1/6=1/2 by norm_num, ← Real.sqrt_eq_rpow] at hmul
  have h := (Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)).2
  dsimp only at h
  rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
      Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev] at h
  nlinarith only [h, mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_right hmul hlog, mul_nonneg (Real.sqrt_nonneg x) hlog]


set_option maxRecDepth 4096 in
theorem Conjectures.Cuts.Taskb0c1af71563529c8b1890e64 : (∀ (x1 : ℝ), (100 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → ∑ x4 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with ¬Nat.Prime x4, ArithmeticFunction.vonMangoldt x4 ≤ (3 / 8 : ℝ) * √x1 * Real.log x1) := by
  intro x hx _
  have hIcc : Finset.Icc (1:ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0:ℕ) ⌊x⌋₊
  rw [hIcc, ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
  by_cases hu168 : x ≤ 168
  · apply block_bound x 100 168 12 5 2 10 6 22 27720 60 2 (by norm_num only [Nat.cast_ofNat]; exact hx) hu168 <;> decide
  by_cases hu288 : x ≤ 288
  · apply block_bound x 168 288 16 6 3 12 7 31 720720 60 6 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu168).le) hu288 <;> decide
  by_cases hu728 : x ≤ 728
  · apply block_bound x 288 728 26 8 3 16 8 48 26771144400 840 6 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu288).le) hu728 <;> decide
  by_cases hu2208 : x ≤ 2208
  · apply block_bound x 728 2208 46 13 4 26 9 87 9419588158802421600 360360 12 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu728).le) hu2208 <;> decide
  by_cases hu11448 : x ≤ 11448
  · apply block_bound x 2208 11448 106 22 6 46 11 189 725301063514698899942645214354053893901390400 232792560 60 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu2208).le) hu11448 <;> decide
  by_cases hu96720 : x ≤ 96720
  · apply block_bound x 11448 96720 310 45 9 106 13 516 2767518068897473093362179087201230998463822172540015139124367440405097430431382733618319555859624683910206661692218753374808058208000 9419588158802421600 2520 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu11448).le) hu96720 <;> decide
  by_cases hu262144 : x ≤ 262144
  · apply block_bound x 96720 262144 512 64 12 310 16 1860 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000 1182266884102822267511361600 27720 (by norm_num only [Nat.cast_ofNat]; exact (lt_of_not_ge hu96720).le) hu262144 <;> decide
  exact large_bound x (by linarith)
