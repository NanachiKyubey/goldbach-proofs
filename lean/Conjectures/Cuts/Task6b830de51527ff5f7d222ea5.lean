import Conjectures.Goldbach.RhSchoenfeldPsi

open Finset

theorem Conjectures.Cuts.Task6b830de51527ff5f7d222ea5 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → ∀ x5 ≤ x2, |∑ x7 ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt x7 - ↑x5| ≤ ↑x2 / (100000 : ℝ)) := by
  intro hgrh N hN _ m hm
  have hz : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      hgrh 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have hNnat : 10^20 ≤ N := by norm_num at hN ⊢; omega
  have hNreal : (10:ℝ)^20 ≤ N := by exact_mod_cast hNnat
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast hm
  by_cases hm74 : 74 ≤ m
  · have hmreal : (74:ℝ) ≤ m := by exact_mod_cast hm74
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hz m (by linarith)
    rw [Nat.floor_natCast] at hsch
    let y := Real.sqrt (Real.sqrt N)
    have hyy : y^2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hNN : (Real.sqrt (N:ℝ))^2 = N := Real.sq_sqrt (by positivity)
    have hy : 100000 ≤ y := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      linarith
    have hy4 : y^4 = N := by rw [show y^4=(y^2)^2 by ring,hyy,hNN]
    have hlog10 : Real.log 10 ≤ 9 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have hlog5 : Real.log 100000 ≤ 45 := by
      rw [show (100000:ℝ)=10^5 by norm_num,Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [hlog10]
    have hly := Real.log_le_sub_one_of_pos (show 0 < y/100000 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hly
    have hlogN : Real.log N ≤ (180/100000:ℝ)*y := by
      rw [← hy4, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [hly,hlog5,hy]
    have hlogm : Real.log m ≤ (180/100000:ℝ)*y :=
      (Real.log_le_log (by positivity) hmN).trans hlogN
    have hsquare := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1:ℝ) ≤ m)) hlogm 2
    have hb := mul_le_mul (Real.sqrt_le_sqrt hmN) hsquare (sq_nonneg _) (Real.sqrt_nonneg _)
    apply hsch.trans
    apply (div_le_iff₀ (by positivity : 0 < 8*Real.pi)).2
    have hfrac : (0:ℝ) ≤ (N:ℝ)/100000 := by positivity
    have hpi := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 8*Real.pi by linarith [Real.pi_gt_three]) hfrac
    calc
      _ ≤ _ := hb
      _ = (180/100000:ℝ)^2 * ((Real.sqrt N)* y^2) := by ring
      _ = (180/100000:ℝ)^2 * N := by rw [hyy, ← sq, hNN]
      _ ≤ (N:ℝ)/100000 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ _ := by simpa only [mul_one] using hpi
  · have hml : m ≤ 73 := by omega
    have hmr : (m:ℝ) ≤ 73 := by exact_mod_cast hml
    have hl : ∑ k ∈ Icc 1 m, ArithmeticFunction.vonMangoldt k ≤ (Icc 1 m).card * (73:ℝ) := by
      calc
        _ ≤ ∑ k ∈ Icc 1 m, (73:ℝ) := by
          apply sum_le_sum
          intro k hk
          have hk1 : 0 < k := (mem_Icc.mp hk).1
          have hkm := (mem_Icc.mp hk).2
          apply ArithmeticFunction.vonMangoldt_le_log.trans
          have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<k by exact_mod_cast hk1)
          have hk73 : (k:ℝ) ≤ 73 := by exact_mod_cast hkm.trans hml
          linarith only [h,hk73]
        _ = _ := by simp
    have hc : (Icc 1 m).card = m := by simp
    rw [hc] at hl
    have hpos : 0 ≤ ∑ k ∈ Icc 1 m, ArithmeticFunction.vonMangoldt k :=
      sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    apply abs_le.mpr
    constructor <;> linarith only [hmr,hl,hpos,hNreal,Nat.cast_nonneg (α := ℝ) m]
