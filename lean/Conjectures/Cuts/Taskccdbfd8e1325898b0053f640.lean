import Conjectures.Cuts.Task8fe25714b63de2437f183bdc

open Finset GoldbachPsi1500
open Band2500 (A δ V)

private theorem upperKernelTerm {x : ℝ} {ρ : ℂ} (hx : 0 < x)
    (hb : 0 < ρ.re) (hb' : ρ.re < 1) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + δ * x + δ * x) ^ ρ.re / |ρ.im|)
        (4 * (x + δ * x + δ * x) ^ (ρ.re + 2) / ((δ * x) ^ 2 * |ρ.im| ^ 3)) ≤
      PsiFinishAssembly.endpointTerm (Real.log x) ρ * x := by
  let e := Real.exp (-Real.log x * (1 - ρ.re))
  have hA : (1 : ℝ) ≤ A := by norm_num [A, δ]
  have hAp : 0 < A := by linarith
  have hs : x + δ * x + δ * x = A * x := by unfold A; ring
  have hxpow : x ^ ρ.re = e * x := by
    calc
      x ^ ρ.re = Real.exp (Real.log x * ρ.re) := Real.rpow_def_of_pos hx _
      _ = Real.exp (-Real.log x * (1 - ρ.re) + Real.log x) := by congr 1; ring
      _ = e * x := by rw [Real.exp_add, Real.exp_log hx]
  have hpow : (x + δ * x + δ * x) ^ ρ.re ≤ A * (e * x) := by
    rw [hs, Real.mul_rpow hAp.le hx.le, hxpow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hA hb'.le) (by dsimp [e]; positivity)
  have hpow₂ : (x + δ * x + δ * x) ^ (ρ.re + 2) ≤ A * (e * x) * (A * x) ^ 2 := by
    rw [Real.rpow_add (by rw [hs]; positivity), Real.rpow_two]
    rw [hs] at hpow ⊢
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have h₁ : (x + δ * x + δ * x) ^ ρ.re / |ρ.im| ≤ e * x * (A / |ρ.im|) := by
    calc _ ≤ _ := div_le_div_of_nonneg_right hpow (abs_nonneg _)
         _ = _ := by ring
  have h₂ : 4 * (x + δ * x + δ * x) ^ (ρ.re + 2) / ((δ * x) ^ 2 * |ρ.im| ^ 3) ≤
      e * x * (4 * A ^ 3 / (δ ^ 2 * |ρ.im| ^ 3)) := by
    calc
      _ ≤ (4 * (A * (e * x) * (A * x) ^ 2)) / ((δ * x) ^ 2 * |ρ.im| ^ 3) :=
        div_le_div_of_nonneg_right (by linarith only [hpow₂]) (by positivity)
      _ = _ := by
        by_cases ht : ρ.im = 0
        · simp [ht]
        · field_simp [hx.ne', abs_ne_zero.mpr ht, show δ ≠ 0 by norm_num [Band2500.δ]]
  have hm := min_le_min h₁ h₂
  rw [← mul_min_of_nonneg _ _ (by dsimp [e]; positivity : 0 ≤ e * x)] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))
  change _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (e * _) * x
  convert hm' using 1
  ring

theorem Conjectures.Cuts.Taskccdbfd8e1325898b0053f640 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx hlo hhi
  refine abs_le.mpr ⟨Conjectures.Cuts.Task8fe25714b63de2437f183bdc x hx hlo hhi, ?_⟩
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 10 ^ 19).trans_le hx
  have hcomp : PsiFinishAssembly.DecayComparison := fun L z hL _ hz0 hz1 ht hz =>
    PsiFinishTools.scale_exp hL (Goldbach8feEnds.zero_gap hz0 hz1 ht hz)
  have hmass := PsiFinishAssembly.spectrum_of_1500 hlo hhi hcomp
    (Blo := 5e-11) (Bmid := 4.7e-10) (Bhi := 3e-13)
    Goldbach8feEnds.low_zero_sum PsiFinishGlue.middle_zero_sum Goldbach8feEnds.high_zero_sum
    (by norm_num)
  have logV : Real.log V ≤ 93 := by
    rw [show V = (10 : ℝ) ^ 40 from rfl, Real.log_pow, Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hx42 : 10 ^ 42 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hx0).mp
    rw [Real.log_pow, Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  let h := δ * x
  have hh : 0 < h := by dsimp [h, δ]; positivity
  obtain ⟨Z, hZ, hE⟩ := ThetaTail.smoothed_explicit_bound
    ((by norm_num : (2 : ℝ) ≤ 10 ^ 42).trans hx42) hh (by norm_num [V] : 3 ≤ V)
  have hsum := sum_le_sum (s := Z) (fun ρ hm =>
    upperKernelTerm hx0 ((hZ ρ).mp hm).1 ((hZ ρ).mp hm).2.1)
  rw [← sum_mul] at hsum
  have hsize : x + h + h = A * x := by dsimp [h, A]; ring
  have htrunc : 2 * (2 * (x + h + h) ^ 2 * (Real.log V + 5) / V + 4 * (x + h + h)) / h ≤ 8e-25 * x := by
    rw [div_le_iff₀ hh]
    have hb : 2 * (x + h + h) ^ 2 * (Real.log V + 5) / V ≤ 2 * (x + h + h) ^ 2 * 98 / V :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num [V])
    rw [hsize] at hb ⊢
    dsimp [h, A, δ, V] at hb ⊢
    nlinarith only [hb, hx42, sq_nonneg x]
  have habs : |ThetaTail.smoothedPsi x h - (x + h)| ≤ (8e-25 + 8.5e-7 / Real.log x) * x :=
    (hE.trans (add_le_add htrunc (hsum.trans (mul_le_mul_of_nonneg_right (hmass Z hZ) hx0.le)))).trans_eq (by ring)
  have hψ := (ThetaTail.smoothed_sandwich x hh).1
  have hEupper := (abs_le.mp habs).2
  have hlog : 0 < Real.log x := by linarith
  have hcoeff : (8e-25 + δ) + 8.5e-7 / Real.log x ≤ 875e-9 / Real.log x := by
    rw [le_div_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
    dsimp only [Band2500.δ]
    linarith only [hhi]
  calc
    Chebyshev.psi x - x ≤ (8e-25 + 8.5e-7 / Real.log x) * x + h := by linarith only [hψ, hEupper]
    _ = ((8e-25 + δ) + 8.5e-7 / Real.log x) * x := by dsimp [h]; ring
    _ ≤ (875e-9 / Real.log x) * x := mul_le_mul_of_nonneg_right hcoeff hx0.le
    _ = 875e-9 * x / Real.log x := by ring
