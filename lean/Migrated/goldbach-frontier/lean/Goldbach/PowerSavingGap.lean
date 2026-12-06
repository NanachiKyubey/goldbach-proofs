import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingGapAuxWeights
import Goldbach.PowerSavingGapAuxPrime
import Goldbach.PowerSavingGapAuxModel

namespace Goldbach

open Finset
open scoped Classical

namespace PowerSavingGap

private lemma addCount_as_sum {N n : ℕ} (h : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = ∑ j ∈ Ioc 0 (n - 1), a j * b (n - j) := by
  have hset : (Icc 1 N).filter (fun j => j < n ∧ n - j ≤ N) = Ioc 0 (n - 1) := by
    ext j
    simp only [mem_Ioc, mem_filter, mem_Icc]
    omega
  rw [addCount, hset]

private lemma addCount_swap {N n : ℕ} (h : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = addCount b a N n := by
  rw [addCount_as_sum h a b, addCount_as_sum h b a]
  refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ioc] at hj ⊢
    omega
  · intro j hj k hk heq
    rw [mem_Ioc] at hj hk
    omega
  · intro j hj
    refine ⟨n - j, ?_, ?_⟩
    · rw [mem_Ioc] at hj ⊢
      omega
    · rw [mem_Ioc] at hj
      omega
  · intro j hj
    have hj' := (mem_Ioc.mp hj).2
    have hsub : n - (n - j) = j := by omega
    rw [hsub, mul_comm]

/-- In the mixed coefficient, divisibility of the model index selects a residue class. -/
private lemma addCount_model_right {N n : ℕ} (hn : n ≤ N) (a : ℕ → ℂ) (R : ℕ) :
    addCount a (model R) N n =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * classSum a 0 (n - 1) d n := by
  rw [addCount_as_sum hn]
  have hterm (j : ℕ) :
      a j * model R (n - j) = ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ n - j),
        (modelWeight R d : ℂ) * a j := by
    rw [model, modelR, Complex.ofReal_sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl fun j _ => hterm j]
  rw [sum_comm' (t' := Icc 1 R)
    (s' := fun d => (Ioc 0 (n - 1)).filter (fun j => j ≡ n [MOD d])) (h := by
      intro j d
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hd, hdiv⟩
        have hjn : j ≤ n := (mem_Ioc.mp hj).2.trans (Nat.sub_le _ _)
        exact ⟨⟨hj, (Nat.modEq_iff_dvd' hjn).mpr hdiv⟩, hd⟩
      · rintro ⟨⟨hj, hmod⟩, hd⟩
        exact ⟨hj, hd, hmod.dvd'⟩)]
  exact sum_congr rfl fun d _ => by rw [classSum, mul_sum]

private lemma cast_cutoff_le (X : ℕ) : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

private lemma cutoff_le {X : ℕ} (hX : 1 ≤ X) : Q₀ X ≤ X := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr hX
  have hr : x X ^ (1 / 3 : ℝ) ≤ x X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  exact Nat.cast_le.mp ((cast_cutoff_le X).trans hr)

private lemma two_le_cutoff {X : ℕ} (hX : 8 ≤ X) : 2 ≤ Q₀ X := by
  have hroot : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply Nat.le_floor
  change (2 : ℝ) ≤ x X ^ (1 / 3 : ℝ)
  rw [← hroot]
  have h : (8 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  exact Real.rpow_le_rpow (by norm_num) h (by norm_num)

private lemma centered_count_re (X n : ℕ) (hn : n ≤ Y X) :
    (addCount (f X) (f X) (Y X) n).re =
      (addCount vM vM (Y X) n).re - (addCount (g X) (g X) (Y X) n).re -
        2 * (addCount (f X) (g X) (Y X) n).re := by
  have hsplit : addCount vM vM (Y X) n =
      addCount (f X) (f X) (Y X) n + addCount (g X) (g X) (Y X) n +
        addCount (f X) (g X) (Y X) n + addCount (g X) (f X) (Y X) n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  rw [addCount_swap hn (g X) (f X)] at hsplit
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  linarith only [hre]

end PowerSavingGap

open PowerSavingGap

/-- The mixed coefficient is bounded by the class errors weighted by the model. -/
theorem ps_mixed_coefficient_of : ps_mixed_coefficient := by
  intro H
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, ?_⟩
  intro X n hX _hn hnY
  rw [g, addCount_model_right hnY]
  have hclass (d : ℕ) (hd : d ∈ Icc 1 (Q₀ X)) :
      ‖classSum (f X) 0 (n - 1) d n‖ ≤ C * Real.sqrt (x X) * L X ^ 2 + W₁ X := by
    obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
    have hdX : d ≤ X := hdQ.trans (cutoff_le (by omega))
    have h₁ := hprime X d n 0 (n - 1) hX hd₁ hdX (Nat.zero_le _)
      ((Nat.sub_le _ _).trans hnY)
    have h₂ := ps_model_class_of (Q₀ X) d n 0 (n - 1) hd₁ hdQ (Nat.zero_le _)
    have hsplit : classSum (f X) 0 (n - 1) d n =
        classSum vM 0 (n - 1) d n - classSum (model (Q₀ X)) 0 (n - 1) d n := by
      simp only [classSum, f, g, sum_sub_distrib]
    rw [hsplit]
    exact (Exc.norm_sub_le_two _ _ _).trans (add_le_add h₁ h₂)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 (Q₀ X), |modelWeight (Q₀ X) d| *
        (C * Real.sqrt (x X) * L X ^ 2 + W₁ X) := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; rfl

/-- For large cutoffs the exceptional coefficient of the centered square is negative. -/
theorem ps_signed_gap_of (hlog : ps_log_budget) : ps_signed_gap := by
  intro H
  obtain ⟨C, hC, hmix⟩ := ps_mixed_coefficient_of H
  let K := 44 + 6 * C
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨X₀, _, hbudget⟩ := hlog (2 * K) (1 / 6) 4 (by norm_num)
  refine ⟨max 8 X₀, (by norm_num : 3 ≤ 8).trans (le_max_left 8 X₀), ?_⟩
  intro X hX n hn
  have hX₈ := (le_max_left 8 X₀).trans hX
  have hX₃ : 3 ≤ X := by omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hxpos := zero_lt_one.trans_le hx
  obtain ⟨⟨hXn, hnY⟩, heven, hnp⟩ := Exc.mem_sumFailures.mp hn
  have hn₁ : 1 ≤ n := by omega
  have hYn : n ≤ Y X := hnY
  have hxn : x X ≤ (n : ℝ) := Nat.cast_le.mpr hXn
  let T := x X ^ (1 / 3 : ℝ)
  let U := x X ^ (5 / 6 : ℝ)
  let M := (Q₀ X : ℝ) * W X
  have hQ₂ := two_le_cutoff hX₈
  have hQ₁ : 1 ≤ Q₀ X := by omega
  obtain ⟨hweights, htotal⟩ := ps_model_weights_of (Q₀ X) hQ₁
  have hW₁ : W₁ X ≤ M := htotal
  have hW₁₀ : 0 ≤ W₁ X := by
    unfold W₁ weightTotal
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hW₀ : 0 ≤ W X := by unfold W weightBound; positivity
  have hM₀ : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hW₀
  have hW : W X ≤ 3 * L X ^ 2 := by
    have hQY : Q₀ X ≤ Y X := by
      have hQX := cutoff_le (show 1 ≤ X by omega)
      unfold Y
      omega
    have hlogQ := Real.log_le_log (Nat.cast_pos.mpr hQ₁) (Nat.cast_le.mpr hQY)
    rw [cast_Y] at hlogQ
    unfold W weightBound
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    unfold L
    linarith
  have hM : M ≤ 3 * T * L X ^ 2 := by
    calc
      _ ≤ T * (3 * L X ^ 2) := mul_le_mul (cast_cutoff_le X) hW hW₀
        (Real.rpow_nonneg hxpos.le _)
      _ = _ := by ring
  have hTU : T ^ 2 ≤ U := by
    have hsquare : T ^ 2 = x X ^ (2 / 3 : ℝ) := by
      dsimp [T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    rw [hsquare]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hM_sq : M ^ 2 ≤ 9 * U * L X ^ 4 := by
    calc
      _ ≤ (3 * T * L X ^ 2) ^ 2 := pow_le_pow_left₀ hM₀ hM 2
      _ = 9 * T ^ 2 * L X ^ 4 := by ring
      _ ≤ _ := by gcongr
  have hsqrtU : Real.sqrt (x X) ≤ U := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hproduct : T * Real.sqrt (x X) = U := by
    dsimp [T, U]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
    norm_num
  have hvM : (addCount vM vM (Y X) n).re ≤ 8 * U * L X ^ 4 := by
    have hY : 1 ≤ Y X := hn₁.trans hYn
    have hlogY : Real.log (Y X : ℝ) ≤ L X := by rw [cast_Y]; unfold L; linarith
    have hlogY_sq := pow_le_pow_left₀ (Real.log_natCast_nonneg (Y X)) hlogY 2
    have hL₂ : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ (one_le_L X) (by norm_num)
    calc
      _ ≤ 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X) ^ 2 := Exc.addCount_vM_re_le hY hnp
      _ ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_Y_le X) (by norm_num))
          hlogY_sq (sq_nonneg _) (by positivity)
      _ = 8 * Real.sqrt (x X) * L X ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hmodel : (n : ℝ) - 2 * M ^ 2 ≤ (addCount (g X) (g X) (Y X) n).re :=
    modelSumLower (Q₀ X) (Y X) n (W X) hQ₂ hweights hn₁ hYn heven
  have hmix' : ‖addCount (f X) (g X) (Y X) n‖ ≤ (3 * C + 9) * U * L X ^ 4 := by
    calc
      _ ≤ W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X) := hmix X n hX₃ hn₁ hYn
      _ = W₁ X * (C * Real.sqrt (x X) * L X ^ 2) + W₁ X ^ 2 := by ring
      _ ≤ (3 * T * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2) + 9 * U * L X ^ 4 := by
        exact add_le_add (mul_le_mul_of_nonneg_right (hW₁.trans hM) (by positivity))
          ((pow_le_pow_left₀ hW₁₀ hW₁ 2).trans hM_sq)
      _ = 3 * C * (T * Real.sqrt (x X)) * L X ^ 4 + 9 * U * L X ^ 4 := by ring
      _ = _ := by rw [hproduct]; ring
  have hmix_re : -(addCount (f X) (g X) (Y X) n).re ≤ (3 * C + 9) * U * L X ^ 4 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hmix')
  have hsmall := hbudget X ((le_max_right 8 X₀).trans hX)
  rw [abs_of_pos (mul_pos (by norm_num) hK)] at hsmall
  have habsorb : x X ^ (1 / 6 : ℝ) * U = x X := by
    dsimp [U]
    rw [← Real.rpow_add hxpos]
    norm_num
  have hscaled := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ U from Real.rpow_nonneg hxpos.le _)
  rw [habsorb] at hscaled
  rw [centered_count_re X n hYn]
  dsimp [K] at hscaled
  nlinarith only [hvM, hmodel, hM_sq, hmix_re, hxn, hscaled]

end Goldbach
