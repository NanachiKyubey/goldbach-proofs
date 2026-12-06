import Goldbach.Defs2
import Goldbach.MovingWindowAuxPrimitive
import MellinAPClasses

/-! Moving-window variance for arbitrary Dirichlet characters under the Dirichlet GRH. -/

namespace Goldbach

open Finset GoldbachBridge.GRHTransfer MovingWindow
open scoped Classical

private theorem window_level_log_le {X m : ℕ} (hX : 3 ≤ X) (hm : 0 < m)
    (hmX : m ≤ 4 * X ^ 2) : Real.log (2 * (m : ℝ) * (4 * (X : ℝ))) ≤ 4 * Real.log (2 * (X : ℝ)) := by
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hmXr : (m : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by exact_mod_cast hmX
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hscale : 2 * (m : ℝ) * (4 * (X : ℝ)) ≤ (2 * (X : ℝ)) ^ 4 := calc
    _ ≤ 2 * (4 * (X : ℝ) ^ 2) * (4 * (X : ℝ)) := by gcongr
    _ = 32 * (X : ℝ) ^ 3 := by ring
    _ ≤ (16 * (X : ℝ)) * (X : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have hb := Real.log_le_log (by positivity) hscale
  rw [Real.log_pow] at hb
  norm_num at hb
  exact hb

private theorem window_primitive_error {m X s h : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hX : 3 ≤ X) (hm : m ≤ 4 * X ^ 2) (hs : s + h ≤ 4 * X) :
    ‖centeredWindow χ s h - centeredWindow χ.primitiveCharacter s h‖ ≤ 128 * Real.log (2 * (X : ℝ)) ^ 2 := by
  let L := Real.log (2 * (X : ℝ))
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm₁
  rw [centeredWindow_eq, centeredWindow_eq, mellin_primitive_eq_one_iff, sub_sub_sub_cancel_right]
  change ‖mellinCharacterMangoldtInterval χ s (s + h) -
    mellinCharacterMangoldtInterval χ.primitiveCharacter s (s + h)‖ ≤ 128 * L ^ 2
  calc
    _ ≤ (Nat.log 2 (s + h) : ℝ) * Real.log (m : ℝ) :=
      mellin_character_interval_primitive_error χ s (s + h)
    _ ≤ (Nat.log 2 (4 * X) : ℝ) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.log_mono_right hs) hlogm
    _ ≤ 8 * Real.log (2 * (m : ℝ) * (4 * X : ℕ)) ^ 2 :=
      majorArc_log_product_bound m (4 * X) (by omega)
    _ ≤ 8 * (4 * L) ^ 2 := by
      push_cast
      have hbase : (2 : ℝ) ≤ 4 * (X : ℝ) := by linarith
      have hlog := majorArc_log_one_le hm₁ hbase
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans hlog) (window_level_log_le hX (NeZero.pos m) hm) 2)
        (by norm_num)
    _ = _ := by ring

private theorem window_small {X m h : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hX : 3 ≤ X) (hsmall : X ≤ 32) (hhX : h ≤ X) :
    (∑ s ∈ Icc (X / 8) (3 * X), ‖centeredWindow χ s h‖ ^ 2) ≤
      1152 * (X : ℝ) * h * Real.log (2 * (X : ℝ)) ^ 4 := by
  let L := Real.log (2 * (X : ℝ))
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 1 ≤ L := by
    simpa only [mul_one, L] using majorArc_log_one_le (q := 1) le_rfl (by linarith : (2 : ℝ) ≤ X)
  have hlog : Real.log (4 * (X : ℝ)) ≤ 2 * L := by
    have hs : 4 * (X : ℝ) ≤ (2 * (X : ℝ)) ^ 2 := by nlinarith only [hXr, sq_nonneg ((X : ℝ) - 3)]
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hp (s : ℕ) (hs : s ∈ Icc (X / 8) (3 * X)) : ‖centeredWindow χ s h‖ ≤ 3 * (h : ℝ) * L := by
    unfold centeredWindow
    have hpr : ‖majorArcPrincipal χ‖ ≤ 1 := by unfold majorArcPrincipal; split_ifs <;> simp
    calc
      _ ≤ ∑ n ∈ Ioc s (s + h), ‖majorArcCentered χ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc s (s + h), 3 * L := by
        apply sum_le_sum
        intro n hn
        have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_le s |>.trans_lt (mem_Ioc.mp hn).1)
        have hnX : (n : ℝ) ≤ 4 * (X : ℝ) := by
          have hs₁ := (mem_Icc.mp hs).2
          have hn₁ := (mem_Ioc.mp hn).2
          exact_mod_cast (show n ≤ 4 * X by omega)
        have hv : ‖vM n‖ ≤ 2 * L := by
          rw [vM, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn₀ hnX).trans hlog)
        unfold majorArcCentered
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have hχ := (mul_le_of_le_one_right (norm_nonneg (vM n)) (χ.norm_le_one (n : ZMod m))).trans hv
        linarith only [hχ, hpr, hL]
      _ = _ := by simp only [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring
  have hh₂ : (h : ℝ) ^ 2 ≤ 32 * (h : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ 32 by exact_mod_cast hhX.trans hsmall) (Nat.cast_nonneg h)
    simpa only [pow_two] using h
  calc
    _ ≤ ∑ _s ∈ Icc (X / 8) (3 * X), (3 * (h : ℝ) * L) ^ 2 :=
      sum_le_sum fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hp s hs) 2
    _ = ((Icc (X / 8) (3 * X)).card : ℝ) * (3 * (h : ℝ) * L) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (3 * (h : ℝ) * L) ^ 2 :=
      mul_le_mul_of_nonneg_right (starts_card_le (by omega)) (sq_nonneg _)
    _ = 36 * (X : ℝ) * (h : ℝ) ^ 2 * L ^ 2 := by ring
    _ ≤ 36 * (X : ℝ) * (32 * (h : ℝ)) * L ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (by positivity))
        (pow_le_pow_right₀ hL (by norm_num)) (sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [L]; ring

/-- Conductor-uniform moving-window variance with logarithmic exponent four. -/
theorem movingWindowBound_log_four (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X m h : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      3 ≤ X → m ≤ 4 * X ^ 2 → 1 ≤ h → h ≤ X →
      (∑ s ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc s (s + h), vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0)‖ ^ 2) ≤
        C * (X : ℝ) * h * Real.log (2 * (X : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hprim⟩ := primitive_window H
  let K := 2 * (256 * C + 4 * (128 : ℝ) ^ 2)
  refine ⟨K + 1152, by dsimp only [K]; positivity, ?_⟩
  intro X m h _ χ hX hm hh hhX
  refine calc
    _ = ∑ s ∈ Icc (X / 8) (3 * X), ‖centeredWindow χ s h‖ ^ 2 := by
      apply sum_congr rfl
      intro s _
      rw [centeredWindow_eq]
      by_cases hχ : χ = 1
      · simp only [if_pos hχ]
      · simp only [if_neg hχ]
    _ ≤ _ := ?_
  let L := Real.log (2 * (X : ℝ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  by_cases hsmall : X ≤ 32
  · exact (window_small χ hX hsmall hhX).trans (by gcongr; linarith only [hK])
  have hc : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc₁ : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hcm : χ.conductor ≤ m := Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level
  have hcond : Real.log (2 * (χ.conductor : ℝ) * X) ^ 4 ≤ (4 * L) ^ 4 := by
    have hs : (X : ℝ) ≤ 4 * (X : ℝ) := by linarith
    refine pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans (majorArc_log_one_le hc₁ hXr)) ?_ 4
    exact (majorArc_log_mono hc₁ le_rfl hXr hs).trans (window_level_log_le hX (NeZero.pos χ.conductor) (hcm.trans hm))
  have hP : (∑ s ∈ Icc (X / 8) (3 * X), ‖centeredWindow χ.primitiveCharacter s h‖ ^ 2) ≤
      (256 * C) * (X : ℝ) * h * L ^ 4 := by
    calc
      _ ≤ C * (X : ℝ) * h * Real.log (2 * (χ.conductor : ℝ) * X) ^ 4 :=
        hprim X χ.conductor h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (by omega) hh hhX
      _ ≤ C * (X : ℝ) * h * (4 * L) ^ 4 := mul_le_mul_of_nonneg_left hcond (by positivity)
      _ = _ := by ring
  let D (s : ℕ) := centeredWindow χ s h - centeredWindow χ.primitiveCharacter s h
  have hD : (∑ s ∈ Icc (X / 8) (3 * X), ‖D s‖ ^ 2) ≤
      (4 * (128 : ℝ) ^ 2) * (X : ℝ) * h * L ^ 4 := by
    calc
      _ ≤ ∑ _s ∈ Icc (X / 8) (3 * X), (128 * L ^ 2) ^ 2 := by
        apply sum_le_sum
        intro s hs
        have hs' := (mem_Icc.mp hs).2
        exact pow_le_pow_left₀ (norm_nonneg _) (window_primitive_error χ hX hm (by omega)) 2
      _ = ((Icc (X / 8) (3 * X)).card : ℝ) * (128 * L ^ 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (4 * (X : ℝ)) * (128 * L ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (starts_card_le (by omega)) (sq_nonneg _)
      _ = (4 * (128 : ℝ) ^ 2) * (X : ℝ) * L ^ 4 := by ring
      _ ≤ _ := by
        calc
          _ ≤ ((4 * (128 : ℝ) ^ 2) * (X : ℝ) * L ^ 4) * h :=
            le_mul_of_one_le_right (by positivity) hhr
          _ = _ := by ring
  calc
    _ ≤ ∑ s ∈ Icc (X / 8) (3 * X), 2 * (‖D s‖ ^ 2 + ‖centeredWindow χ.primitiveCharacter s h‖ ^ 2) := by
      apply sum_le_sum
      intro s _
      simpa only [D, sub_add_cancel] using norm_add_sq_le (D s) (centeredWindow χ.primitiveCharacter s h)
    _ = 2 * ((∑ s ∈ Icc (X / 8) (3 * X), ‖D s‖ ^ 2) +
        (∑ s ∈ Icc (X / 8) (3 * X), ‖centeredWindow χ.primitiveCharacter s h‖ ^ 2)) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * ((4 * (128 : ℝ) ^ 2) * (X : ℝ) * h * L ^ 4 + (256 * C) * (X : ℝ) * h * L ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hD hP) (by norm_num)
    _ = K * (X : ℝ) * h * L ^ 4 := by dsimp only [K]; ring
    _ ≤ _ := by dsimp only [L]; gcongr; linarith

theorem movingWindowBound (H : DirichletLZerosOnLine) : MovingWindowBound := by
  obtain ⟨C, hC, h⟩ := movingWindowBound_log_four H
  exact ⟨C, 4, hC, h⟩

end Goldbach
