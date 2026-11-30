import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

private theorem properPowerCount (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k)).card ≤
      (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
  let B := (Finset.range (Nat.sqrt n + 1)).product (Finset.range (Nat.log 2 n + 1))
  have cover : (Finset.range (n + 1)).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k) ⊆
      B.image (fun w => w.1 ^ w.2) := by
    intro k hk
    obtain ⟨hkr, hkP, hkN⟩ := Finset.mem_filter.mp hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    obtain ⟨p, j, hp, hj, hEq⟩ := hkP
    have hprime : Nat.Prime p := Nat.prime_iff.mpr hp
    have hp2 := hprime.two_le
    have hj2 : 2 ≤ j := by
      by_contra hh
      have he : j = 1 := by omega
      exact hkN (by simpa [he, ← hEq] using hprime)
    have hBase : p ≤ Nat.sqrt n :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hprime.pos hj2).trans (hEq.le.trans hkn))
    have hExp : j ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp2 j).trans (hEq.le.trans hkn))
    exact Finset.mem_image.mpr ⟨(p, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hEq⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (by simp [B]))

private theorem shiftedProperPowerCount (n h : ℕ) :
    ((Finset.Ico n (2 * n)).filter
      (fun k => IsPrimePow (k - h) ∧ ¬Nat.Prime (k - h))).card ≤
      (Nat.sqrt (2 * n) + 1) * (Nat.log 2 (2 * n) + 1) := by
  classical
  let S := (Finset.Ico n (2 * n)).filter
    (fun k => IsPrimePow (k - h) ∧ ¬Nat.Prime (k - h))
  let T := (Finset.range (2 * n + 1)).filter
    (fun k => IsPrimePow k ∧ ¬Nat.Prime k)
  have pos (k : ℕ) (hk : k ∈ S) : h < k := by
    have hp := (Finset.mem_filter.mp hk).2.1
    by_contra hh
    rw [Nat.sub_eq_zero_of_le (by omega : k ≤ h)] at hp
    exact not_isPrimePow_zero hp
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => k - h)
    · intro k hk
      obtain ⟨hkI, hp, hn⟩ := Finset.mem_filter.mp hk
      obtain ⟨_, hklt⟩ := Finset.mem_Ico.mp hkI
      change k - h ∈ T
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hp, hn⟩
    · intro a ha b hb he
      have ha' := pos a ha
      have hb' := pos b hb
      change a - h = b - h at he
      omega
  exact hcard.trans (properPowerCount (2 * n))

private theorem logTwoNatBound (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hc : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Nat.log 2 n) : 0 ≤ (Nat.log 2 n : ℝ))
  linarith

theorem Conjectures.Cuts.Task4303e439301641fa107e8006 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, ∀ (x6 : ℕ), ↑{x7 ∈ Finset.Ico x4 ((2 : ℕ) * x4) | IsPrimePow (x7 - x6) ∧ ¬Nat.Prime (x7 - x6)}.card ≤ x1 * ↑x4 / Real.log ↑x4 ^ (2 : ℕ) := by
  classical
  intro e he
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 3 (by norm_num)).def
    (show 0 < e / 18 by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max 2 ⌈a⌉₊, ?_⟩
  intro n hn h
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : 0 < (n : ℝ) := by linarith
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlog1 : 1 ≤ 2 * Real.log (n : ℝ) := by linarith [Real.log_two_gt_d9]
  have hl : 0 < Real.log (n : ℝ) := by linarith
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (n : ℝ) * 2 := by
    have hz : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ (2 : ℝ) * n := by
      exact_mod_cast Nat.sqrt_le' (2 * n)
    have hq := Real.sq_sqrt hn0.le
    have hs0 : 0 ≤ (Nat.sqrt (2 * n) : ℝ) := by positivity
    nlinarith [sq_nonneg ((Nat.sqrt (2 * n) : ℝ) - 2 * Real.sqrt (n : ℝ))]
  have hd : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ 6 * Real.log (n : ℝ) := by
    have hlog := logTwoNatBound (2 * n) (by omega)
    push_cast at hlog
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hlog
    linarith
  have hc : (((Finset.Ico n (2 * n)).filter
      (fun k => IsPrimePow (k - h) ∧ ¬Nat.Prime (k - h))).card : ℝ) ≤
      18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    calc
      _ ≤ ((Nat.sqrt (2 * n) : ℝ) + 1) * ((Nat.log 2 (2 * n) : ℝ) + 1) := by
        exact_mod_cast shiftedProperPowerCount n h
      _ ≤ (3 * Real.sqrt (n : ℝ)) * (6 * Real.log (n : ℝ)) := by
        apply mul_le_mul (by linarith) hd (by positivity) (by positivity)
      _ = _ := by ring
  have han : a ≤ (n : ℝ) := (Nat.le_ceil a).trans
    (by exact_mod_cast (le_max_right 2 ⌈a⌉₊).trans hn)
  have ht := ha (n : ℝ) han
  rw [Real.rpow_ofNat] at ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le _), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have heq := Real.sq_sqrt hn0.le
  apply (le_div_iff₀ (pow_pos hl 2)).mpr
  calc
    _ ≤ (18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (18 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) ^ 3 := by ring
    _ ≤ (18 * Real.sqrt (n : ℝ)) * ((e / 18) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = e * (n : ℝ) := by nlinarith
