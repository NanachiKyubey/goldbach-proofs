import Mathlib
import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2

namespace GoldbachWindowSet

def targetBad (X H : ℕ) : Finset ℕ :=
  {n ∈ Finset.Icc (X - H) X |
    4 ≤ n ∧ Even n ∧
      ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))}

def modulusOneBad (X H : ℕ) : Finset ℕ :=
  {n ∈ Finset.Icc (X - H) X |
    Even n ∧ n % 1 = (0 + 0) % 1 ∧
      ¬(0 : ℕ) < {p ∈ Finset.range (n + 1) |
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % 1 = 0 ∧ (n - p) % 1 = 0}.card}

private theorem mem_modulusOneBad {X H n : ℕ} (hRange : n ∈ Finset.Icc (X - H) X)
    (hEven : Even n)
    (hNoPair : ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) :
    n ∈ modulusOneBad X H := by
  apply Finset.mem_filter.mpr
  refine ⟨hRange, hEven, by simp [Nat.mod_one], ?_⟩
  intro hPos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hPos
  obtain ⟨hpRange, hpPrime, hpOther, _, _⟩ := Finset.mem_filter.mp hp
  exact hNoPair p hpRange ⟨hpPrime, hpOther⟩

theorem target_card_le_shifted (X H : ℕ) (hHX : H ≤ X) :
    ((targetBad X H).card : ℝ) ≤ 1 + ((modulusOneBad (X + 1) H).card : ℝ) := by
  have hSubset : targetBad X H ⊆ insert (X - H) (modulusOneBad (X + 1) H) := by
    intro n hn
    obtain ⟨hRange, _, hEven, hNoPair⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_insert]
    by_cases hFirst : n = X - H
    · exact Or.inl hFirst
    · refine Or.inr (mem_modulusOneBad (Finset.mem_Icc.mpr ?_) hEven hNoPair)
      obtain ⟨hLower, hUpper⟩ := Finset.mem_Icc.mp hRange
      omega
  have hCard := (Finset.card_le_card hSubset).trans (Finset.card_insert_le _ _)
  have hReal : ((targetBad X H).card : ℝ) ≤ ((modulusOneBad (X + 1) H).card : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hCard :
        ((targetBad X H).card : ℝ) ≤ (↑((modulusOneBad (X + 1) H).card + 1) : ℝ))
  simpa only [add_comm] using hReal

end GoldbachWindowSet

private theorem windowShiftRange {X H : ℕ} (hsq : H ^ 2 ≤ X) (hcube : X < H ^ 3) :
    (H : ℝ) < ((X + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ∧
    ((X + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) := by
  constructor
  · rw [← Real.sqrt_eq_rpow]
    apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast Nat.lt_succ_of_le hsq
  · have hc : ((X + 1 : ℕ) : ℝ) ≤ (H : ℝ) ^ 3 := by
      exact_mod_cast Nat.succ_le_of_lt hcube
    calc
      _ ≤ ((H : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hc (by norm_num)
      _ = (H : ℝ) := by
        simpa only [one_div, Nat.cast_ofNat] using
          (Real.pow_rpow_inv_natCast (x := (H : ℝ)) (n := 3) (by positivity) (by decide))

open Filter

private theorem windowCoeff (A C' C : ℝ) (hA : 0 < A) (hC' : 0 < C') (hC : 0 < C) :
    ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → X < H ^ 3 →
      (1 : ℝ) + C' * (H : ℝ) / (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) ≤
        C * (H : ℝ) / Real.log (X : ℝ) ^ A := by
  have hHalf : 0 < C / 2 := half_pos hC
  have hLogSmall := (isLittleO_log_rpow_rpow_atTop A
    (show (0 : ℝ) < 1 / 3 by norm_num)).bound hHalf
  have hLarge : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      max 1 (C' / (C / 2)) ≤ Real.log x ∧
      Real.log x ^ A ≤ (C / 2) * x ^ (1 / 3 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (C' / (C / 2))),
      hLogSmall] with x hx hlog hbound
    have hlogOne : 1 ≤ Real.log x := (le_max_left _ _).trans hlog
    refine ⟨hx, hlog, ?_⟩
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlogOne) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] using hbound
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.1 hLarge
  refine ⟨⌈threshold⌉₊, ?_⟩
  intro X H hX hH
  obtain ⟨hx, hlog, hsmall⟩ := hthreshold (X : ℝ)
    ((Nat.le_ceil threshold).trans (by exact_mod_cast hX))
  have hlogOne : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog
  have hlogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hlogOne
  have hlogPowerPos : 0 < Real.log (X : ℝ) ^ A := Real.rpow_pos_of_pos hlogPos _
  have hroot : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) := by
    have hcube : (X : ℝ) ≤ (H : ℝ) ^ (3 : ℕ) := by exact_mod_cast hH.le
    calc
      (X : ℝ) ^ (1 / 3 : ℝ) ≤ (((H : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hcube (by norm_num)
      _ = (H : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hOne : (1 : ℝ) ≤ (C / 2) * (H : ℝ) / Real.log (X : ℝ) ^ A := by
    apply (le_div_iff₀ hlogPowerPos).2
    simpa only [one_mul] using hsmall.trans (mul_le_mul_of_nonneg_left hroot hHalf.le)
  have hbase : Real.log (X : ℝ) ≤ 1 + Real.log ((X : ℝ) + 1) := by
    have hmono : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 1) :=
      Real.log_le_log (zero_lt_one.trans_le hx) (le_add_of_nonneg_right zero_le_one)
    linarith
  have hbaseOne : 1 ≤ 1 + Real.log ((X : ℝ) + 1) := hlogOne.trans hbase
  have hbasePos : 0 < (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) :=
    pow_pos (zero_lt_one.trans_le hbaseOne) _
  have hpower : Real.log (X : ℝ) ^ A * Real.log (X : ℝ) ≤
      (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) := by
    have hPowAdd : Real.log (X : ℝ) ^ A * Real.log (X : ℝ) =
        Real.log (X : ℝ) ^ (A + 1) := by
      rw [Real.rpow_add hlogPos, Real.rpow_one]
    rw [hPowAdd]
    have hExp : A + 1 ≤ ((⌈A⌉₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil A]
    calc
      Real.log (X : ℝ) ^ (A + 1) ≤ (1 + Real.log ((X : ℝ) + 1)) ^ (A + 1) :=
        Real.rpow_le_rpow hlogPos.le hbase (by linarith)
      _ ≤ (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbaseOne hExp
  have hCLog : C' ≤ (C / 2) * Real.log (X : ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ hHalf).1
    exact (le_max_right _ _).trans hlog
  have hTerm : C' * (H : ℝ) / (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) ≤
      (C / 2) * (H : ℝ) / Real.log (X : ℝ) ^ A := by
    apply (div_le_div_iff₀ hbasePos hlogPowerPos).2
    calc
      C' * (H : ℝ) * Real.log (X : ℝ) ^ A ≤
          ((C / 2) * Real.log (X : ℝ)) * (H : ℝ) * Real.log (X : ℝ) ^ A := by
        gcongr
      _ = (C / 2) * (H : ℝ) * (Real.log (X : ℝ) ^ A * Real.log (X : ℝ)) := by ring
      _ ≤ (C / 2) * (H : ℝ) * (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
  calc
    _ ≤ (C / 2) * (H : ℝ) / Real.log (X : ℝ) ^ A +
        (C / 2) * (H : ℝ) / Real.log (X : ℝ) ^ A := add_le_add hOne hTerm
    _ = _ := by rw [← add_div]; congr 1; ring

theorem Conjectures.Cuts.Task3f9a73dfddd4c63313f0c1cc :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → x9 ^ (2 : ℕ) ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → x8 < x9 ^ (3 : ℕ) → ↑{x15 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x15 ∧ Even x15 ∧ ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro A hA B C _hB hC
  obtain ⟨C', hC', T₁, hAP⟩ := Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem.main_short_window_ap 0 (⌈A⌉₊ + 2)
  obtain ⟨T₂, hCoeff⟩ := windowCoeff A C' C hA hC' hC
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hX hHX hSquare _hLogWindow hCube
  obtain ⟨hUpper, hLower⟩ := windowShiftRange hSquare hCube
  have hAP' := hAP (X + 1) H (by omega) (by omega) 0 0 1 (by decide)
    (by simp) (by decide) (by decide) (by decide) (by decide) hUpper hLower
  have hMid : ((GoldbachWindowSet.modulusOneBad (X + 1) H).card : ℝ) ≤
      C' * (H : ℝ) / (1 + Real.log ((X : ℝ) + 1)) ^ (⌈A⌉₊ + 2) := by
    simpa only [GoldbachWindowSet.modulusOneBad, Nat.cast_add, Nat.cast_one] using hAP'
  exact (GoldbachWindowSet.target_card_le_shifted X H hHX).trans
    ((add_le_add (le_refl (1 : ℝ)) hMid).trans (hCoeff X H (by omega) hCube))
