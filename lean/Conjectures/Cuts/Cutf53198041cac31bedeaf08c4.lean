import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- child 1 zh: 初等互素素数幂筛除差界：对 31 ≤ q ≤ 105 与 x ≥ 1，与 q 互素的 von Mangoldt 和与完整和之差的绝对值至多为 3·log x。
-- child 1 en: Elementary coprime prime-power sieve bound: for 31 <= q <= 105 and x >= 1, the coprime von Mangoldt sum differs from the full sum by at most 3 log x.
-- child 2 zh: 无模数显式 von Mangoldt 主项误差界：对 x ≥ 10¹²，完整 von Mangoldt 和与 x 之差的绝对值至多为 x/(8400·log x) − 3·log x。
-- child 2 en: Modulus-free explicit von Mangoldt error bound: for x >= 10^12, the full von Mangoldt sum differs from x by at most x/(8400 log x) - 3 log x.

theorem Conjectures.Cuts.Cutf53198041cac31bedeaf08c4
    (h₁ : ∀ (q x : ℕ), (31 : ℕ) ≤ q → q ≤ (105 : ℕ) → (1 : ℕ) ≤ x →
      |(∑ n ∈ Finset.range (x + (1 : ℕ)) with n.Coprime q, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt n)| ≤
        (3 : ℝ) * Real.log (↑x : ℝ))
    (h₂ : ∀ (x : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x →
      |(∑ n ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt n) - (↑x : ℝ)| ≤
        (↑x : ℝ) / ((8400 : ℝ) * Real.log (↑x : ℝ)) - (3 : ℝ) * Real.log (↑x : ℝ)) :
    (∀ (x1 x2 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (10 : ℕ) ^ (12 : ℕ) ≤ x2 → |∑ x6 ∈ Finset.range (x2 + (1 : ℕ)) with x6.Coprime x1, ArithmeticFunction.vonMangoldt x6 - ↑x2| ≤ ↑x1.totient * ↑x2 / ((100800 : ℝ) * Real.log ↑x2)) := by
  intro q x hq1 hq2 hx
  have hx_gt_one : (1 : ℕ) < x :=
    lt_of_lt_of_le (by norm_num : (1 : ℕ) < (10 : ℕ) ^ (12 : ℕ)) hx
  have hlog : (0 : ℝ) < Real.log (↑x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx_gt_one)
  have hdvd_tot : ∀ d : ℕ, d ∣ q → (12 : ℕ) ≤ d.totient → (12 : ℕ) ≤ q.totient := by
    intro d hd h12
    exact le_trans h12 (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hd))
  have hcov_all : ∀ k ∈ Finset.Icc (31 : ℕ) (105 : ℕ),
      (∃ p ∈ ([13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] : List ℕ), p ∣ k) ∨
      (∃ d ∈ ([25, 27, 32, 49] : List ℕ), d ∣ k) ∨
      (∃ ab ∈ ([(3, 7), (4, 7), (3, 11), (5, 7), (4, 9), (8, 5), (4, 11), (9, 5), (16, 3), (5, 11), (4, 15), (7, 11)] : List (ℕ × ℕ)), ab.1 * ab.2 ∣ k) := by
    decide
  have hprimes_ok : ∀ p ∈ ([13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] : List ℕ), Nat.Prime p ∧ (13 : ℕ) ≤ p := by
    decide
  have hpp_ok : ∀ d ∈ ([25, 27, 32, 49] : List ℕ), (12 : ℕ) ≤ d.totient := by
    decide
  have hcop_ok : ∀ ab ∈ ([(3, 7), (4, 7), (3, 11), (5, 7), (4, 9), (8, 5), (4, 11), (9, 5), (16, 3), (5, 11), (4, 15), (7, 11)] : List (ℕ × ℕ)), ab.1.Coprime ab.2 ∧ (12 : ℕ) ≤ ab.1.totient * ab.2.totient := by
    decide
  have htot12 : (12 : ℕ) ≤ q.totient := by
    rcases hcov_all q (Finset.mem_Icc.mpr ⟨hq1, hq2⟩) with ⟨p, hp, hd⟩ | ⟨d, hdm, hd⟩ | ⟨ab, hab, hd⟩
    · obtain ⟨hpr, h13⟩ := hprimes_ok p hp
      apply hdvd_tot p hd
      rw [Nat.totient_prime hpr]
      omega
    · exact hdvd_tot d hd (hpp_ok d hdm)
    · obtain ⟨hcop, h12⟩ := hcop_ok ab hab
      apply hdvd_tot (ab.1 * ab.2) hd
      rwa [Nat.totient_mul hcop]
  have htot : (12 : ℝ) ≤ (↑q.totient : ℝ) := by exact_mod_cast htot12
  have h₁x := h₁ q x hq1 hq2 hx_gt_one.le
  have h₂x := h₂ x hx
  generalize (∑ n ∈ Finset.range (x + (1 : ℕ)) with n.Coprime q, ArithmeticFunction.vonMangoldt n) = A at h₁x ⊢
  generalize (∑ n ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt n) = B at h₁x h₂x
  have hsplit : A - (↑x : ℝ) = (A - B) + (B - (↑x : ℝ)) := by ring
  have hden : (0 : ℝ) < (100800 : ℝ) * Real.log (↑x : ℝ) :=
    mul_pos (by norm_num) hlog
  have hx_nonneg : (0 : ℝ) ≤ (↑x : ℝ) := Nat.cast_nonneg x
  rw [hsplit]
  calc
    |(A - B) + (B - (↑x : ℝ))| ≤ |A - B| + |B - (↑x : ℝ)| := abs_add_le _ _
    _ ≤ (3 : ℝ) * Real.log (↑x : ℝ) +
        ((↑x : ℝ) / ((8400 : ℝ) * Real.log (↑x : ℝ)) - (3 : ℝ) * Real.log (↑x : ℝ)) := by
      exact add_le_add h₁x h₂x
    _ = (↑x : ℝ) / ((8400 : ℝ) * Real.log (↑x : ℝ)) := by ring
    _ = (12 : ℝ) * (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) := by
      field_simp
      ring
    _ ≤ (↑q.totient : ℝ) * (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htot hx_nonneg) hden.le
