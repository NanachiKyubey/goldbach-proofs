import Mathlib

/-!
# Goldbach.DigitsSieveAuxSep: Farey points are `1/R²`-separated modulo `1` (module M6)

Two distinct reduced fractions `h/q ≠ h'/q'` with `1 ≤ q, q' ≤ R`, `0 ≤ h < q`, `0 ≤ h' < q'`
satisfy `|h/q - h'/q' - n| ≥ 1/R²` for every integer `n`: the numerator
`h q' - h' q - n q q'` of `h/q - h'/q' - n` over `q q'` is a nonzero integer (a zero numerator
forces `q ∣ q'`, `q' ∣ q`, hence `q = q'` and `h = h' + n q`, so `n = 0`, `h = h'`).
-/

namespace Goldbach
namespace DigitsSieve

open Finset

/-- Distinct reduced fractions of denominator `≤ R` are `1/R²`-separated modulo `1`. -/
theorem farey_sep (R q h q' h' : ℕ) (hq1 : 1 ≤ q) (hqR : q ≤ R) (hh : h < q)
    (hc : Nat.Coprime h q) (hq1' : 1 ≤ q') (hqR' : q' ≤ R) (hh' : h' < q')
    (hc' : Nat.Coprime h' q') (hne : (q, h) ≠ (q', h')) (n : ℤ) :
    (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ |(h : ℝ) / q - (h' : ℝ) / q' - n| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hqne' : (q' : ℝ) ≠ 0 := hq0'.ne'
  have hm : (h : ℝ) / q - (h' : ℝ) / q' - n =
      ((((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) : ℝ) / ((q : ℝ) * q') := by
    push_cast
    field_simp
  have hmne : (((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) ≠ 0 := by
    intro hm0
    have hd1 : (q : ℤ) ∣ (q' : ℤ) := by
      have h1 : (q : ℤ) ∣ (h : ℤ) * q' := ⟨h' + n * q', by linear_combination hm0⟩
      exact (Nat.isCoprime_iff_coprime.mpr hc).symm.dvd_of_dvd_mul_left h1
    have hd2 : (q' : ℤ) ∣ (q : ℤ) := by
      have h1 : (q' : ℤ) ∣ (h' : ℤ) * q := ⟨h - n * q, by linear_combination (-1 : ℤ) * hm0⟩
      exact (Nat.isCoprime_iff_coprime.mpr hc').symm.dvd_of_dvd_mul_left h1
    have hqq : q = q' :=
      Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd1) (Int.natCast_dvd_natCast.mp hd2)
    subst hqq
    have hq0z : (0 : ℤ) < q := by exact_mod_cast hq1
    have h3 : (q : ℤ) * ((h : ℤ) - h' - n * q) = 0 := by linear_combination hm0
    have h4 : (h : ℤ) - h' = n * q := by
      rcases mul_eq_zero.1 h3 with h0 | h0
      · omega
      · linarith
    have hhz : (h : ℤ) < q := by exact_mod_cast hh
    have hhz' : (h' : ℤ) < q := by exact_mod_cast hh'
    have hn : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · nlinarith [Int.natCast_nonneg h, Int.natCast_nonneg h']
      · nlinarith [Int.natCast_nonneg h, Int.natCast_nonneg h']
    subst hn
    have h5 : h = h' := by omega
    exact hne (by rw [h5])
  rw [hm, abs_div, abs_of_pos (mul_pos hq0 hq0')]
  have h1 : (1 : ℝ) ≤ |((((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) : ℝ)| := by
    have := Int.one_le_abs hmne
    exact_mod_cast this
  have h2 : (q : ℝ) * q' ≤ ((R ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hqR) (by exact_mod_cast hqR') hq0'.le (by positivity)
  calc (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ 1 / ((q : ℝ) * q') :=
        one_div_le_one_div_of_le (mul_pos hq0 hq0') h2
    _ ≤ _ := by gcongr

end DigitsSieve
end Goldbach
