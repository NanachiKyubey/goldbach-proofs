import Goldbach.DigitsRamanujanAuxModel
import Goldbach.Fourier

/-!
# Goldbach.DigitsRamanujanAuxKluyver (module M4, part 2)

Kluyver's formula `c_q(n) = ∑*_{h mod q} e(hn/q)` for `c_q = ModelCount.ram q`, by Möbius
inversion of the coprimality condition:
`∑*_{h mod q} e(hn/q) = ∑_{d ∣ q} μ(d) ∑_{h < q, d ∣ h} e(hn/q) = ∑_{d ∣ q} μ(d) (q/d) [q/d ∣ n]`,
the last step by the orthogonality relation `Goldbach.Fourier.sum_e_range` on the multiples of `d`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Digits
namespace Ram

open ModelCount

/-- `ram` as a sum over divisors with the Möbius factor on the small divisor. -/
lemma ram_eq_sum_divisors (q a : ℕ) :
    ram q a = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      (if (q / d) ∣ a then ((q / d : ℕ) : ℝ) else 0) := by
  unfold ram
  exact Nat.sum_divisorsAntidiagonal
    (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℝ) * (if y ∣ a then (y : ℝ) else 0))

/-- The coprimality indicator as a Möbius sum over the divisors of the gcd. -/
lemma coprime_indicator (h q : ℕ) :
    (if Nat.Coprime h q then (1 : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd h q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  have key := congrArg (Int.cast : ℤ → ℂ) (sum_moebius_divisors (Nat.gcd h q))
  rw [Int.cast_sum] at key
  rw [key]
  by_cases hc : Nat.Coprime h q
  · have hg : Nat.gcd h q = 1 := hc
    rw [if_pos hc, if_pos hg]
    simp
  · have hg : Nat.gcd h q ≠ 1 := hc
    rw [if_neg hc, if_neg hg]
    simp

/-- Orthogonality on the multiples of `d` below `d r`. -/
lemma sum_e_multiples (d r n : ℕ) (hd : 0 < d) (hr : 0 < r) :
    ∑ h ∈ (range (d * r)).filter (fun h => d ∣ h), e ((h : ℝ) * n / ((d * r : ℕ) : ℝ)) =
      if r ∣ n then (r : ℂ) else 0 := by
  have h1 : ∑ h ∈ (range (d * r)).filter (fun h => d ∣ h), e ((h : ℝ) * n / ((d * r : ℕ) : ℝ))
      = ∑ k ∈ range r, e (((n : ℤ) : ℝ) * k / r) := by
    refine Finset.sum_nbij' (fun h => h / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_range] at hh ⊢
      exact Nat.div_lt_of_lt_mul hh.1
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨Nat.mul_lt_mul_of_pos_left hk hd, dvd_mul_right d k⟩
    · intro h hh
      simp only [mem_filter, mem_range] at hh
      exact Nat.mul_div_cancel' hh.2
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro h hh
      simp only [mem_filter, mem_range] at hh
      obtain ⟨j, rfl⟩ := hh.2
      rw [Nat.mul_div_cancel_left j hd]
      congr 1
      have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      push_cast
      field_simp
  rw [h1, Goldbach.Fourier.sum_e_range r hr (n : ℤ)]
  simp [Int.natCast_dvd_natCast]

/-- Kluyver's formula: `∑*_{h mod q} e(hn/q) = c_q(n)`. -/
theorem kluyver_formula (q n : ℕ) (hq : 0 < q) :
    ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), e ((h : ℝ) * n / q) =
      ((ram q n : ℝ) : ℂ) := by
  have step1 : ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), e ((h : ℝ) * n / q)
      = ∑ h ∈ range q, ∑ d ∈ (Nat.gcd h q).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e ((h : ℝ) * n / q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_mul, ← coprime_indicator]
    split_ifs <;> simp
  have step2 : ∑ h ∈ range q, ∑ d ∈ (Nat.gcd h q).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e ((h : ℝ) * n / q)
      = ∑ d ∈ q.divisors, ∑ h ∈ (range q).filter (fun h => d ∣ h),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e ((h : ℝ) * n / q) := by
    refine Finset.sum_comm' ?_
    intro h d
    simp only [mem_range, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hh, ⟨hd1, hd2⟩, _⟩
      exact ⟨⟨hh, hd1⟩, hd2, hq.ne'⟩
    · rintro ⟨⟨hh, hd1⟩, hd2, _⟩
      refine ⟨hh, ⟨hd1, hd2⟩, ?_⟩
      exact (Nat.gcd_pos_of_pos_right h hq).ne'
  rw [step1, step2, ram_eq_sum_divisors]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hr0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hsum := sum_e_multiples d (q / d) n hd0 hr0
  rw [hmul] at hsum
  rw [← Finset.mul_sum, hsum]
  split_ifs <;> simp

end Ram
end Digits

end Goldbach
