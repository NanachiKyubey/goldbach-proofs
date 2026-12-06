import GoldbachBridge.Transfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

/-- Signed short-divisor piece of the marked cofactor's prime-detector expansion. -/
noncomputable def markedShort (W U k : ℕ) : ℝ :=
  if k.Coprime W then
    -(∑ d ∈ k.divisors.filter (· ≤ U), (moebius d : ℝ)*Real.log d)/Real.log k else 0

noncomputable def markedLong (W U k : ℕ) : ℝ :=
  if k.Coprime W then
    -(∑ d ∈ k.divisors.filter (U < ·), (moebius d : ℝ)*Real.log d)/Real.log k else 0

theorem marked_mobius_split (W U k : ℕ) : markedShort W U k + markedLong W U k =
    if k.Coprime W then vonMangoldt k / Real.log k else 0 := by
  unfold markedShort markedLong
  by_cases h : k.Coprime W
  · simp only [if_pos h]
    rw [← add_div, ← neg_add]
    have he := Finset.sum_filter_add_sum_filter_not k.divisors (fun d => d ≤ U)
      (fun d => (moebius d : ℝ)*Real.log d)
    simp only [not_le] at he
    rw [he]
    have hm := sum_moebius_mul_log_eq (n := k)
    simp only [log_apply] at hm
    rw [hm, neg_neg]
  · simp only [if_neg h, add_zero]

theorem marked_mobius_on_prime {W U p : ℕ} (hp : p.Prime) (h : p.Coprime W) :
    markedShort W U p + markedLong W U p = 1 := by
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [marked_mobius_split, if_pos h, vonMangoldt_apply_prime hp, div_self hl.ne']

theorem marked_mobius_on_prime_power {W U p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (h : (p^j).Coprime W) : markedShort W U (p^j) + markedLong W U (p^j) = 1/(j : ℝ) := by
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [marked_mobius_split, if_pos h, vonMangoldt_apply_pow hj.ne', vonMangoldt_apply_prime hp,
      Nat.cast_pow, Real.log_pow]
  field_simp [hl.ne']

noncomputable def shortDensity (N W U r : ℕ) : ℝ :=
  let row := (central N).filter (r ∣ ·)
  (∑ n ∈ row, markedShort W U (n/r)) / row.card

noncomputable def shortCentered (N W U : ℕ) (b : TransferRanges) (n : ℕ) : ℝ :=
  ∑ r ∈ n.primeFactors, if markedIn b r ∧ ¬r ∣ N then
    markedShort W U (n/r) - shortDensity N W U r * ((W : ℝ)/W.totient) *
      (if (n/r).Coprime W then 1 else 0) else 0

noncomputable def shortTransfer (N U : ℕ) (c : Cuts) (b : TransferRanges) : ℝ :=
  reflected N (shortCentered N c.W U b) (transferProbe c b)

/-- Exponent slack in the direct CRT estimate near the upper 2/3 endpoint. -/
theorem marked_short_exponents :
    (25/100 : ℝ) + 8/100 + 664/1000 = 994/1000 ∧
    (333/1000 : ℝ) + 2/1000 + 664/1000 = 999/1000 ∧
    (1/3 : ℝ) < 3335/10000 ∧ (334/1000 : ℝ) < 1-664/1000 ∧
    (1 : ℝ)-663/1000 < 1/2 := by norm_num

end GoldbachBridge.RoughReflection
