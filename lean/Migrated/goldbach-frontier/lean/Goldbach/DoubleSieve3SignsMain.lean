import Goldbach.DoubleSieve3SignsWeight

/-! # Double sieve 3, module M2s: `ds3_signs_minus` and `ds3_signs_plus` -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds3Signs

open SieveRangeMean (phi_eq_one_iff)

/-- With a deduction (`T(n) ≥ 1`) the table part `1 + A/10⁸` is dominated: `|1 + A/10⁸| ≤ 636 < 1024`. -/
lemma deduction_dominates {τ : DSTable} (hτ : ds3TableOK τ) {n : ℕ}
    (hk : n.primeFactors.card ≤ 7) {X : ℕ} (plus : Bool)
    (hT : ¬ (rootCount X n = 0 ∧ squareCount n = 0)) :
    (plus = false → 1 + ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) / 100000000 +
        sgn plus * (1024 * (rootCount X n : ℝ) + 1024 * (squareCount n : ℝ)) < 0) ∧
    (plus = true → 0 < 1 + ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) / 100000000 +
        sgn plus * (1024 * (rootCount X n : ℝ) + 1024 * (squareCount n : ℝ))) := by
  have hA := abs_le.mp (A_abs_le hτ hk)
  have hpos : (1 : ℝ) ≤ rootCount X n + squareCount n := by
    rcases not_and_or.mp hT with h | h
    · have : (1 : ℝ) ≤ rootCount X n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have : (0 : ℝ) ≤ squareCount n := Nat.cast_nonneg _
      linarith
    · have : (1 : ℝ) ≤ squareCount n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have : (0 : ℝ) ≤ rootCount X n := Nat.cast_nonneg _
      linarith
  constructor
  · rintro rfl
    simp only [sgn, Bool.false_eq_true, if_false]
    nlinarith
  · rintro rfl
    simp only [sgn, if_true]
    nlinarith

/-- The minorant is at most `R = R₂ + R₅`, or at most `0` where the certificate applies. -/
lemma minus_le_R {τ : DSTable} (hτ : ds3TableOK τ) (hsign : ds3SignMinus τ) {X n : ℕ}
    (hX : 16 ≤ X) (hnp : ¬ n.Prime) : ds3W τ false X n ≤ ds3R τ X n := by
  have hR0 := ds3R_nonneg τ X n
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  by_cases hn : n ∈ dsIv false X
  swap
  · rw [weight_outside hn]; exact hR0
  by_cases hrough : srPhi (sr2Z X ds3Theta) n = 1
  swap
  · rw [weight_nonrough hrough]; exact hR0
  have hn1 : 1 < n := iv_pos (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hnx := iv_le hn
  have hj := factor_count_le (by omega) hnx hrough
  have hk7 := omega_le_seven (by omega) (by omega) hnx hrough
  rw [weight_expand hX hn hrough]
  by_cases hT : rootCount X n = 0 ∧ squareCount n = 0
  · obtain ⟨hR, hS⟩ := hT
    have hk2 : 1 < n.primeFactors.card := by
      have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
      rcases Nat.lt_or_ge 1 n.primeFactors.card with h | h
      · exact h
      · obtain ⟨p, hp⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr hne))
        have := prime_power_root hn hp hnp hj
        omega
    have hvalid := validity hX hn1 hnx hrough hk2 hS
    have hpoly := poly_ge_minus τ hn1
    rw [hR, hS]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    by_cases hF : ds3Over (labels n)
    · obtain ⟨hlen, hall⟩ := hF
      have hcard : n.primeFactors.card = 2 ∨ n.primeFactors.card = 5 := by
        unfold labels at hlen
        rw [List.length_map, primeList_length] at hlen
        exact hlen
      have hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
        intro p hp
        have := hall (label n p) (List.mem_map.mpr ⟨p, mem_primeList.mpr hp, rfl⟩)
        exact this
      rcases hcard with h2 | h5
      · -- two primes: Lemma P1′ (the overshoot is paid by `R₂`)
        have h := two_prime_le hτ hX hn hrough h2 hsq
        simp only [Int.cast_add, Int.cast_ofNat] at h
        nlinarith
      · -- five primes: Lemma P1 (the overshoot is paid by `R₅`)
        have h := five_prime_le hτ hX hn hrough h5 hsq
        simp only [Int.cast_add, Int.cast_ofNat] at h
        nlinarith
    · have h0 := hsign _ hvalid hF
      have h1 : (((primeList n).sublists.map (elig τ n)).sum : ℤ) + 100000000 ≤ 0 :=
        hpoly.trans h0
      have h2 : ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) ≤ -100000000 := by
        have : ((primeList n).sublists.map (elig τ n)).sum ≤ -100000000 := by linarith
        exact_mod_cast this
      have : (1 : ℝ) + ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) / 100000000 ≤ 0 := by
        linarith
      calc Real.log (x X) * (1 + ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) / 100000000)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlog this
        _ ≤ ds3R τ X n := hR0
  · have h := (deduction_dominates hτ hk7 false hT).1 rfl
    calc _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlog h.le
      _ ≤ ds3R τ X n := hR0

/-- The majorant is nonnegative. -/
lemma plus_nonneg {τ : DSTable} (hτ : ds3TableOK τ) (hsign : ds3SignPlus τ) {X n : ℕ}
    (hX : 16 ≤ X) : 0 ≤ ds3W τ true X n := by
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  by_cases hn : n ∈ dsIv true X
  swap
  · rw [weight_outside hn]
  by_cases hrough : srPhi (sr2Z X ds3Theta) n = 1
  swap
  · rw [weight_nonrough hrough]
  by_cases hnp : n.Prime
  · rw [weight_prime hX hn hnp]; exact hlog
  have hn1 : 1 < n := iv_pos (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hnx := iv_le hn
  have hj := factor_count_le (by omega) hnx hrough
  have hk7 := omega_le_seven (by omega) (by omega) hnx hrough
  rw [weight_expand hX hn hrough]
  by_cases hT : rootCount X n = 0 ∧ squareCount n = 0
  · obtain ⟨hR, hS⟩ := hT
    have hk2 : 1 < n.primeFactors.card := by
      have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
      rcases Nat.lt_or_ge 1 n.primeFactors.card with h | h
      · exact h
      · obtain ⟨p, hp⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr hne))
        have := prime_power_root hn hp hnp hj
        omega
    have hvalid := validity hX hn1 hnx hrough hk2 hS
    have hpoly := poly_le_plus τ hn1
    have h0 := hsign _ hvalid
    have h1 : 0 ≤ ((primeList n).sublists.map (elig τ n)).sum + 100000000 := h0.trans hpoly
    have h2 : (-100000000 : ℝ) ≤ ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) := by
      have : -100000000 ≤ ((primeList n).sublists.map (elig τ n)).sum := by linarith
      exact_mod_cast this
    rw [hR, hS]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    apply mul_nonneg hlog
    linarith
  · have h := (deduction_dominates hτ hk7 true hT).2 rfl
    exact mul_nonneg hlog h.le

end Ds3Signs

open Ds3Signs

/-- Minorant: `log x` on primes, at most `R'` on every other integer. -/
theorem ds3_signs_minus_of : ds3_signs_minus := by
  intro τ hτ hsign
  refine ⟨16, by norm_num, fun X hX n => ?_⟩
  exact ⟨fun h => weight_outside h, weight_abs_le hτ false hX,
    fun hn hp => weight_prime hX hn hp, fun hnp => minus_le_R hτ hsign hX hnp,
    fun h => support_rough h⟩

/-- Majorant: `log x` on primes of `(X/2, X]`, nonnegative everywhere. -/
theorem ds3_signs_plus_of : ds3_signs_plus := by
  intro τ hτ hsign
  refine ⟨16, by norm_num, fun X hX n => ?_⟩
  have hb := weight_abs_le hτ true (X := X) (n := n) hX
  exact ⟨fun h => weight_outside h, plus_nonneg hτ hsign hX, (abs_le.mp hb).2,
    fun hn hp => weight_prime hX hn hp, fun h => support_rough h⟩

end
end Goldbach
