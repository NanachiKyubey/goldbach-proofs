import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachBridge

open scoped BigOperators
open Finset

noncomputable def primeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

noncomputable def muReal (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)

noncomputable def pairCoefficient (d k : ℕ) : ℝ :=
  muReal d * (muReal k) ^ 2 - (muReal d) ^ 2 * muReal k

/-- Statement of the integer pairing identity. -/
def PairedPrimeIdentity : Prop :=
  ∀ m : ℕ, 1 < m →
    2 * primeWeight m =
      ∑ d ∈ m.divisors.filter (fun d => d < m / d ∧ Nat.Coprime d (m / d)),
        pairCoefficient d (m / d) * Real.log (((m / d : ℕ) : ℝ) / (d : ℝ))

private lemma divisor_fold {m : ℕ} (F : ℕ → ℝ)
    (hdiag : ∀ d ∈ m.divisors, d = m / d → F d = 0) :
    (∑ d ∈ m.divisors, if d < m / d then F d + F (m / d) else 0) =
      ∑ d ∈ m.divisors, F d := by
  let small (d : ℕ) : ℝ := if d < m / d then F d else 0
  let other (d : ℕ) : ℝ := if d < m / d then F (m / d) else 0
  calc
    _ = (∑ d ∈ m.divisors, small d) + ∑ d ∈ m.divisors, other d := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      by_cases h : d < m / d <;> simp [small, other, h]
    _ = (∑ d ∈ m.divisors, small d) + ∑ d ∈ m.divisors, other (m / d) := by
      rw [Nat.sum_div_divisors]
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      obtain ⟨hdvd, hm⟩ := Nat.mem_divisors.mp hd
      simp only [small, other, Nat.div_div_self hdvd hm]
      rcases lt_trichotomy d (m / d) with h | h | h
      · simp [h, not_lt_of_ge h.le]
      · simp [hdiag d hd h, h.le.not_gt, h.ge.not_gt]
      · simp [h, not_lt_of_ge h.le]

private lemma mu_sum_zero {m : ℕ} (hm : 1 < m) : ∑ d ∈ m.divisors, muReal d = 0 := by
  have hi : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [hm.ne']
  change (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 0
  exact_mod_cast hi

private lemma muReal_square {n : ℕ} (hn : Squarefree n) : muReal n ^ 2 = 1 := by
  unfold muReal
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn

private lemma muReal_vanish {n : ℕ} (hn : ¬Squarefree n) : muReal n = 0 := by
  simp [muReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

private lemma primeWeight_sqfree {m : ℕ} (hm : Squarefree m) :
    primeWeight m = ArithmeticFunction.vonMangoldt m := by
  by_cases hp : m.Prime
  · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have hpp : ¬ IsPrimePow m := fun hh =>
      hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hm, hh⟩)
    simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

/-- Paired complementary divisors detect primes, with no contribution from
proper prime powers, even at square products. -/
theorem pairedPrimeIdentity : PairedPrimeIdentity := by
  intro m hm
  by_cases hsf : Squarefree m
  · let F (d : ℕ) : ℝ := muReal d * (Real.log ((m / d : ℕ) : ℝ) - Real.log (d : ℝ))
    have hm0 : m ≠ 0 := by omega
    have hsum : (∑ d ∈ m.divisors, F d) = 2 * primeWeight m := by
      have hh (d : ℕ) (hd : d ∈ m.divisors) :
          Real.log ((m / d : ℕ) : ℝ) = Real.log (m : ℝ) - Real.log (d : ℝ) := by
        have hdiv := (Nat.mem_divisors.mp hd).1
        have hdpos := Nat.pos_of_mem_divisors hd
        have hkpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hdpos
        have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdiv
        have hl := Real.log_mul (Nat.cast_ne_zero.mpr hdpos.ne' : (d : ℝ) ≠ 0)
          (Nat.cast_ne_zero.mpr hkpos.ne' : ((m / d : ℕ) : ℝ) ≠ 0)
        rw [hmul] at hl
        linarith
      have hlog : (∑ d ∈ m.divisors, muReal d * Real.log (d : ℝ)) =
          - ArithmeticFunction.vonMangoldt m := ArithmeticFunction.sum_moebius_mul_log_eq
      calc
        _ = ∑ d ∈ m.divisors,
              (muReal d * Real.log (m : ℝ) - 2 * (muReal d * Real.log (d : ℝ))) := by
          refine sum_congr rfl fun d hd => ?_
          dsimp [F]
          rw [hh d hd]
          ring
        _ = _ := by
          rw [sum_sub_distrib, ← sum_mul, ← mul_sum, mu_sum_zero hm, hlog,
            primeWeight_sqfree hsf]
          ring
    have hfold := divisor_fold (m := m) F (by intro d hd he; simp [F, ← he])
    rw [← hsum, ← hfold, sum_filter]
    apply sum_congr rfl
    intro d hd
    obtain ⟨hdiv, _⟩ := Nat.mem_divisors.mp hd
    have hparts := Nat.squarefree_mul_iff.mp (show Squarefree (d * (m / d)) by
      simpa only [Nat.mul_div_cancel' hdiv] using hsf)
    have hdpos := Nat.pos_of_mem_divisors hd
    have hkpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hdpos
    by_cases hlt : d < m / d
    · have hboth : d < m / d ∧ Nat.Coprime d (m / d) := ⟨hlt, hparts.1⟩
      rw [if_pos hlt, if_pos hboth]
      simp only [F, pairCoefficient,
        muReal_square hparts.2.1, muReal_square hparts.2.2, Nat.div_div_self hdiv hm0,
        Real.log_div (Nat.cast_ne_zero.mpr hkpos.ne') (Nat.cast_ne_zero.mpr hdpos.ne')]
      ring
    · simp [hlt]
  · have hp : ¬m.Prime := fun h => hsf h.squarefree
    rw [primeWeight, if_neg hp, mul_zero, eq_comm]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdmem, _, hcop⟩ := mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp hdmem).1
    by_cases hs : Squarefree d
    · have hns : ¬Squarefree (m / d) := by
        intro hk
        apply hsf
        simpa only [Nat.mul_div_cancel' hdiv] using
          (Nat.squarefree_mul_iff.mpr ⟨hcop, hs, hk⟩)
      simp [pairCoefficient, muReal_vanish hns]
    · simp [pairCoefficient, muReal_vanish hs]

/-- Short Möbius transform for an arbitrary cutoff on divisors. -/
noncomputable def shortDivisorSum (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ m.divisors, muReal d * (Real.log (m : ℝ) / 2 - Real.log (d : ℝ)) * (1 - w d)

/-- The corresponding long complementary-divisor sum, with each pair marked
by its smaller factor. -/
noncomputable def longPairSum (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d ∈ m.divisors.filter (fun d => d < m / d ∧ d.Coprime (m / d)),
    (pairCoefficient d (m / d) * Real.log (((m / d : ℕ) : ℝ) / (d : ℝ))) * w d

noncomputable def compositeMu (m : ℕ) : ℝ := if m.Prime then 0 else muReal m

private lemma muReal_cube (d : ℕ) : muReal d ^ 3 = muReal d := by
  by_cases hd : Squarefree d
  · rw [pow_succ, muReal_square hd, one_mul]
  · simp [muReal_vanish hd]

private lemma cutoff_pair_coefficient {d k : ℕ} (hc : d.Coprime k) :
    pairCoefficient d k = (muReal (d*k)^2 - muReal (d*k)) * muReal d := by
  have hmul : muReal (d*k) = muReal d * muReal k := by
    simp [muReal, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
  rw [hmul, pairCoefficient]
  linear_combination -(muReal k)^2 * muReal_cube d

private lemma cutoff_split {m : ℕ} (hm : 1 < m) (w : ℕ → ℝ)
    (hlarge : ∀ d ∈ m.divisors, m/d ≤ d → w d = 1) :
    primeWeight m = (muReal m ^ 2 - muReal m) * shortDivisorSum m w + longPairSum m w := by
  classical
  let pairs := m.divisors.filter (fun d => d < m/d ∧ d.Coprime (m/d))
  let term (d : ℕ) := pairCoefficient d (m/d) * Real.log (((m/d : ℕ) : ℝ) / (d : ℝ))
  have hs : (muReal m ^ 2 - muReal m) * shortDivisorSum m w =
      (1/2 : ℝ) * ∑ d ∈ pairs, term d * (1 - w d) := by
    dsimp only [shortDivisorSum, pairs, term]
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_mem_divisors hd
    have hkpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    by_cases hlt : d < m/d
    · by_cases hc : d.Coprime (m/d)
      · rw [if_pos ⟨hlt,hc⟩, cutoff_pair_coefficient hc, Nat.mul_div_cancel' hdvd,
          Real.log_div (Nat.cast_ne_zero.mpr hkpos.ne') (Nat.cast_ne_zero.mpr hdpos.ne')]
        have hlog := Real.log_mul (Nat.cast_ne_zero.mpr hdpos.ne' : (d : ℝ) ≠ 0)
          (Nat.cast_ne_zero.mpr hkpos.ne' : ((m/d : ℕ) : ℝ) ≠ 0)
        have hprod : (d : ℝ) * ((m/d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
        rw [hprod] at hlog
        rw [hlog]
        ring
      · have hns : ¬Squarefree m := by
          intro h
          apply hc
          exact (Nat.squarefree_mul_iff.mp (show Squarefree (d*(m/d)) by
            simpa only [Nat.mul_div_cancel' hdvd] using h)).1
        simp [hc, muReal_vanish hns]
    · simp [hlt, hlarge d hd (by omega)]
  have hsum : (∑ d ∈ pairs, term d * (1 - w d)) + (∑ d ∈ pairs, term d * w d) =
      ∑ d ∈ pairs, term d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hall : 2 * primeWeight m = ∑ d ∈ pairs, term d := pairedPrimeIdentity m hm
  rw [hs]
  change primeWeight m = (1/2 : ℝ) * _ + (1/2 : ℝ) * ∑ d ∈ pairs, term d * w d
  linarith only [hsum, hall]

/-- Exact decomposition after removing prime inputs from the composite
Möbius branch. It applies to every smooth or sharp cutoff that vanishes at
one and equals one on the larger complementary factors. -/
theorem smoothPrimeDecomposition {m : ℕ} (hm : 1 < m) (w : ℕ → ℝ) (h₁ : w 1 = 0)
    (hlarge : ∀ d ∈ m.divisors, m/d ≤ d → w d = 1) :
    primeWeight m = 2 * (muReal m ^ 2 * shortDivisorSum m w -
      compositeMu m * shortDivisorSum m w + longPairSum m w) := by
  have h := cutoff_split hm w hlarge
  by_cases hp : m.Prime
  · have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne_zero⟩
    have hw := hlarge m hmem (Nat.div_le_self m m)
    have hshort : shortDivisorSum m w = Real.log (m : ℝ)/2 := by
      simp [shortDivisorSum, hp.divisors, h₁, hw, hp.ne_one.symm, muReal]
    have hmu : muReal m = -1 := by simp [muReal, ArithmeticFunction.moebius_apply_prime hp]
    simp only [compositeMu, if_pos hp, primeWeight, hshort, hmu] at *
    linarith
  · simp only [compositeMu, if_neg hp, primeWeight] at *
    linarith only [show 0 = muReal m ^ 2 * shortDivisorSum m w -
      muReal m * shortDivisorSum m w + longPairSum m w by simpa [sub_mul] using h]

/-- On a composite the long sum is determined by the short transform,
allowing the entire divisor group to be treated before taking absolute values. -/
theorem longPairSum_on_squarefree_composite {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hp : ¬m.Prime) (w : ℕ → ℝ) (hlarge : ∀ d ∈ m.divisors, m/d ≤ d → w d = 1) :
    longPairSum m w = -(1 - muReal m) * shortDivisorSum m w := by
  have h := cutoff_split hm w hlarge
  rw [primeWeight, if_neg hp, muReal_square hs] at h
  linarith only [h]

/-- Regroup the short and long sums so the remaining short branch has
only even-parity squarefree products. For cutoffs vanishing at one the
nonzero long branch is supported on odd-parity squarefree composites. -/
theorem disjointPrimeDecomposition {m : ℕ} (hm : 1 < m) (w : ℕ → ℝ)
    (hlarge : ∀ d ∈ m.divisors, m/d ≤ d → w d = 1) :
    primeWeight m = 2 * (muReal m^2 * shortDivisorSum m w -
      (if muReal m = 1 then shortDivisorSum m w else 0)) + longPairSum m w := by
  have h := cutoff_split hm w hlarge
  by_cases hs : Squarefree m
  · have hsquare := muReal_square hs
    rcases sq_eq_one_iff.mp hsquare with hpos | hneg
    · simpa [hpos] using h
    · norm_num [hneg] at h ⊢
      exact h
  · simpa [muReal_vanish hs] using h

theorem longPairSum_odd_composite {m : ℕ} (hm : 1 < m) (w : ℕ → ℝ) (h₁ : w 1 = 0)
    (hlarge : ∀ d ∈ m.divisors, m/d ≤ d → w d = 1) (hne : longPairSum m w ≠ 0) :
    Squarefree m ∧ ¬m.Prime ∧ muReal m = -1 := by
  have h := cutoff_split hm w hlarge
  by_cases hp : m.Prime
  · have hw := hlarge m (Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne_zero⟩) (Nat.div_le_self m m)
    have hs : shortDivisorSum m w = Real.log (m : ℝ)/2 := by
      simp [shortDivisorSum, hp.divisors, h₁, hw, hp.ne_one.symm, muReal]
    have hmu : muReal m = -1 := by simp [muReal, ArithmeticFunction.moebius_apply_prime hp]
    simp only [primeWeight, if_pos hp, hmu, hs] at h
    exact (hne (by linarith)).elim
  · rw [primeWeight, if_neg hp] at h
    by_cases hsf : Squarefree m
    · refine ⟨hsf,hp,?_⟩
      rcases sq_eq_one_iff.mp (muReal_square hsf) with he | ho
      · simp [he] at h
        exact (hne h.symm).elim
      · exact ho
    · simp [muReal_vanish hsf] at h
      exact (hne h.symm).elim

/-- The signed parity probe controls the discrepancy of the positive-parity transform
from half the ordinary squarefree transform, for every single integer. -/
theorem twice_even_short (m : ℕ) (v : ℕ → ℝ) :
    2 * (if muReal m = 1 then shortDivisorSum m v else 0) =
      muReal m ^ 2 * shortDivisorSum m v + muReal m * shortDivisorSum m v := by
  by_cases hs : Squarefree m
  · rcases sq_eq_one_iff.mp (muReal_square hs) with he | ho
    · simp [he]; ring
    · norm_num [ho]
  · simp [muReal_vanish hs]

/-- On a factorization m=d*k, multiplying the divisor sign by the product sign
leaves a single Möbius weight along the complementary factor. -/
theorem signed_mobius_factor (d k : ℕ) :
    muReal (d*k) * muReal d = if d.Coprime k then muReal d ^ 2 * muReal k else 0 := by
  by_cases hc : d.Coprime k
  · rw [if_pos hc]
    have hm : muReal (d*k) = muReal d * muReal k := by
      simp [muReal, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    rw [hm]
    ring
  · have hn : ¬Squarefree (d*k) := fun hs => hc (Nat.squarefree_mul_iff.mp hs).1
    simp [hc, muReal_vanish hn]

/-- The complete short transform, with its product sign, as coprime rows. -/
theorem signed_short_rows (m : ℕ) (v : ℕ → ℝ) :
    muReal m * shortDivisorSum m v =
      ∑ d ∈ m.divisors.filter (fun d => d.Coprime (m/d)),
        (muReal d ^ 2 * muReal (m/d)) * (Real.log (m : ℝ)/2 - Real.log (d : ℝ)) * (1-v d) := by
  rw [shortDivisorSum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hprod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hsign := signed_mobius_factor d (m/d)
  rw [hprod] at hsign
  rw [← mul_assoc, ← mul_assoc, hsign]
  split <;> simp

end GoldbachBridge
