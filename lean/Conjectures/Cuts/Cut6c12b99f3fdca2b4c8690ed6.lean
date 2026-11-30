import Mathlib

-- The cube-root switching decomposition and the parent sieve weights are discussed at
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6432
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5481
-- Here Liouville detects even multiplicity throughout the full sixth-root sieve.
-- Only complements with four prime factors can survive beside the desired semiprimes.

-- child 1 en: Lower-bound the total sixth-root-rough central complement population by 277/100 of the singular-series scale for every sufficiently large even target.
-- child 1 zh: 对每个充分大偶数，中央窗内素数的六次根粗糙余项总数至少为奇异级数归一化尺度的 277/100。
-- child 2 en: On those sifted central primes, lower-bound the sum of the Liouville function of the reflected argument by minus 1/100 of the singular-series scale.
-- child 2 zh: 在同一中央窗的筛后素数上，余项的刘维尔函数之和至少为奇异级数归一化尺度的负 1/100。
-- child 3 en: Among the sifted central primes, bound the population with exactly four prime factors in the complement, counted with multiplicity, by 3/10 of the singular-series scale.
-- child 3 zh: 在同一中央窗的筛后素数中，余项恰有四个素因子（按重数计）的数目至多为奇异级数归一化尺度的 3/10。

theorem Conjectures.Cuts.Cut6c12b99f3fdca2b4c8690ed6
    (hmass : let B := fun n : ℕ =>
        ((∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else (1 : ℝ)) *
          ∏ q ∈ n.primeFactors with 2 < q, ((q : ℝ)-1) / ((q : ℝ)-2)) *
          (n : ℝ) / Real.log (n : ℝ)^2
      let S := fun n : ℕ => (Finset.range (n+1)).filter fun p =>
        p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ n < (n-p).minFac^6
      ∃ M : ℕ, ∀ n ≥ M, Even n → (277/100 : ℝ) * B n ≤ ((S n).card : ℝ))
    (hsign : let B := fun n : ℕ =>
        ((∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else (1 : ℝ)) *
          ∏ q ∈ n.primeFactors with 2 < q, ((q : ℝ)-1) / ((q : ℝ)-2)) *
          (n : ℝ) / Real.log (n : ℝ)^2
      let S := fun n : ℕ => (Finset.range (n+1)).filter fun p =>
        p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ n < (n-p).minFac^6
      ∃ M : ℕ, ∀ n ≥ M, Even n →
        (-1/100 : ℝ) * B n ≤ ∑ p ∈ S n, (ArithmeticFunction.liouville (n-p) : ℝ))
    (hfour : let B := fun n : ℕ =>
        ((∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else (1 : ℝ)) *
          ∏ q ∈ n.primeFactors with 2 < q, ((q : ℝ)-1) / ((q : ℝ)-2)) *
          (n : ℝ) / Real.log (n : ℝ)^2
      let S := fun n : ℕ => (Finset.range (n+1)).filter fun p =>
        p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ n < (n-p).minFac^6
      ∃ M : ℕ, ∀ n ≥ M, Even n →
        (((S n).filter fun p => (n-p).primeFactorsList.length = 4).card : ℝ) ≤
          (3/10 : ℝ) * B n) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (27 / 25 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5).minFac ∧ Nat.Prime ((x2 - x5) / (x2 - x5).minFac) ∧ x2 < (x2 - x5).minFac ^ (6 : ℕ)}.card : ℝ)) := by
  classical
  have sixthRoughFactorCount {m k : ℕ} (hm : 2 ≤ m) (hsmall : m < m.minFac ^ k) :
      m.primeFactorsList.length < k := by
    have lower (s : List ℕ) (hs : ∀ q ∈ s, m.minFac ≤ q) : m.minFac ^ s.length ≤ s.prod := by
      induction s with
      | nil => simp
      | cons a rest ih =>
        have htail := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        simpa [pow_succ', List.prod_cons] using Nat.mul_le_mul (hs a (by simp)) htail
    have h := lower m.primeFactorsList (fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq))
    rw [Nat.prod_primeFactorsList (by omega)] at h
    by_contra! hbad
    have hh := Nat.pow_le_pow_right (Nat.minFac_pos m) hbad
    omega

  have sixthRoughPrimePair {m : ℕ} (hm : 2 ≤ m) (hlen : m.primeFactorsList.length = 2) :
      m.minFac.Prime ∧ (m / m.minFac).Prime := by
    have hsplit := Nat.primeFactorsList_add_two (m-2)
    rw [show m-2+2 = m by omega] at hsplit
    obtain ⟨a, b, hl⟩ := List.length_eq_two.mp hlen
    rw [hl] at hsplit
    have hb := (List.cons.inj hsplit).2.symm
    have hbP : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hb]; simp)
    have hquot : m / m.minFac ≠ 0 := by
      intro hz
      simp [hz] at hb
    have hprod := Nat.prod_primeFactorsList hquot
    rw [hb, List.prod_singleton] at hprod
    exact ⟨Nat.minFac_prime (by omega), hprod ▸ hbP⟩
  let B := fun n : ℕ =>
    ((∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else (1 : ℝ)) *
      ∏ q ∈ n.primeFactors with 2 < q, ((q : ℝ)-1) / ((q : ℝ)-2)) *
      (n : ℝ) / Real.log (n : ℝ)^2
  let S := fun n : ℕ => (Finset.range (n+1)).filter fun p =>
    p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ n < (n-p).minFac^6
  obtain ⟨A, ha⟩ := hmass
  obtain ⟨C, hc⟩ := hsign
  obtain ⟨D, hd⟩ := hfour
  refine ⟨max 8 (max A (max C D)), ?_⟩
  intro n hn he
  have lim8 : 8 ≤ n := by omega
  have boundR := ha n (by omega) he
  have boundL := hc n (by omega) he
  have boundQ := hd n (by omega) he
  let s := S n
  let k := fun p : ℕ => (n-p).primeFactorsList.length
  let target := (Finset.range (n+1)).filter fun p =>
    p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ (n-p).minFac.Prime ∧
      ((n-p)/(n-p).minFac).Prime ∧ n < (n-p).minFac^6
  change (277/100 : ℝ) * B n ≤ (s.card : ℝ) at boundR
  change (-1/100 : ℝ) * B n ≤ ∑ p ∈ s, (ArithmeticFunction.liouville (n-p) : ℝ) at boundL
  change ((s.filter fun p => k p = 4).card : ℝ) ≤ (3/10 : ℝ) * B n at boundQ
  change (27/25 : ℝ) * B n ≤ (target.card : ℝ)
  have localInfo (p : ℕ) (hp : p ∈ s) : 1 ≤ k p ∧ k p ≤ 5 ∧
      (k p = 2 → p ∈ target) := by
    obtain ⟨hr, hprime, hlo, hhi, hrough⟩ := Finset.mem_filter.mp hp
    have hm : 2 ≤ n-p := by omega
    have hpositive : 1 ≤ k p := by
      by_contra! h
      have hz : ArithmeticFunction.cardFactors (n-p) = 0 := by change k p = 0; omega
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h0 | h1 <;> omega
    have hmax := sixthRoughFactorCount hm ((Nat.sub_le n p).trans_lt hrough)
    have hfive : k p ≤ 5 := by
      change (n-p).primeFactorsList.length ≤ 5
      omega
    exact ⟨hpositive, hfive, fun h2 => by
      obtain ⟨hf, hg⟩ := sixthRoughPrimePair hm h2
      exact Finset.mem_filter.mpr ⟨hr, hprime, hlo, hhi, hf, hg, hrough⟩⟩
  have parity (p : ℕ) (hp : p ∈ s) :
      1 + (ArithmeticFunction.liouville (n-p) : ℝ) =
        2 * (if k p = 2 then (1 : ℝ) else 0) +
        2 * (if k p = 4 then (1 : ℝ) else 0) := by
    obtain ⟨_, _, _, hhi, _⟩ := Finset.mem_filter.mp hp
    have hne : n-p ≠ 0 := by omega
    rw [ArithmeticFunction.liouville_apply hne]
    change 1 + (((-1 : ℤ) ^ k p : ℤ) : ℝ) = _
    obtain ⟨h1, h5, _⟩ := localInfo p hp
    rcases (show k p = 1 ∨ k p = 2 ∨ k p = 3 ∨ k p = 4 ∨ k p = 5 by omega)
      with h | h | h | h | h <;> norm_num [h]
  have paritySum := Finset.sum_congr rfl parity
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_boole] at paritySum
  have contained : s.filter (fun p => k p = 2) ⊆ target := by
    intro p hp
    obtain ⟨hs, h2⟩ := Finset.mem_filter.mp hp
    exact (localInfo p hs).2.2 h2
  have hcard : ((s.filter fun p => k p = 2).card : ℝ) ≤ (target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card contained
  linarith only [boundR, boundL, boundQ, paritySum, hcard]
