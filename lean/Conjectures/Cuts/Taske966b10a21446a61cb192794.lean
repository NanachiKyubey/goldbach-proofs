import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma struct_bad (x n p : ℕ) (hx : 1 ≤ x) (hn : n ∈ Finset.Ioc x (2 * x))
    (hp : p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p))
    (he : 2 ≤ (n ^ 2 + 1).factorization p) :
    n ^ 2 + 1 = 2 * p ^ 2 ∧ (n ^ 2 + 1).factorization p = 2 := by
  classical
  have hxlt : x < p := (Finset.mem_filter.mp hp).2
  have hmem : p ∈ (n ^ 2 + 1).primeFactors := (Finset.mem_filter.mp hp).1
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hmem).1
  have hn0 : n ^ 2 + 1 ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
  have hnm : n ≤ 2 * x := (Finset.mem_Ioc.mp hn).2
  have hnx : x < n := (Finset.mem_Ioc.mp hn).1
  have hp2 : p ^ 2 ∣ n ^ 2 + 1 := (Nat.Prime.pow_dvd_iff_le_factorization hprime hn0).mpr he
  obtain ⟨k, hk⟩ := hp2
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk
      omega
    · exact h
  have hk4 : k ≤ 4 := by
    by_contra h5
    have h5' : 5 ≤ k := by omega
    have hle : 5 * p ^ 2 ≤ n ^ 2 + 1 := by
      rw [hk]
      calc
        5 * p ^ 2 = p ^ 2 * 5 := by ring
        _ ≤ p ^ 2 * k := Nat.mul_le_mul_left _ h5'
    have hn2 : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have hp2ge : (x + 1) ^ 2 ≤ p ^ 2 := by nlinarith
    nlinarith
  interval_cases k
  · exfalso
    have h1 : n ^ 2 < p ^ 2 := by nlinarith
    have h2 : p ^ 2 < (n + 1) ^ 2 := by nlinarith
    have h3 : n < p := by nlinarith
    have h4 : p < n + 1 := by nlinarith
    omega
  · have hm : n ^ 2 + 1 = 2 * p ^ 2 := by nlinarith
    refine ⟨hm, ?_⟩
    have hpne : p ≠ 2 := by
      rintro rfl
      have : n ^ 2 = 7 := by nlinarith
      have hnle : n ≤ 2 := by nlinarith
      interval_cases n <;> simp at this
    have hfac : (2 * p ^ 2).factorization p = 2 := by
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (Nat.Prime.ne_zero hprime)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (by omega),
        Nat.factorization_pow_self hprime]
    simpa [hm] using hfac
  · exfalso
    set r := Nat.mod n 3
    have hr : r < 3 := Nat.mod_lt n (by decide)
    have hq : n = 3 * (n / 3) + r := (Nat.div_add_mod n 3).symm
    have h3 : n ^ 2 + 1 = 3 * p ^ 2 := by linarith
    interval_cases r
    · simp only [Nat.add_zero] at hq
      have hsq : (3 * (n / 3)) ^ 2 + 1 = 3 * p ^ 2 := by rw [← hq]; exact h3
      have hexp : (3 * (n / 3)) ^ 2 + 1 = 3 * (3 * (n / 3) ^ 2) + 1 := by ring
      omega
    · have hsq : (3 * (n / 3) + 1) ^ 2 + 1 = 3 * p ^ 2 := by rw [← hq]; exact h3
      have hexp : (3 * (n / 3) + 1) ^ 2 + 1 = 3 * (3 * (n / 3) ^ 2 + 2 * (n / 3)) + 2 := by ring
      omega
    · have hsq : (3 * (n / 3) + 2) ^ 2 + 1 = 3 * p ^ 2 := by rw [← hq]; exact h3
      have hexp : (3 * (n / 3) + 2) ^ 2 + 1 = 3 * (3 * (n / 3) ^ 2 + 4 * (n / 3) + 1) + 2 := by ring
      omega
  · exfalso
    set r := Nat.mod n 2
    have hr : r < 2 := Nat.mod_lt n (by decide)
    have hq : n = 2 * (n / 2) + r := (Nat.div_add_mod n 2).symm
    have h4 : n ^ 2 + 1 = 4 * p ^ 2 := by linarith
    interval_cases r
    · simp only [Nat.add_zero] at hq
      have hsq : (2 * (n / 2)) ^ 2 + 1 = 4 * p ^ 2 := by rw [← hq]; exact h4
      have hexp : (2 * (n / 2)) ^ 2 + 1 = 4 * ((n / 2) ^ 2) + 1 := by ring
      omega
    · have hsq : (2 * (n / 2) + 1) ^ 2 + 1 = 4 * p ^ 2 := by rw [← hq]; exact h4
      have hexp : (2 * (n / 2) + 1) ^ 2 + 1 = 4 * ((n / 2) ^ 2 + (n / 2)) + 2 := by ring
      omega

private lemma pell_gap (n m p q : ℕ) (hn1 : 1 ≤ n) (hnm : n < m) (hmn : m ≤ 2 * n)
    (h1 : n ^ 2 + 1 = 2 * p ^ 2) (h2 : m ^ 2 + 1 = 2 * q ^ 2) : False := by
  have hnm' : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  have hmn' : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set A : ℤ := (n : ℤ) * (m : ℤ) - 2 * ((p : ℤ) * (q : ℤ)) with hA
  set B : ℤ := (n : ℤ) * (q : ℤ) - (m : ℤ) * (p : ℤ) with hB
  have hc1 : 2 * (p : ℤ) ^ 2 = (n : ℤ) ^ 2 + 1 := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) h1
    push_cast at h
    linarith
  have hc2 : 2 * (q : ℤ) ^ 2 = (m : ℤ) ^ 2 + 1 := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) h2
    push_cast at h
    linarith
  have hPell : A ^ 2 - 2 * B ^ 2 = 1 := by
    rw [hA, hB]
    linear_combination (1 : ℤ) * hc1 + (1 : ℤ) * hc2 + (2 * (p : ℤ) ^ 2 - (n : ℤ) ^ 2 - 1) * hc2
  have hBne : B ≠ 0 := by
    intro hBz
    have heq : (n : ℤ) * (q : ℤ) = (m : ℤ) * (p : ℤ) := by rw [hB] at hBz; linarith
    have hsq : (n : ℤ) ^ 2 * (q : ℤ) ^ 2 = (m : ℤ) ^ 2 * (p : ℤ) ^ 2 := by
      calc
        (n : ℤ) ^ 2 * (q : ℤ) ^ 2 = ((n : ℤ) * (q : ℤ)) ^ 2 := by ring
        _ = ((m : ℤ) * (p : ℤ)) ^ 2 := by rw [heq]
        _ = (m : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
    have e1 : 2 * (m : ℤ) ^ 2 * (p : ℤ) ^ 2 = (m : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 1) := by nlinarith [hc1]
    have e2 : 2 * (n : ℤ) ^ 2 * (q : ℤ) ^ 2 = (n : ℤ) ^ 2 * ((m : ℤ) ^ 2 + 1) := by nlinarith [hc2]
    have e3 : 2 * ((n : ℤ) ^ 2 * (q : ℤ) ^ 2) = 2 * ((m : ℤ) ^ 2 * (p : ℤ) ^ 2) := by rw [hsq]
    have hnmz : (n : ℤ) < (m : ℤ) := by exact_mod_cast hnm
    have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith [e1, e2, e3, hnmz, hnz]
  have hlt2 : (A : ℝ) ^ 2 < 4 := by
    have f1 : 2 * (p : ℝ) ^ 2 = (n : ℝ) ^ 2 + 1 := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) h1
      push_cast at h
      linarith
    have f2 : 2 * (q : ℝ) ^ 2 = (m : ℝ) ^ 2 + 1 := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) h2
      push_cast at h
      linarith
    have hprod : (2 * (p : ℝ) * (q : ℝ) - (n : ℝ) * (m : ℝ)) *
        (2 * (p : ℝ) * (q : ℝ) + (n : ℝ) * (m : ℝ)) = (n : ℝ) ^ 2 + (m : ℝ) ^ 2 + 1 := by
      linear_combination (2 * (q : ℝ) ^ 2) * f1 + ((n : ℝ) ^ 2 + 1) * f2
    have hnp : (0 : ℝ) < (n : ℝ) := by linarith
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    have h1' : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
    have h2pq : (n : ℝ) * (m : ℝ) < 2 * (p : ℝ) * (q : ℝ) := by
      have hsq : ((n : ℝ) * (m : ℝ)) ^ 2 < (2 * (p : ℝ) * (q : ℝ)) ^ 2 := by nlinarith [hprod]
      have habs : |(n : ℝ) * (m : ℝ)| < |2 * (p : ℝ) * (q : ℝ)| := sq_lt_sq.mp hsq
      rwa [abs_of_pos h1', abs_of_nonneg (by positivity)] at habs
    have hpos : (0 : ℝ) < 2 * (p : ℝ) * (q : ℝ) + (n : ℝ) * (m : ℝ) := by linarith
    have hdiff : 2 * (p : ℝ) * (q : ℝ) - (n : ℝ) * (m : ℝ) =
        ((n : ℝ) ^ 2 + (m : ℝ) ^ 2 + 1) / (2 * (p : ℝ) * (q : ℝ) + (n : ℝ) * (m : ℝ)) := by
      rw [eq_div_iff (ne_of_gt hpos)]
      exact hprod
    have hc : (n : ℝ) ^ 2 + (m : ℝ) ^ 2 + 1 ≤ 4 * ((n : ℝ) * (m : ℝ)) := by
      nlinarith [hnm', hmn', hn1']
    have hlt : 2 * (p : ℝ) * (q : ℝ) - (n : ℝ) * (m : ℝ) < 2 := by
      rw [hdiff, div_lt_iff₀ hpos]
      nlinarith [hc, h2pq]
    have hAval : (A : ℝ) = (n : ℝ) * (m : ℝ) - 2 * ((p : ℝ) * (q : ℝ)) := by
      rw [hA]; push_cast; ring
    nlinarith [hlt, h2pq, hAval]
  have hAle : A ^ 2 ≤ 3 := by
    have hcast : ((A ^ 2 : ℤ) : ℝ) < 4 := by push_cast; exact hlt2
    have h4 : A ^ 2 < 4 := by exact_mod_cast hcast
    omega
  have hBsq : 1 ≤ B ^ 2 := by
    have h : B ≤ -1 ∨ 1 ≤ B := by omega
    rcases h with h | h <;> nlinarith [h]
  have hA3 : A ^ 2 = 3 := by nlinarith [hPell, hBsq, hAle]
  have hno : A ^ 2 ≠ 3 := by
    intro h
    have h1' : A ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith [h]
    have h2' : -1 ≤ A := by
      by_contra hc
      push Not at hc
      nlinarith [h]
    interval_cases A <;> norm_num at h
  exact hno hA3

private lemma repeat_block_le_log_two_mul (x : ℕ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Ioc x (2 * x),
      ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
      ≤ Real.log (2 * (x : ℝ)) := by
  classical
  set B : ℕ → Finset ℕ := fun n =>
    ((n ^ 2 + 1).primeFactors.filter (fun p => x < p)).filter
      (fun p => 2 ≤ (n ^ 2 + 1).factorization p) with hB
  set N : Finset ℕ := (Finset.Ioc x (2 * x)).filter (fun n => (B n).Nonempty) with hN
  have hBmem : ∀ n p, p ∈ B n ↔
      p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p) ∧
        2 ≤ (n ^ 2 + 1).factorization p := by
    intro n p
    simp [hB]
  have hNmem : ∀ n, n ∈ N ↔ n ∈ Finset.Ioc x (2 * x) ∧ (B n).Nonempty := by
    intro n
    simp [hN]
  have hlog2x : (0 : ℝ) ≤ Real.log (2 * (x : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℕ) ≤ 2 * x := by omega
    have h1' : (1 : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    exact h1'
  have hone : ∀ n ∈ Finset.Ioc x (2 * x),
      ∀ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
        1 ≤ (n ^ 2 + 1).factorization p := by
    intro n _ p hp
    have hmem : p ∈ (n ^ 2 + 1).primeFactors := (Finset.mem_filter.mp hp).1
    obtain ⟨hpp, hpdvd, hn0⟩ := Nat.mem_primeFactors.mp hmem
    exact (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp hpdvd
  have hterm : ∀ n ∈ Finset.Ioc x (2 * x),
      ∀ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ) =
          if 2 ≤ (n ^ 2 + 1).factorization p then Real.log ((p : ℕ) : ℝ) else 0 := by
    intro n hn p hp
    by_cases h2 : 2 ≤ (n ^ 2 + 1).factorization p
    · have he := (struct_bad x n p hx hn hp h2).2
      simp [h2, he]
    · have h1 := hone n hn p hp
      have he1 : (n ^ 2 + 1).factorization p = 1 := by omega
      simp [h2, he1]
  have hper : ∀ n ∈ Finset.Ioc x (2 * x),
      (∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
      = ∑ p ∈ B n, Real.log ((p : ℕ) : ℝ) := by
    intro n hn
    simp only [hB]
    rw [Finset.sum_congr rfl (hterm n hn), ← Finset.sum_filter]
  have hBcard : ∀ n ∈ Finset.Ioc x (2 * x), (B n).card ≤ 1 := by
    intro n hn
    rw [Finset.card_le_one]
    intro p hp q hq
    have hp' := struct_bad x n p hx hn ((hBmem n p).mp hp).1 ((hBmem n p).mp hp).2
    have hq' := struct_bad x n q hx hn ((hBmem n q).mp hq).1 ((hBmem n q).mp hq).2
    have h2 : 2 * p ^ 2 = 2 * q ^ 2 := by rw [← hp'.1, ← hq'.1]
    nlinarith
  have hbound : ∀ n ∈ Finset.Ioc x (2 * x), (B n).Nonempty →
      (∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
      ≤ Real.log (2 * (x : ℝ)) := by
    intro n hn _
    rw [hper n hn]
    calc
      ∑ p ∈ B n, Real.log ((p : ℕ) : ℝ) ≤ ∑ _p ∈ B n, Real.log (2 * (x : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpF := ((hBmem n p).mp hp).1
        have hp2 := ((hBmem n p).mp hp).2
        have hs := struct_bad x n p hx hn hpF hp2
        have hpn : p ≤ n := by nlinarith [hs.1]
        have hpx : p ≤ 2 * x := le_trans hpn (Finset.mem_Ioc.mp hn).2
        have hpos : (0 : ℝ) < (p : ℝ) := by
          have h0 : 0 < p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpF).1).1.pos
          exact_mod_cast h0
        have hpx' : (p : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hpx
        exact Real.log_le_log hpos hpx'
      _ = (B n).card * Real.log (2 * (x : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log (2 * (x : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hlog2x
        exact_mod_cast hBcard n hn
      _ = Real.log (2 * (x : ℝ)) := one_mul _
  have hNcard : N.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n hn m hm
    by_contra hne
    obtain ⟨hnI, hne'⟩ := (hNmem n).mp hn
    obtain ⟨hmI, hme'⟩ := (hNmem m).mp hm
    obtain ⟨p, hp⟩ := hne'
    obtain ⟨q, hq⟩ := hme'
    have hsn := struct_bad x n p hx hnI ((hBmem n p).mp hp).1 ((hBmem n p).mp hp).2
    have hsm := struct_bad x m q hx hmI ((hBmem m q).mp hq).1 ((hBmem m q).mp hq).2
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnI).1; omega
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hmI).1; omega
    have hnx : x < n := (Finset.mem_Ioc.mp hnI).1
    have hn2x : n ≤ 2 * x := (Finset.mem_Ioc.mp hnI).2
    have hmx : x < m := (Finset.mem_Ioc.mp hmI).1
    have hm2x : m ≤ 2 * x := (Finset.mem_Ioc.mp hmI).2
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact pell_gap n m p q hn1 hlt (by omega) hsn.1 hsm.1
    · exact hne heq
    · exact pell_gap m n q p hm1 hgt (by omega) hsm.1 hsn.1
  have hsum_eq :
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
      = ∑ n ∈ N,
          ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ) := by
    rw [hN]
    refine (Finset.sum_subset
      (Finset.filter_subset (fun n => (B n).Nonempty) (Finset.Ioc x (2 * x))) ?_).symm
    intro n hnIoc hnN
    have hne : ¬ (B n).Nonempty := by
      intro h
      exact hnN (Finset.mem_filter.mpr ⟨hnIoc, h⟩)
    rw [hper n hnIoc, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  have hle1 :
      (∑ n ∈ N,
        ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
      ≤ ∑ _n ∈ N, Real.log (2 * (x : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hnI, hne⟩ := (hNmem n).mp hn
    exact hbound n hnI hne
  have hle2 : (∑ _n ∈ N, Real.log (2 * (x : ℝ))) = (N.card : ℝ) * Real.log (2 * (x : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hle3 : (N.card : ℝ) * Real.log (2 * (x : ℝ)) ≤ Real.log (2 * (x : ℝ)) := by
    have hc : (N.card : ℝ) ≤ 1 := by exact_mod_cast hNcard
    nlinarith
  linarith [hsum_eq, hle1, hle2, hle3]

theorem Conjectures.Cuts.Taske966b10a21446a61cb192794 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 →
      ∑ x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2),
        ∑ x6 ∈ (x5 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with
          x2 < x6 ∧ x6 ^ (100000 : ℕ) ≤ x5 ^ (132301 : ℕ) ∧ x6 ^ (20 : ℕ) ≤ x5 ^ (23 : ℕ),
          ↑((x5 ^ (2 : ℕ) + (1 : ℕ)).factorization x6 - (1 : ℕ)) * Real.log ↑x6 ≤
        (1 / 100 : ℝ) * ↑x2 * Real.log ↑x2 := by
  refine ⟨200, fun x hx _ => ?_⟩
  have hsub :
      (∑ x5 ∈ Finset.Ioc x (2 * x),
        ∑ x6 ∈ (x5 ^ 2 + 1).primeFactors with
          x < x6 ∧ x6 ^ 100000 ≤ x5 ^ 132301 ∧ x6 ^ 20 ≤ x5 ^ 23,
          (((x5 ^ 2 + 1).factorization x6 - 1 : ℕ) : ℝ) * Real.log ((x6 : ℕ) : ℝ))
      ≤ ∑ x5 ∈ Finset.Ioc x (2 * x),
        ∑ x6 ∈ (x5 ^ 2 + 1).primeFactors.filter (fun p => x < p),
          (((x5 ^ 2 + 1).factorization x6 - 1 : ℕ) : ℝ) * Real.log ((x6 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro n _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · intro p hp _
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by
        have hpos : 1 ≤ p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_le
        exact_mod_cast hpos
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
  have hblock := repeat_block_le_log_two_mul x (by omega)
  have hlog : Real.log (2 * (x : ℝ)) ≤ (1 / 100 : ℝ) * (x : ℝ) * Real.log (x : ℝ) := by
    have hxR : (200 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlogx : (0 : ℝ) ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    have h1 : Real.log (2 * (x : ℝ)) ≤ Real.log ((x : ℝ) ^ (2 : ℕ)) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have h2 : Real.log ((x : ℝ) ^ (2 : ℕ)) = 2 * Real.log (x : ℝ) := by
      rw [Real.log_pow]
      norm_num
    nlinarith
  exact le_trans (le_trans hsub hblock) hlog
