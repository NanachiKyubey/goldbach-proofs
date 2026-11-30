import Mathlib

/-!
Cut of L-goldbach-cut-0402fef7887046492dbe9c3c (rough-fifth parity, large
range, with an existential margin: for some delta in (0, 1/5) and every large
even N above 10^6, at least (3/10 + delta) of the central primes p whose
complement N - p has no prime factor up to N^(1/5) have a complement with an
odd number of prime factors, counted with multiplicity).

Blocker addressed: this task is the same lower bound for the odd-parity class
as L-goldbach-cut-4b16cefec6b92d7c80fcc25a, with the margin left existential
and the cutoff raised from 1000 to 10^6. A sieve cannot see a parity class
from below (the parity obstruction), so it should not be attacked a second
time from scratch. On the candidate set the complement has 1, 2, 3 or 4 prime
factors, so the even class is the union of the two-factor and four-factor
classes and only upper bounds are needed.

Two premises, word for word the two children of the cut of
L-goldbach-cut-4b16cefec6b92d7c80fcc25a (published as
L-goldbach-cut-8a774267dac296d72df153ce and
L-goldbach-cut-8d07a28158b09287eb165feb), so this cut adds no new open
statement to the desk:

* child 1: eventually the candidates whose complement has exactly two prime
  factors are at most 11/20 of the candidate set (expected share about 0.49).
* child 2: eventually the candidates whose complement has exactly four prime
  factors are at most 1/20 of the candidate set (expected share below 0.01).

Combination proved here: take delta = 1/10. For p in the candidate set the
factor count k of N - p satisfies 1 <= k <= 4, because
minFac^k <= N - p <= N < minFac^5 and N - p > 1. Hence an even k is 2 or 4,
the even class has at most (11/20 + 1/20) of the set, and the odd class has
at least 4/10 = 3/10 + 1/10 of it. The premises carry the cutoff 1000, which
is implied by the cutoff 10^6 of this task.

Numerical check of the shares (one, two, three, four factors) at sample even N:
N = 10^6: 0.388, 0.489, 0.119, 0.004; N = 10^7: 0.394, 0.490, 0.114, 0.003;
N = 10^8: 0.381, 0.488, 0.127, 0.004.
-/

-- child 1 zh: 二因子上界：对充分大的偶数 N，候选集中补数恰有两个素因子（计重数）者至多占候选集的 11/20；与子题 L-goldbach-cut-8a774267dac296d72df153ce 逐字相同。
-- child 1 en: Two-factor upper bound: for large even N, candidates whose complement has exactly two prime factors with multiplicity are at most 11/20 of the candidate set; word for word L-goldbach-cut-8a774267dac296d72df153ce.
-- child 2 zh: 四因子上界：对充分大的偶数 N，候选集中补数恰有四个素因子（计重数）者至多占候选集的 1/20；与子题 L-goldbach-cut-8d07a28158b09287eb165feb 逐字相同。
-- child 2 en: Four-factor upper bound: for large even N, candidates whose complement has exactly four prime factors with multiplicity are at most 1/20 of the candidate set; word for word L-goldbach-cut-8d07a28158b09287eb165feb.

theorem Conjectures.Cuts.Cut67e285a4c7272ded0c85cbd4
    (h₁ : (∃ (N₁ : ℕ), ∀ (N : ℕ), N₁ ≤ N → (1000 : ℕ) < N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ)}.card : ℝ)
        ≤ (11 / 20 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card))
    (h₂ : (∃ (N₂ : ℕ), ∀ (N : ℕ), N₂ ≤ N → (1000 : ℕ) < N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (4 : ℕ)}.card : ℝ)
        ≤ (1 / 20 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (1000000 : ℕ) < x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x7 ∈ Finset.range x3 | Nat.Prime x7 ∧ x3 < (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x7 ∧ x3 < (x3 - x7).minFac ^ (5 : ℕ)}.card ≤ ↑{x7 ∈ {x7 ∈ Finset.range x3 | Nat.Prime x7 ∧ x3 < (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x7 ∧ x3 < (x3 - x7).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x7))}.card) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨1 / 10, by norm_num, by norm_num, max N₁ N₂, fun N hN hbig hev => ?_⟩
  have h1000 : 1000 < N := by omega
  have q1 := hN₁ N ((le_max_left N₁ N₂).trans hN) h1000 hev
  have q2 := hN₂ N ((le_max_right N₁ N₂).trans hN) h1000 hev
  generalize hC : {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} = C at q1 q2 ⊢
  have range : ∀ p ∈ C, 1 ≤ ArithmeticFunction.cardFactors (N - p)
      ∧ ArithmeticFunction.cardFactors (N - p) ≤ 4 := by
    intro p hp
    rw [← hC, Finset.mem_filter] at hp
    obtain ⟨_, _, _, _, hm1, hmf⟩ := hp
    have hm0 : N - p ≠ 0 := by omega
    have hlen : ArithmeticFunction.cardFactors (N - p) = (N - p).primeFactorsList.length :=
      ArithmeticFunction.cardFactors_apply
    have hpow : (N - p).minFac ^ (N - p).primeFactorsList.length ≤ N - p := by
      have h := List.pow_length_le_prod (N - p).primeFactorsList (N - p).minFac
        (fun x hx => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
          (Nat.dvd_of_mem_primeFactorsList hx))
      rwa [Nat.prod_primeFactorsList hm0] at h
    constructor
    · rw [hlen]
      rcases Nat.eq_zero_or_pos (N - p).primeFactorsList.length with h0 | h0
      · have hnil := List.eq_nil_of_length_eq_zero h0
        rcases (Nat.primeFactorsList_eq_nil (N - p)).mp hnil with h | h <;> omega
      · exact h0
    · rw [hlen]
      by_contra hgt
      have h5 : 5 ≤ (N - p).primeFactorsList.length := by omega
      have hmono : (N - p).minFac ^ 5 ≤ (N - p).minFac ^ (N - p).primeFactorsList.length :=
        Nat.pow_le_pow_right (Nat.minFac_pos _) h5
      omega
  have hsplit : {p ∈ C | Odd (ArithmeticFunction.cardFactors (N - p))}.card
      + {p ∈ C | ¬ Odd (ArithmeticFunction.cardFactors (N - p))}.card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have hsub : {p ∈ C | ¬ Odd (ArithmeticFunction.cardFactors (N - p))}
      ⊆ {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ)}
        ∪ {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (4 : ℕ)} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpC, hodd⟩ := hp
    obtain ⟨hlo, hhi⟩ := range p hpC
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases (by omega : ArithmeticFunction.cardFactors (N - p) = 2
        ∨ ArithmeticFunction.cardFactors (N - p) = 4) with h | h
    · exact Or.inl ⟨hpC, h⟩
    · exact Or.inr ⟨hpC, h⟩
  have hcard : {p ∈ C | ¬ Odd (ArithmeticFunction.cardFactors (N - p))}.card
      ≤ {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ)}.card
        + {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (4 : ℕ)}.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsplitR : ({p ∈ C | Odd (ArithmeticFunction.cardFactors (N - p))}.card : ℝ)
      + ({p ∈ C | ¬ Odd (ArithmeticFunction.cardFactors (N - p))}.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast hsplit
  have hcardR : ({p ∈ C | ¬ Odd (ArithmeticFunction.cardFactors (N - p))}.card : ℝ)
      ≤ ({p ∈ C | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ)}.card : ℝ)
        + ({p ∈ C | ArithmeticFunction.cardFactors (N - p) = (4 : ℕ)}.card : ℝ) := by
    exact_mod_cast hcard
  linarith
