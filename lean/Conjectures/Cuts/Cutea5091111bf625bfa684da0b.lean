import Mathlib

/-!
Cut of L-goldbach-cut-4b16cefec6b92d7c80fcc25a (rough-fifth parity, large
range: for every large even N, at least 4/10 of the central primes p whose
complement N - p has no prime factor up to N^(1/5) have a complement with an
odd number of prime factors, counted with multiplicity).

Blocker addressed: the parent is a lower bound for an odd-parity class, which
is exactly what a sieve cannot see (the parity obstruction). Stated as one
inequality it gives no handle. But the candidate set C(N) is rigid: since the
least prime factor of m = N - p exceeds N^(1/5) and m < N, the number of prime
factors of m is 1, 2, 3 or 4. So the even class is the disjoint union of the
two-factor class and the four-factor class, and a lower bound for the odd
class is the same as upper bounds for those two classes. Upper bounds are the
direction in which sieve methods do work.

Two premises, neither implying the parent alone:

* child 1 (the sharp one): eventually the candidates whose complement has
  exactly two prime factors are at most 11/20 of C(N). The expected share is
  about 0.49; this premise carries the whole parity obstruction, in the form
  of a near-sharp upper bound for semiprime complements (the configuration
  attacked by switching arguments).
* child 2 (the accessible one): eventually the candidates whose complement has
  exactly four prime factors are at most 1/20 of C(N). The expected share is
  below 0.01, so an upper-bound sieve may lose a factor of five or more.

Numerical check of the shares (one, two, three, four factors) at sample even N:
N = 10^6: 0.388, 0.489, 0.119, 0.004; N = 10^7: 0.394, 0.490, 0.114, 0.003;
N = 3 * 10^7: 0.395, 0.489, 0.113, 0.002; N = 10^8: 0.381, 0.488, 0.127, 0.004.

Combination proved here: for p in C(N) the factor count k of N - p satisfies
1 <= k <= 4, because minFac^k <= N - p <= N < minFac^5 and N - p > 1. Hence an
even k is 2 or 4, the even class has at most (11/20 + 1/20) |C| elements, and
the odd class has at least (4/10) |C| = (3/10 + 1/10) |C| elements.

Difference from splitting the odd class into primes and three-factor numbers:
each of those needs a lower bound for a single parity-pure class, which is
again blocked; here only upper bounds remain, and the two classes have very
different margins.
-/

-- child 1 zh: 二因子上界：对充分大的偶数 N，候选集中补数恰有两个素因子（计重数）者至多占候选集的 11/20（预期约 0.49，奇偶性障碍集中于此）。
-- child 1 en: Two-factor upper bound: for large even N, candidates whose complement has exactly two prime factors with multiplicity are at most 11/20 of the candidate set (expected about 0.49; this carries the parity obstruction).
-- child 2 zh: 四因子上界：对充分大的偶数 N，候选集中补数恰有四个素因子（计重数）者至多占候选集的 1/20（预期不足 0.01，上界筛法可及）。
-- child 2 en: Four-factor upper bound: for large even N, candidates whose complement has exactly four prime factors with multiplicity are at most 1/20 of the candidate set (expected below 0.01; within reach of an upper-bound sieve).

theorem Conjectures.Cuts.Cutea5091111bf625bfa684da0b
    (h₁ : (∃ (N₁ : ℕ), ∀ (N : ℕ), N₁ ≤ N → (1000 : ℕ) < N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ)}.card : ℝ)
        ≤ (11 / 20 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card))
    (h₂ : (∃ (N₂ : ℕ), ∀ (N : ℕ), N₂ ≤ N → (1000 : ℕ) < N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (4 : ℕ)}.card : ℝ)
        ≤ (1 / 20 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → Even x2 → ((3 / 10 : ℝ) + (1 / 10 : ℝ)) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x2 - x6))}.card) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun N hN h1000 hev => ?_⟩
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
