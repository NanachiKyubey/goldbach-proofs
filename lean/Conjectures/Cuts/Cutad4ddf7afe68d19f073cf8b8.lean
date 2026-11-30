import Mathlib

/-!
Cut of L-goldbach-cut-146df0e8a4a6d892f34d6ed5 (strengthened parity budget on
the central fifth-rough candidate set: for every large even N,
3 |C| <= 5 * (sum over p in C of the Liouville function at N - p)
+ 10 * (number of p in C with N - p prime)).

Blocker addressed: the parent looks like a parity statement (it contains the
Liouville sum and the count of prime complements, both invisible to a sieve
from below), but it is not one. On C the complement m = N - p has least prime
factor above N^(1/5) and m < N, so its number k of prime factors with
multiplicity is 1, 2, 3 or 4. Evaluate 3 - 5 lambda(m) - 10 [m prime] in the
four cases: k = 1 gives 3 + 5 - 10 = -2, k = 2 gives 3 - 5 = -2, k = 3 gives
3 + 5 = 8, k = 4 gives -2. Hence
3 |C| - 5 sum lambda - 10 (prime count) = -2 |C| + 10 |C_3|,
and the parent is exactly the statement that the three-factor class C_3 has
at most one fifth of C. That is an upper bound for a single class, the
direction in which sieve methods work, and the Liouville sum has disappeared.

Two premises, neither implying the parent alone, splitting C_3 by
squarefreeness:

* child 1 (three distinct primes): eventually the candidates whose complement
  is a product of three distinct primes are at most 19/100 of C. The expected
  share is about 0.146 (numerically 0.119 at N = 10^6, 0.114 at 10^7, 0.127 at
  10^8).
* child 2 (repeated prime): eventually the candidates whose complement has
  three prime factors with multiplicity and is not squarefree are at most
  1/100 of C. Such a complement is divisible by q^2 for a prime q above
  N^(1/5), so there are at most about N^(4/5) of them in total, against |C|
  of order N/(log N)^2; only a crude lower bound for |C| is needed.

Combination proved here: the case analysis above (using lambda = (-1)^k and
prime if and only if k = 1), summation over C, and
|C_3| <= 19/100 |C| + 1/100 |C| = |C| / 5.
-/

-- child 1 zh: 三个不同素因子：对充分大的偶数 N，候选集中补数为三个不同素数之积者至多占候选集的 19/100（预期约 0.146）。
-- child 1 en: Three distinct primes: for large even N, candidates whose complement is a product of three distinct primes are at most 19/100 of the candidate set (expected about 0.146).
-- child 2 zh: 含重复素因子：对充分大的偶数 N，候选集中补数恰有三个素因子（计重数）且非无平方因子者至多占候选集的 1/100（这类补数总数至多约 N^(4/5)）。
-- child 2 en: Repeated prime: for large even N, candidates whose complement has three prime factors with multiplicity and is not squarefree are at most 1/100 of the candidate set (there are at most about N^(4/5) such complements).

theorem Conjectures.Cuts.Cutad4ddf7afe68d19f073cf8b8
    (h₁ : (∃ (N₁ : ℕ), ∀ (N : ℕ), N₁ ≤ N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ Squarefree (N - p)}.card : ℝ)
        ≤ (19 / 100 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card))
    (h₂ : (∃ (N₂ : ℕ), ∀ (N : ℕ), N₂ ≤ N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ ¬Squarefree (N - p)}.card : ℝ)
        ≤ (1 / 100 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (3 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun N hN hev => ?_⟩
  have q1 := hN₁ N ((le_max_left N₁ N₂).trans hN) hev
  have q2 := hN₂ N ((le_max_right N₁ N₂).trans hN) hev
  generalize hC : {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} = C at q1 q2 ⊢
  have range : ∀ p ∈ C, N - p ≠ 0 ∧ 1 ≤ ArithmeticFunction.cardFactors (N - p)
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
    refine ⟨hm0, ?_, ?_⟩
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
  have key : ∑ p ∈ C, ((3 : ℝ) - 5 * (↑(ArithmeticFunction.liouville (N - p)) : ℝ)
        - 10 * (if Nat.Prime (N - p) then (1 : ℝ) else 0))
      = ∑ p ∈ C, ((-2 : ℝ) + 10 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    obtain ⟨hm0, hlo, hhi⟩ := range p hp
    have hpr : Nat.Prime (N - p) ↔ ArithmeticFunction.cardFactors (N - p) = 1 :=
      ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
    rw [ArithmeticFunction.liouville_apply hm0]
    rcases (by omega : ArithmeticFunction.cardFactors (N - p) = 1
        ∨ ArithmeticFunction.cardFactors (N - p) = 2
        ∨ ArithmeticFunction.cardFactors (N - p) = 3
        ∨ ArithmeticFunction.cardFactors (N - p) = 4) with h | h | h | h <;>
      simp [hpr, h] <;> norm_num
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.sum_boole, nsmul_eq_mul] at key
  have hsplit : {p ∈ C | ArithmeticFunction.cardFactors (N - p) = 3}.card
      ≤ {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ Squarefree (N - p)}.card
        + {p ∈ C | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ ¬Squarefree (N - p)}.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hs : Squarefree (N - p)
    · exact Or.inl ⟨hp.1, hp.2, hs⟩
    · exact Or.inr ⟨hp.1, hp.2, hs⟩
  have hsplitR : ({p ∈ C | ArithmeticFunction.cardFactors (N - p) = 3}.card : ℝ)
      ≤ ({p ∈ C | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ Squarefree (N - p)}.card : ℝ)
        + ({p ∈ C | ArithmeticFunction.cardFactors (N - p) = (3 : ℕ) ∧ ¬Squarefree (N - p)}.card : ℝ) := by
    exact_mod_cast hsplit
  linarith
