import Mathlib

/-!
Cut of L-goldbach-cut-17d45da824584481b71077bd (finite weighted sieve on the
second sub-range of D*: for 10^19 < n < exp(exp(19/5)) with 30 dividing n,
some parameters 2 < z < y with n <= y^3 and n <= z y^2 make the weighted sum
over the sifted primes positive).

Notation of the parent: A(n, z) is the set of primes p <= n not dividing n
such that n - p has no prime factor below z; the sum runs over p in A(n, z)
with n - p >= 2, call this set A2; Q is the set of primes in [z, y); the
weight of m = n - p is 2 minus the number of q in Q dividing m minus the
number of q in Q whose square divides m.

Blocker addressed: the parent is phrased as positivity of a sum of signed
integer weights, while every sieve estimate available for it (lower bound for
the sifted set, upper bounds for the sifted set restricted to a divisibility
condition) is a statement about cardinalities. Before any analytic input can
be applied, the weighted sum has to be turned into those cardinalities, and
that step is pure double counting, valid for all n, z, y.

Two premises, neither implying the parent alone:

* child 1 (double counting, no primes beyond the definitions, all n, z, y):
  the weighted sum equals 2 |A2| minus the sum over q in Q of the number of
  p in A2 with q dividing n - p, minus the same sum with q^2.
* child 2 (the sieve content, in cardinality form): for every n in the
  sub-range there are admissible z, y with
  sum over q of |{p in A2 : q divides n - p}| plus
  sum over q of |{p in A2 : q^2 divides n - p}| strictly less than 2 |A2|.

Combination proved here: rewrite the weighted sum by child 1 and compare with
child 2. The parameters stay existential in child 2, so no freedom of the
parent is lost; the two premises are logically equivalent to the parent
taken together, and child 2 is the form in which a lower-bound sieve for
|A2| and upper-bound sieves for the divisibility classes can be plugged in
term by term.

Reference used: route notes research/problems/goldbach/routes/finite-rfc-third
(section Weighted sieve and Chen counts, FR-9016 and FR-9023) of this
repository for the meaning of the weights.
-/

-- child 1 zh: 双重计数恒等式（对一切 n、z、y）：加权和等于 2·|A2| 减去对 [z,y) 中素数 q 求和的q 整除 n−p 的 p 的个数，再减去q² 整除 n−p 的 p 的个数之和。
-- child 1 en: Double-counting identity (all n, z, y): the weighted sum equals 2 |A2| minus the sum over primes q in [z, y) of the number of p in A2 with q dividing n - p, minus the same sum with q^2.
-- child 2 zh: 筛法内容（基数形式）：对子区间内每个 n，存在容许参数 z、y，使两组整除计数之和严格小于 2·|A2|。
-- child 2 en: Sieve content in cardinality form: for every n in the sub-range there are admissible z, y for which the two divisibility counts together are strictly less than 2 |A2|.

theorem Conjectures.Cuts.Cuta48960d219085f556e4889e6
    (h₁ : (have x1 : ℕ → ℕ → ℕ → ℤ := fun (x1 x2 x3 : ℕ) => have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x1 x2); (2 : ℤ) - ↑{x5 ∈ x4 | x5 ∣ x3}.card - ↑{x5 ∈ x4 | x5 ^ (2 : ℕ) ∣ x3}.card; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅};
      ∀ (x3 x8 x9 : ℕ), ∑ x10 ∈ x2 x3 x8 with (2 : ℕ) ≤ x3 - x10, x1 x8 x9 (x3 - x10)
        = (2 : ℤ) * (↑{x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10}.card : ℤ) - (∑ x11 ∈ Finset.filter Nat.Prime (Finset.Ico x8 x9), (↑{x10 ∈ {x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10} | x11 ∣ x3 - x10}.card : ℤ)) - (∑ x11 ∈ Finset.filter Nat.Prime (Finset.Ico x8 x9), (↑{x10 ∈ {x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10} | x11 ^ (2 : ℕ) ∣ x3 - x10}.card : ℤ))))
    (h₂ : (have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅};
      ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x3 →
        ∃ (x8 : ℕ) (x9 : ℕ), (2 : ℕ) < x8 ∧ x8 < x9 ∧ x3 ≤ x9 ^ (3 : ℕ) ∧ x3 ≤ x8 * x9 ^ (2 : ℕ) ∧
          (∑ x11 ∈ Finset.filter Nat.Prime (Finset.Ico x8 x9), (↑{x10 ∈ {x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10} | x11 ∣ x3 - x10}.card : ℤ)) + (∑ x11 ∈ Finset.filter Nat.Prime (Finset.Ico x8 x9), (↑{x10 ∈ {x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10} | x11 ^ (2 : ℕ) ∣ x3 - x10}.card : ℤ)) < (2 : ℤ) * (↑{x10 ∈ x2 x3 x8 | (2 : ℕ) ≤ x3 - x10}.card : ℤ))) : (have x1 : ℕ → ℕ → ℕ → ℤ := fun (x1 x2 x3 : ℕ) =>   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x1 x2);   (2 : ℤ) - ↑{x5 ∈ x4 | x5 ∣ x3}.card - ↑{x5 ∈ x4 | x5 ^ (2 : ℕ) ∣ x3}.card; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅}; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x3 → ∃ (x8 : ℕ) (x9 : ℕ), (2 : ℕ) < x8 ∧ x8 < x9 ∧ x3 ≤ x9 ^ (3 : ℕ) ∧ x3 ≤ x8 * x9 ^ (2 : ℕ) ∧ (0 : ℤ) < ∑ x10 ∈ x2 x3 x8 with (2 : ℕ) ≤ x3 - x10, x1 x8 x9 (x3 - x10)) := by
  dsimp only at h₁ h₂ ⊢
  intro n h1 h2 h3 h4
  obtain ⟨z, y, hz, hzy, hy3, hzy2, hlt⟩ := h₂ n h1 h2 h3 h4
  refine ⟨z, y, hz, hzy, hy3, hzy2, ?_⟩
  rw [h₁ n z y]
  linarith
