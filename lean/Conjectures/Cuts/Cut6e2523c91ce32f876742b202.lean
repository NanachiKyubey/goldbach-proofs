import Mathlib

/-!
Cut of L-goldbach-cut-248194d4c36d62c3292a3fab (premise 3/3 of a cut of
L-goldbach-cut-8f6e6732ce75849a124cdc91: for some delta > 0 and every theta in
(1/3, 1/2), for all large even N, the pairs of primes q1 < q2 with
q1 > N^(1/3), q1 >= N^theta, q1 q2 coprime to N, q1 q2 in (N/3, 2N/3) and
N - q1 q2 prime number at most (2/5 - delta) |C(N)|, where C(N) is the central
fifth-rough candidate set).

Blocker addressed: the parent counts pairs (q1, q2) with a real exponent
theta, while the rest of this route counts elements of C(N) by the number of
prime factors and the least prime factor of the complement. The map
(q1, q2) -> p = N - q1 q2 is injective and lands in C(N): p is prime, lies in
(N/3, 2N/3), and its complement q1 q2 has least prime factor q1 > N^(1/3),
hence above N^(1/5). So the parent is an upper bound for the two-factor class
of C(N) restricted to least prime factor above N^(1/3), and the exponent
theta is not needed at all: the bound for theta close to 1/3 contains the
others.

The expected share of that restricted class is about 0.247 of C(N), against
the budget 2/5. A sieve upper bound that loses a factor 2 gives 0.494, which
is not enough, so the loss has to be localised. Split at least prime factor
N^(3/8), written without real exponents as minFac^8 against N^3:

* child 1 (low range): eventually the p in C(N) whose complement has exactly
  two prime factors, with least prime factor q satisfying q^3 > N and
  q^8 < N^3, are at most 13/100 of C(N). Expected share about 0.065, so this
  premise tolerates a loss of a factor 2.
* child 2 (high range): eventually the p in C(N) whose complement has exactly
  two prime factors, with least prime factor q satisfying q^8 >= N^3, are at
  most 26/100 of C(N). Expected share about 0.182; this premise needs a loss
  below 1.43 and carries the real difficulty.

Numerical check of the two shares at sample even N: N = 10^6: 0.073, 0.156;
N = 1021020: 0.079, 0.170; N = 10^7: 0.072, 0.168; N = 10^8: 0.068, 0.159.

Combination proved here: the injection above, the case split on q1^8 < N^3,
and 13/100 + 26/100 = 2/5 - 1/100, so delta = 1/100 works for every theta
with one threshold.
-/

-- child 1 zh: 低段：对充分大的偶数 N，候选集中补数恰有两个素因子且最小素因子 q 满足 q³ > N、q⁸ < N³ 者，至多占候选集的 13/100（预期约 0.065，容许两倍损失）。
-- child 1 en: Low range: for large even N, candidates whose complement has exactly two prime factors with least prime factor q satisfying q^3 > N and q^8 < N^3 are at most 13/100 of the candidate set (expected about 0.065, so a loss of a factor 2 is allowed).
-- child 2 zh: 高段：对充分大的偶数 N，候选集中补数恰有两个素因子且最小素因子 q 满足 q⁸ ≥ N³ 者，至多占候选集的 26/100（预期约 0.182，真正的难点在此）。
-- child 2 en: High range: for large even N, candidates whose complement has exactly two prime factors with least prime factor q satisfying q^8 >= N^3 are at most 26/100 of the candidate set (expected about 0.182; the real difficulty).

theorem Conjectures.Cuts.Cut6e2523c91ce32f876742b202
    (h₁ : (∃ (N₁ : ℕ), ∀ (N : ℕ), N₁ ≤ N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N < (N - p).minFac ^ (3 : ℕ) ∧ (N - p).minFac ^ (8 : ℕ) < N ^ (3 : ℕ)}.card : ℝ)
        ≤ (13 / 100 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card))
    (h₂ : (∃ (N₂ : ℕ), ∀ (N : ℕ), N₂ ≤ N → Even N →
      (↑{p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N ^ (3 : ℕ) ≤ (N - p).minFac ^ (8 : ℕ)}.card : ℝ)
        ≤ (26 / 100 : ℝ) * ↑{p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)}.card)) : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; have x2 : ℕ → Finset (ℕ × ℕ) := fun (x2 : ℕ) => {x3 ∈ (Finset.range x2).product (Finset.range x2) | Nat.Prime x3.1 ∧ Nat.Prime x3.2 ∧ x3.1 ≤ x3.2 ∧ x2 < x3.1 ^ (3 : ℕ) ∧ x2 < (3 : ℕ) * (x3.1 * x3.2) ∧ (3 : ℕ) * (x3.1 * x3.2) < (2 : ℕ) * x2 ∧ Nat.Prime (x2 - x3.1 * x3.2)}; let x3 : ℕ → ℝ → ℕ × ℕ → Prop := fun (x3 : ℕ) (x4 : ℝ) (x5 : ℕ × ℕ) => x5.1 < x5.2 ∧ (x5.1 * x5.2).Coprime x3 ∧ (↑x3 : ℝ) ^ x4 ≤ (↑x5.1 : ℝ); ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 : ℝ), (1 / 3 : ℝ) < x5 → x5 < (1 / 2 : ℝ) → ∃ (x8 : ℕ), ∀ x9 ≥ x8, Even x9 → (↑(Finset.filter (x3 x9 x5) (x2 x9)).card : ℝ) ≤ ((2 / 5 : ℝ) - x4) * (↑(x1 x9).card : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  dsimp only
  refine ⟨1 / 100, by norm_num, fun θ _ _ => ⟨max N₁ N₂, fun N hN hev => ?_⟩⟩
  have q1 := hN₁ N ((le_max_left N₁ N₂).trans hN) hev
  have q2 := hN₂ N ((le_max_right N₁ N₂).trans hN) hev
  have minfac : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a ≤ b → (a * b).minFac = a := by
    intro a b ha hb hab
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
    · have hne : a * b ≠ 1 := by
        have := ha.two_le
        have := hb.two_le
        nlinarith
      have hpr := Nat.minFac_prime hne
      rcases (Nat.Prime.dvd_mul hpr).mp (Nat.minFac_dvd (a * b)) with h | h
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr ha).mp h).symm
      · exact hab.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hb).mp h).symm)
  have card_le : ∀ (F : Finset (ℕ × ℕ)),
      (∀ x ∈ F, Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ≤ x.2 ∧ N < x.1 ^ 3 ∧ N < 3 * (x.1 * x.2)
        ∧ 3 * (x.1 * x.2) < 2 * N ∧ Nat.Prime (N - x.1 * x.2)) →
      F.card ≤ ({p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N < (N - p).minFac ^ (3 : ℕ) ∧ (N - p).minFac ^ (8 : ℕ) < N ^ (3 : ℕ)} ∪ {p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N ^ (3 : ℕ) ≤ (N - p).minFac ^ (8 : ℕ)}).card := by
    intro F hF
    refine Finset.card_le_card_of_injOn (fun x => N - x.1 * x.2) ?_ ?_
    · intro x hx
      obtain ⟨ha, hb, hab, hcube, h3a, h3b, hpr⟩ := hF x hx
      have hmf := minfac x.1 x.2 ha hb hab
      have hm4 : 4 ≤ x.1 * x.2 := by
        have := ha.two_le
        have := hb.two_le
        nlinarith
      have hsub : N - (N - x.1 * x.2) = x.1 * x.2 := by omega
      have hOm : ArithmeticFunction.cardFactors (x.1 * x.2) = 2 := by
        rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime ha, ArithmeticFunction.cardFactors_apply_prime hb]
      have h35 : x.1 ^ 3 ≤ x.1 ^ 5 := Nat.pow_le_pow_right ha.pos (by norm_num)
      have hC : (N - x.1 * x.2) ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} := by
        rw [Finset.mem_filter, Finset.mem_range, hsub, hmf]
        refine ⟨by omega, hpr, by omega, by omega, by omega, by omega⟩
      have hOm' : ArithmeticFunction.cardFactors (N - (N - x.1 * x.2)) = 2 := by
        rw [hsub]
        exact hOm
      have hmf' : (N - (N - x.1 * x.2)).minFac = x.1 := by
        rw [hsub]
        exact hmf
      by_cases h8 : x.1 ^ 8 < N ^ 3
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨hC, hOm', by rw [hmf']; exact hcube, by rw [hmf']; exact h8⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hC, hOm', by rw [hmf']; omega⟩))
    · intro x hx y hy hxy
      obtain ⟨ha, hb, hab, _, _, h3b, _⟩ := hF x hx
      obtain ⟨hc, hd, hcd, _, _, h3d, _⟩ := hF y hy
      have hprod : x.1 * x.2 = y.1 * y.2 := by
        have h : N - x.1 * x.2 = N - y.1 * y.2 := hxy
        omega
      have h1 : x.1 = y.1 := by
        rw [← minfac x.1 x.2 ha hb hab, ← minfac y.1 y.2 hc hd hcd, hprod]
      have h2 : x.2 = y.2 := by
        rw [h1] at hprod
        exact Nat.eq_of_mul_eq_mul_left hc.pos hprod
      exact Prod.ext h1 h2
  have hF := card_le (Finset.filter (fun x5 : ℕ × ℕ => x5.1 < x5.2 ∧ (x5.1 * x5.2).Coprime N ∧ (↑N : ℝ) ^ θ ≤ (↑x5.1 : ℝ))
      (Finset.filter (fun x3 : ℕ × ℕ => Nat.Prime x3.1 ∧ Nat.Prime x3.2 ∧ x3.1 ≤ x3.2 ∧ N < x3.1 ^ 3 ∧ N < 3 * (x3.1 * x3.2) ∧ 3 * (x3.1 * x3.2) < 2 * N ∧ Nat.Prime (N - x3.1 * x3.2))
        ((Finset.range N).product (Finset.range N)))) (fun x hx => by
    simp only [Finset.mem_filter] at hx
    exact hx.1.2)
  have hU := Finset.card_union_le {p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N < (N - p).minFac ^ (3 : ℕ) ∧ (N - p).minFac ^ (8 : ℕ) < N ^ (3 : ℕ)} {p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N ^ (3 : ℕ) ≤ (N - p).minFac ^ (8 : ℕ)}
  have hFR : ((Finset.filter (fun x5 : ℕ × ℕ => x5.1 < x5.2 ∧ (x5.1 * x5.2).Coprime N ∧ (↑N : ℝ) ^ θ ≤ (↑x5.1 : ℝ))
      (Finset.filter (fun x3 : ℕ × ℕ => Nat.Prime x3.1 ∧ Nat.Prime x3.2 ∧ x3.1 ≤ x3.2 ∧ N < x3.1 ^ 3 ∧ N < 3 * (x3.1 * x3.2) ∧ 3 * (x3.1 * x3.2) < 2 * N ∧ Nat.Prime (N - x3.1 * x3.2))
        ((Finset.range N).product (Finset.range N)))).card : ℝ)
      ≤ ({p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N < (N - p).minFac ^ (3 : ℕ) ∧ (N - p).minFac ^ (8 : ℕ) < N ^ (3 : ℕ)}.card : ℝ) + ({p ∈ {p ∈ Finset.range N | Nat.Prime p ∧ N < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * N ∧ (1 : ℕ) < N - p ∧ N < (N - p).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (N - p) = (2 : ℕ) ∧ N ^ (3 : ℕ) ≤ (N - p).minFac ^ (8 : ℕ)}.card : ℝ) := by
    exact_mod_cast hF.trans hU
  linarith
