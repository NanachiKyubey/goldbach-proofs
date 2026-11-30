import Mathlib

/-!
Cut of the explicit lower Mertens bound on 10^15 < x:
  log log x + B - 2.964e-6 / log x ≤ sum of 1/p over primes p below ceil x.

Published input (child 1): C. Axler, New estimates for some functions defined over primes,
Integers 18 (2018), paper A52, Proposition 7, left-hand inequality:
  sum over p ≤ x of 1/p - log log x - B ≥ -1/(20 log^3 x) - 3/(16 log^4 x)  for every x > 1.
Axler verifies the range below 19035709163 at the points p_{n+1} with the sum over k ≤ n,
which is exactly the strict-sum form (primes below ceil x) used here; above that range the
bound comes from (5.4) with Theorem 1 of the same paper.  Child 1 records this inequality on
the part of the range where it is needed, log x > 132.

Elementary step (inside the proof): for L = log x ≥ 132 one has
  1/(20 L^3) + 3/(16 L^4) ≤ 2.964e-6 / L,
since 2.964e-6 * 320 * L^3 ≥ 16 L + 60 there.  So Axler settles every x with log x > 132.

Residual (child 2): the band 10^15 < x with log x ≤ 132, where the target error 2.964e-6/log x
is smaller than Axler's error term and the sqrt-strength theta input up to 10^19 together with
explicit epsilon tables beyond 10^19 is still needed.
-/

-- child 1 zh: Axler 2018（Integers 18, A52, 命题 7 左侧不等式，对所有 x > 1 成立）在 log x > 132 的部分：log log x + B − 1/(20 log³x) − 3/(16 log⁴x) 不超过小于 ⌈x⌉ 的素数的倒数和。
-- child 1 en: Axler 2018 (Integers 18, paper A52, Proposition 7, left-hand inequality, valid for every x > 1) on the needed part log x > 132: log log x + B - 1/(20 log^3 x) - 3/(16 log^4 x) is at most the sum of 1/p over primes p below ceil x.
-- child 2 zh: 剩余带：10^15 < x 且 log x ≤ 132 时，log log x + B − 2.964e-6/log x 不超过小于 ⌈x⌉ 的素数的倒数和。
-- child 2 en: Residual band: for 10^15 < x with log x ≤ 132, log log x + B - 2.964e-6/log x is at most the sum of 1/p over primes p below ceil x.

theorem Conjectures.Cuts.Cutb112cdc115206f80f38ce0ca
    (hAxler : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (132 : ℝ) < Real.log x →
        Real.log (Real.log x) + M0 - 1 / (20 * Real.log x ^ 3) - 3 / (16 * Real.log x ^ 4) ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hBand : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 15 < x → Real.log x ≤ 132 →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  dsimp only at hAxler hBand ⊢
  intro x hx
  by_cases hL : Real.log x ≤ 132
  · exact hBand x hx hL
  · have hL' : (132 : ℝ) < Real.log x := lt_of_not_ge hL
    have hA := hAxler x hL'
    set L := Real.log x with hLdef
    have hLpos : 0 < L := lt_trans (by norm_num) hL'
    have key : 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) ≤ 2964e-9 / L := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hLpos]
      have hL2 : (17424 : ℝ) ≤ L ^ 2 := by nlinarith
      have hL3 : (17424 : ℝ) * L ≤ L ^ 3 := by nlinarith
      have hL4 : 0 < L ^ 4 := by positivity
      have hcore : 16 * L + 60 ≤ 2964e-9 * 320 * L ^ 3 := by nlinarith
      have e1 : (1 * (16 * L ^ 4) + 20 * L ^ 3 * 3) * L = (16 * L + 60) * L ^ 4 := by ring
      rw [e1]
      have e2 : 2964e-9 * (20 * L ^ 3 * (16 * L ^ 4)) = (2964e-9 * 320 * L ^ 3) * L ^ 4 := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right hcore hL4.le
    linarith
