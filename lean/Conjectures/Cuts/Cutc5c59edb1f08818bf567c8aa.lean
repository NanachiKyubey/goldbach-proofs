import Mathlib

-- Reduction of the first-moment premise of the log-square window density target, in the
-- variant that carries the redundant conjunct 2 ≤ x.
--
-- Source of the idea: the three premises below, and the way they combine, follow the published
-- reduction Conjectures.Cuts.Cut3444de897060c18103f0d634 of the sibling premise (same window,
-- same weights).  That reduction reached a parent that was already full, so its premises were
-- never opened as tasks.  This file applies the same split to a parent that still accepts
-- reductions, and adds the bookkeeping for the extra conjunct.
--
-- Blocker addressed: the earlier splits of this premise keep the whole analytic statement
-- inside a single child (range splits and redundant conjuncts).  Here the one input that is
-- beyond current methods, the comparison of prime pairs with single primes inside a window of
-- length 123 (log x)^2 (premise 3), is separated from two inputs that can be proved now:
-- premise 1 is a finite verification on 2 ≤ x ≤ 16384, and premise 2 follows from the
-- Chebyshev lower bound for theta together with a count of the even integers in the window.
--
-- How they combine: for x ≥ 16384, premises 2 and 3 give a pair mass of order x (log x)^2 over
-- the window; each target n in the window is at most 493 x, so dividing by n keeps a positive
-- multiple of (log x)^2.  For 2 ≤ x ≤ 16384, premise 1 gives one represented target, whose
-- normalised weight is at least 1 / (493 * 16384), while (log x)^2 ≤ 4 x ≤ 65536.

-- child 1 zh: 有限区段：对每个实数 2 ≤ x ≤ 16384，窗口 (⌊x⌋, ⌊x + 123 (log x)²⌋] 内至少有一个整数是两个奇素数之和。
-- child 1 en: Finite range: for every real 2 ≤ x ≤ 16384 the window (⌊x⌋, ⌊x + 123 (log x)^2⌋] contains an integer that is a sum of two odd primes.
-- child 2 zh: 单素数质量：存在 c > 0，使得对每个 x ≥ 16384，窗口内偶数 n 下方奇素数 p < n 的 log p 之和的总量至少为 c x (log x)²（可由 Chebyshev 型 θ 下界推出）。
-- child 2 en: Single-prime mass: for some c > 0 and every x ≥ 16384, the sum over even n in the window of the log p over odd primes p < n is at least c x (log x)^2 (a Chebyshev-type bound).
-- child 3 zh: 素数对与单素数之比：存在 c > 0，使得对每个 x ≥ 16384，窗口内奇素数对的 log p · log q 权总和至少是上述单素数质量的 c 倍（真正开放的核心输入）。
-- child 3 en: Pairs against single primes: for some c > 0 and every x ≥ 16384, the total log p * log q weight of odd prime pairs with sum in the window is at least c times the single-prime mass (the open core).

theorem Conjectures.Cuts.Cutc5c59edb1f08818bf567c8aa
    (hSmall : ∀ (x : ℝ), (2 : ℝ) ≤ x → x ≤ (16384 : ℝ) →
      ∃ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊,
        ∃ p q : ℕ, Nat.Prime p ∧ Odd p ∧ Nat.Prime q ∧ Odd q ∧ p + q = n)
    (hPrime : ∃ c : ℝ, (0 : ℝ) < c ∧ ∀ (x : ℝ), (16384 : ℝ) ≤ x →
      c * x * Real.log x ^ (2 : ℕ) ≤
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
          ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ))
    (hPair : ∃ c : ℝ, (0 : ℝ) < c ∧ ∀ (x : ℝ), (16384 : ℝ) ≤ x →
      c * (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
        ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ)) ≤
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊,
          ∑ p ∈ (Finset.range (n + (1 : ℕ))).filter
            (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)),
            Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ (2 : ℝ) ≤ x3) := by
  intro R
  obtain ⟨c₁, hc₁, hMass⟩ := hPrime
  obtain ⟨c₂, hc₂, hRatio⟩ := hPair
  refine ⟨min (c₁ * c₂ / 493) (1 / (493 * 16384 * 65536)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro x hx h W
  refine ⟨?_, hx⟩
  have hxpos : (0 : ℝ) < x := by linarith
  -- (log x)^2 ≤ 4 x, from log t ≤ t at t = sqrt x.
  have hlogsq : Real.log x ^ (2 : ℕ) ≤ 4 * x := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos hs).trans (by linarith)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have hsq : Real.sqrt x ^ (2 : ℕ) = x := Real.sq_sqrt hxpos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      norm_num
    have h3 : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc Real.log x ^ (2 : ℕ) ≤ (2 * Real.sqrt x) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h3 2
      _ = 4 * Real.sqrt x ^ (2 : ℕ) := by ring
      _ = 4 * x := by rw [Real.sq_sqrt hxpos.le]
  have hh0 : (0 : ℝ) ≤ h := by positivity
  -- The unnormalised pair weight of a target.
  let conv : ℕ → ℝ := fun n =>
    ∑ p ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
  have hterm0 : ∀ (n k : ℕ), k ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)) →
      0 ≤ Real.log (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) := by
    intro n k hk
    obtain ⟨_, hkP, _, hnkP, _⟩ := Finset.mem_filter.mp hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkP.one_lt.le
    have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnkP.one_lt.le
    exact mul_nonneg (Real.log_nonneg hk1) (Real.log_nonneg hnk1)
  have hconv0 : ∀ n : ℕ, 0 ≤ conv n := fun n => Finset.sum_nonneg (hterm0 n)
  have hR0 : ∀ n : ℕ, 0 ≤ R n := fun n => by
    dsimp only [R]
    exact div_nonneg (hconv0 n) (Nat.cast_nonneg n)
  -- Every target in the window is positive and at most 493 x.
  have hWbound : ∀ n ∈ W, 0 < (n : ℝ) ∧ (n : ℝ) ≤ 493 * x := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have hlow : x < (n : ℝ) := Nat.lt_of_floor_lt hlo
    have hup : (n : ℝ) ≤ x + 123 * h :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    refine ⟨by linarith, ?_⟩
    dsimp only [h] at hup
    linarith
  rcases le_or_gt (16384 : ℝ) x with hbig | hsmall
  · -- Large x: premises 2 and 3, then divide each target by at most 493 x.
    have hpairs : c₁ * c₂ * x * h ≤ ∑ n ∈ W, conv n := by
      calc c₁ * c₂ * x * h = c₂ * (c₁ * x * h) := by ring
        _ ≤ c₂ * ∑ n ∈ W.filter Even,
              ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p),
                Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left (hMass x hbig) hc₂.le
        _ ≤ ∑ n ∈ W, conv n := hRatio x hbig
    have hdiv : (∑ n ∈ W, conv n) / (493 * x) ≤ ∑ n ∈ W, R n := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hnpos, hn493⟩ := hWbound n hn
      dsimp only [R]
      exact div_le_div_of_nonneg_left (hconv0 n) hnpos hn493
    have hmain : (c₁ * c₂ / 493) * h ≤ ∑ n ∈ W, R n := by
      calc (c₁ * c₂ / 493) * h = (c₁ * c₂ * x * h) / (493 * x) := by
            field_simp
        _ ≤ (∑ n ∈ W, conv n) / (493 * x) :=
            div_le_div_of_nonneg_right hpairs (by positivity)
        _ ≤ ∑ n ∈ W, R n := hdiv
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hh0).trans hmain
  · -- Small x: premise 1 gives one represented target, and (log x)^2 ≤ 65536.
    obtain ⟨n, hnW, p, q, hpP, hpO, hqP, hqO, hpq⟩ := hSmall x hx hsmall.le
    have hodd3 : ∀ r : ℕ, Nat.Prime r → Odd r → (3 : ℝ) ≤ (r : ℝ) := by
      intro r hrP hrO
      have h2 := hrP.two_le
      have hne : r ≠ 2 := by
        rintro rfl
        rcases hrO with ⟨k, hk⟩
        omega
      exact_mod_cast (show 3 ≤ r by omega)
    have hlog3 : 1 ≤ Real.log 3 := by
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa using Real.log_le_log (Real.exp_pos 1) hexp.le
    have hlogp : 1 ≤ Real.log (p : ℝ) :=
      hlog3.trans (Real.log_le_log (by norm_num) (hodd3 p hpP hpO))
    have hlogq : 1 ≤ Real.log (q : ℝ) :=
      hlog3.trans (Real.log_le_log (by norm_num) (hodd3 q hqP hqO))
    have hnp : n - p = q := by omega
    have hpmem : p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpP, hpO, ?_⟩
      rw [hnp]
      exact ⟨hqP, hqO⟩
    have hconv1 : 1 ≤ conv n := by
      have hsingle : Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) ≤ conv n :=
        Finset.single_le_sum
          (f := fun (k : ℕ) => Real.log (k : ℝ) * Real.log ((n - k : ℕ) : ℝ))
          (hterm0 n) hpmem
      have hprod : 1 ≤ Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) := by
        rw [hnp]
        nlinarith only [hlogp, hlogq]
      exact hprod.trans hsingle
    obtain ⟨hnpos, hn493⟩ := hWbound n hnW
    have hncap : (n : ℝ) ≤ 493 * 16384 := hn493.trans (by linarith)
    have hRn : 1 / (493 * 16384) ≤ R n := by
      dsimp only [R]
      calc (1 : ℝ) / (493 * 16384) ≤ 1 / (n : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hnpos hncap
        _ ≤ conv n / (n : ℝ) := div_le_div_of_nonneg_right hconv1 hnpos.le
    have hWsum : 1 / (493 * 16384) ≤ ∑ m ∈ W, R m :=
      hRn.trans (Finset.single_le_sum (fun m _ => hR0 m) hnW)
    have hhcap : h ≤ 65536 := by
      dsimp only [h]
      linarith
    calc min (c₁ * c₂ / 493) (1 / (493 * 16384 * 65536)) * h
        ≤ (1 / (493 * 16384 * 65536)) * 65536 :=
          mul_le_mul (min_le_right _ _) hhcap hh0 (by positivity)
      _ = 1 / (493 * 16384) := by norm_num
      _ ≤ ∑ m ∈ W, R m := hWsum
