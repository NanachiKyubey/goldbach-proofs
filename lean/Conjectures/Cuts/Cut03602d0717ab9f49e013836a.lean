import Mathlib

-- Cut of L-goldbach-cut-bf922ebd830606256cf28cb4 (even-N child of
-- L-goldbach-quartic-progression-goldbach-values, route exceptions).
--
-- Bottleneck analysis (see commit message for sources): the frozen target is the
-- quartic exceptional-set bound at most C N^(3/4+eps) for even N, uniform over
-- moduli d up to a power of log N and both prescribed coprime prime residues.
-- Per discussion 5542 the arbitrary-support quartic eighth moment is still open,
-- so the small-eps regime cannot be closed by currently verified modules.
-- This cut isolates three independent closed premises:
--   child 1: the trivial large-eps regime (exponent at least 1, pure counting);
--   child 2: the small-eps modulus-one core (quartic case of Theorem 1 of the
--            source paper, restricted to even N);
--   child 3: the small-eps polylog-modulus core with prescribed residues
--            (sieve plus Weyl-sum mixed estimate, as in the parent brief).
-- The combination splits on eps >= 1/4 and then on d = 1 versus d >= 2, taking
-- the max of the two small-eps constants. This refines the adopted parent cuts
-- Cut2b10b8639224c243c3d4ea32 (modulus split) and Cutf4da92377ca82b3b0b8d98c1
-- (eps split) simultaneously for the even-N child; no existing cut of this child
-- is recorded on the desk.
--
-- child 1 zh: 当指数容差 eps 不小于 1/4 时，对偶数上界 N，坏指标个数不超过 C 乘 N 的 (3/4+eps) 次幂；此时指数至少为 1，纯计数即可，常数可取 1。
-- child 1 en: For eps at least one quarter and even N, the bad-index count is at most C times N to the power 3/4 plus eps; the exponent is at least 1, so pure counting suffices with C equal to 1.
-- child 2 zh: 当 0 小于 eps 小于 1/4 且模数 d 等于 1 时，对偶数 N，四次多项式值 2P(n) 不能表为两素数之和的坏指标个数不超过 C 乘 N 的 (3/4+eps) 次幂；这是文献定理 1 的四次结论在偶数 N 上的形式。
-- child 2 en: For eps in the open interval from 0 to one quarter and modulus d equal to 1, the number of even-N indices n where 2P(n) is not a sum of two primes is at most C times N to the power 3/4 plus eps; this is the quartic case of Theorem 1 of the source paper restricted to even N.
-- child 3 zh: 当 0 小于 eps 小于 1/4 且模数 d 至少 2 并不超过 (1+log N) 的 k 次幂时，对偶数 N 与两个既约剩余类，同余相容但不能表为指定剩余类两素数之和的坏指标个数不超过 C 乘 N 的 (3/4+eps) 次幂；需要筛法与四次 Weyl 和的混合估计，指数与阈值对 d 和两个剩余类一致。
-- child 3 en: For eps in the open interval from 0 to one quarter and modulus d at least 2 and at most (1+log N) to the power k, the number of even-N congruence-compatible indices lacking a prime pair in the two prescribed coprime residue classes is at most C times N to the power 3/4 plus eps; this needs sieve and quartic Weyl-sum mixed estimates, uniform in d and both residues.

theorem Conjectures.Cuts.Cut03602d0717ab9f49e013836a
    (h₁ : ∀ (P : Polynomial ℤ) (ε : ℝ), (1 / 4 : ℝ) ≤ ε →
      ∃ (C : ℝ), (0 : ℝ) < C ∧
        ∀ (N : ℕ), (2 : ℕ) ≤ N → N % (2 : ℕ) = (0 : ℕ) →
          ∀ (d a b : ℕ),
            have bad : ℕ → Prop := fun (n : ℕ) =>
              have m : ℤ := (2 : ℤ) * Polynomial.eval (↑n) P;
              ↑d ∣ m - ↑a - ↑b ∧ ¬∃ (p : ℕ) (q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ↑p + ↑q = m ∧ p % d = a ∧ q % d = b;
            ∀ [inst : DecidablePred bad], ↑(Finset.filter bad (Finset.Icc (1 : ℕ) N)).card ≤ C * ↑N ^ ((3 / 4 : ℝ) + ε))
    (h₂ : ∀ (P : Polynomial ℤ), P.natDegree = (4 : ℕ) → (0 : ℤ) < P.leadingCoeff →
      ∀ (ε : ℝ), (0 : ℝ) < ε → ε < (1 / 4 : ℝ) →
        ∃ (C : ℝ), (0 : ℝ) < C ∧
          ∀ (N : ℕ), (2 : ℕ) ≤ N → N % (2 : ℕ) = (0 : ℕ) →
            ∀ (d a b : ℕ), d = (1 : ℕ) → a < d → b < d → a.Coprime d → b.Coprime d →
              have bad : ℕ → Prop := fun (n : ℕ) =>
                have m : ℤ := (2 : ℤ) * Polynomial.eval (↑n) P;
                ↑d ∣ m - ↑a - ↑b ∧ ¬∃ (p : ℕ) (q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ↑p + ↑q = m ∧ p % d = a ∧ q % d = b;
              ∀ [inst : DecidablePred bad], ↑(Finset.filter bad (Finset.Icc (1 : ℕ) N)).card ≤ C * ↑N ^ ((3 / 4 : ℝ) + ε))
    (h₃ : ∀ (P : Polynomial ℤ), P.natDegree = (4 : ℕ) → (0 : ℤ) < P.leadingCoeff →
      ∀ (k : ℕ) (ε : ℝ), (0 : ℝ) < ε → ε < (1 / 4 : ℝ) →
        ∃ (C : ℝ), (0 : ℝ) < C ∧
          ∀ (N : ℕ), (2 : ℕ) ≤ N → N % (2 : ℕ) = (0 : ℕ) →
            ∀ (d a b : ℕ), (2 : ℕ) ≤ d → ↑d ≤ ((1 : ℝ) + Real.log ↑N) ^ k → a < d → b < d → a.Coprime d → b.Coprime d →
              have bad : ℕ → Prop := fun (n : ℕ) =>
                have m : ℤ := (2 : ℤ) * Polynomial.eval (↑n) P;
                ↑d ∣ m - ↑a - ↑b ∧ ¬∃ (p : ℕ) (q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ↑p + ↑q = m ∧ p % d = a ∧ q % d = b;
              ∀ [inst : DecidablePred bad], ↑(Finset.filter bad (Finset.Icc (1 : ℕ) N)).card ≤ C * ↑N ^ ((3 / 4 : ℝ) + ε)) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∀ (x8 : ℕ),                 (2 : ℕ) ≤ x8 →                   x8 % (2 : ℕ) = (0 : ℕ) →                     ∀ (x11 x12 x13 : ℕ),                       (1 : ℕ) ≤ x11 →                         ↑x11 ≤ ((1 : ℝ) + Real.log ↑x8) ^ x4 →                           x12 < x11 →                             x13 < x11 →                               x12.Coprime x11 →                                 x13.Coprime x11 →                                   have x20 : ℕ → Prop := fun (x20 : ℕ) =>                                     have x21 : ℤ := (2 : ℤ) * Polynomial.eval (↑x20) x1;                                     ↑x11 ∣ x21 - ↑x12 - ↑x13 ∧ ¬∃ (x22 : ℕ) (x23 : ℕ), Nat.Prime x22 ∧ Nat.Prime x23 ∧ ↑x22 + ↑x23 = x21 ∧ x22 % x11 = x12 ∧ x23 % x11 = x13;                                   ∀ [x21 : DecidablePred x20], ↑(Finset.filter x20 (Finset.Icc (1 : ℕ) x8)).card ≤ x7 * ↑x8 ^ ((3 / 4 : ℝ) + x5)) := by
  intro x1 hdeg hlead x4 x5 hx5
  by_cases hbig : (1 / 4 : ℝ) ≤ x5
  · obtain ⟨C, hC, h⟩ := h₁ x1 x5 hbig
    refine ⟨C, hC, ?_⟩
    intro x8 hN heven x11 x12 x13 hd hle ha hb hca hcb
    intro pred inst
    exact h x8 hN heven x11 x12 x13
  · have hsmall : x5 < (1 / 4 : ℝ) := by linarith
    obtain ⟨C2, hC2, h2⟩ := h₂ x1 hdeg hlead x5 hx5 hsmall
    obtain ⟨C3, hC3, h3⟩ := h₃ x1 hdeg hlead x4 x5 hx5 hsmall
    refine ⟨max C2 C3, lt_of_lt_of_le hC2 (le_max_left C2 C3), ?_⟩
    intro x8 hN heven x11 x12 x13 hd hle ha hb hca hcb
    intro pred inst
    have hpow : (0 : ℝ) ≤ (↑x8 : ℝ) ^ ((3 / 4 : ℝ) + x5) :=
      Real.rpow_nonneg (Nat.cast_nonneg x8) _
    by_cases hd1 : x11 = 1
    · have h := h2 x8 hN heven x11 x12 x13 hd1 ha hb hca hcb
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left C2 C3) hpow)
    · have hd2 : (2 : ℕ) ≤ x11 := by omega
      have h := h3 x8 hN heven x11 x12 x13 hd2 hle ha hb hca hcb
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_right C2 C3) hpow)