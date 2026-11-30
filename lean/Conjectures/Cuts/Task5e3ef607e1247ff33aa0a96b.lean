import Mathlib

-- Single-prime mass premise of the log-square window reduction
-- Conjectures.Cuts.Cutc5c59edb1f08818bf567c8aa: for every x ≥ 16384 the sum, over the even
-- integers n of the window (⌊x⌋, ⌊x + 123 (log x)^2⌋], of the log p over odd primes p < n
-- is at least x (log x)^2.  The constant can be taken to be 1.
--
-- Method.  Write N = ⌊x⌋ and L = (log x)^2.
-- (1) Chebyshev: Mathlib gives theta(N) ≥ N log 2 - log (N + 1) - 2 sqrt N log N.  For
--     N ≥ 16384 = 128^2 one has log N ≤ 14 log 2 - 2 + sqrt N / 64, and this yields
--     theta(N) ≥ N / 2 + log 2.
-- (2) Every n > N satisfies: the sum of log p over odd primes p < n is at least
--     theta(N) - log 2 ≥ N / 2, because the primes up to N are the odd primes below n
--     together with at most the prime 2.
-- (3) The window contains at least ⌊123 L⌋ / 2 even integers (the doubles of the integers of
--     (N / 2, M / 2]), which is at least 60 L because L ≥ 1.
-- (4) Hence the double sum is at least 60 L * N / 2 = 30 L N ≥ x L, as N ≥ x - 1.

private theorem thetaHalfLower (N : ℕ) (hN : 16384 ≤ N) :
    (N : ℝ) / 2 + Real.log 2 ≤ Chebyshev.theta (N : ℝ) := by
  have hge := Chebyshev.theta_ge N
  have hNr : (16384 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hs128 : (128 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hspos : (0 : ℝ) < Real.sqrt (N : ℝ) := by linarith
  have hss : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hlog2u : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2l : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- log N ≤ 14 log 2 - 2 + sqrt N / 64.
  have hlogN : Real.log (N : ℝ) ≤ 14 * Real.log 2 - 2 + Real.sqrt (N : ℝ) / 64 := by
    have h1 : Real.log (Real.sqrt (N : ℝ) / 128) ≤ Real.sqrt (N : ℝ) / 128 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      conv_lhs => rw [← hss]
      rw [Real.log_mul hspos.ne' hspos.ne']
      ring
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h3 : Real.log (Real.sqrt (N : ℝ) / 128) =
        Real.log (Real.sqrt (N : ℝ)) - Real.log 128 :=
      Real.log_div hspos.ne' (by norm_num)
    linarith
  -- log (N + 1) ≤ log 2 + log N.
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + Real.log (N : ℝ) := by
    rw [← Real.log_mul (by norm_num) hNpos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogNnum : Real.log (N : ℝ) ≤ 7.7040605312 + Real.sqrt (N : ℝ) / 64 := by linarith
  have hprod : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (7.7040605312 + Real.sqrt (N : ℝ) / 64) :=
    mul_le_mul_of_nonneg_left hlogNnum (by positivity)
  have hexpand : 2 * Real.sqrt (N : ℝ) * (7.7040605312 + Real.sqrt (N : ℝ) / 64) =
      15.4081210624 * Real.sqrt (N : ℝ) + (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / 32 := by
    ring
  have hlin : 128 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right hs128 hspos.le
    linarith
  have hNlog : (0.6931471803 : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hlog2l.le hNpos.le
    linarith
  rw [hss] at hexpand
  linarith

theorem Conjectures.Cuts.Task5e3ef607e1247ff33aa0a96b :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℝ), (16384 : ℝ) ≤ x2 → x1 * x2 * Real.log x2 ^ (2 : ℕ) ≤ ∑ x4 ∈ Finset.Ioc ⌊x2⌋₊ ⌊x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)⌋₊ with Even x4, ∑ x5 ∈ Finset.range x4 with Nat.Prime x5 ∧ Odd x5, Real.log (↑x5 : ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN : 16384 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hNgt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  -- (log x)^2 ≥ 1.
  have hlog1 : 1 ≤ Real.log x := by
    have hexp : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hexp
  have hL1 : (1 : ℝ) ≤ Real.log x ^ (2 : ℕ) := one_le_pow₀ hlog1
  have hL0 : (0 : ℝ) ≤ Real.log x ^ (2 : ℕ) := by linarith
  -- Step (2): each inner sum is at least N / 2.
  have hinner : ∀ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
      (⌊x⌋₊ : ℝ) / 2 ≤
        ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ) := by
    intro n hn
    have hNn : ⌊x⌋₊ < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have htheta : Chebyshev.theta (⌊x⌋₊ : ℝ) =
        ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range]
    have hsub : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆
        insert 2 ((Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p)) := by
      intro p hp
      obtain ⟨hpr, hpP⟩ := Finset.mem_filter.mp hp
      have hplt : p < ⌊x⌋₊ + 1 := Finset.mem_range.mp hpr
      rcases hpP.eq_two_or_odd' with h2 | hodd
      · rw [h2]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpP, hodd⟩)
    have hnot : (2 : ℕ) ∉ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p) := by
      intro hmem
      have hodd2 : Odd 2 := (Finset.mem_filter.mp hmem).2.2
      exact absurd hodd2 (by decide)
    have hsplit : ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
        Real.log 2 +
          ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ) := by
      calc ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ p ∈ insert 2 ((Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p)),
              Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun p _ _ => Real.log_natCast_nonneg p)
        _ = Real.log 2 +
              ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p),
                Real.log (p : ℝ) := by
            rw [Finset.sum_insert hnot]
            norm_num
    have hlow := thetaHalfLower ⌊x⌋₊ hN
    linarith
  -- Step (3): the window contains at least 60 (log x)^2 even integers.
  have hcard : 60 * Real.log x ^ (2 : ℕ) ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card : ℝ) := by
    have hK : ⌊x⌋₊ + ⌊(123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ≤
        ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ := by
      apply Nat.le_floor
      push_cast
      have h1 := Nat.floor_le hx0
      have h2 := Nat.floor_le
        (show (0 : ℝ) ≤ (123 : ℝ) * Real.log x ^ (2 : ℕ) by positivity)
      linarith
    have hKr : (123 : ℝ) * Real.log x ^ (2 : ℕ) <
        (⌊(123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsubset : (Finset.Ioc (⌊x⌋₊ / 2)
        (⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ / 2)).image (fun k => 2 * k) ⊆
        (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
      intro a b hab
      have : 2 * a = 2 * b := hab
      omega
    have hcardimg : ((Finset.Ioc (⌊x⌋₊ / 2)
        (⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ / 2)).image (fun k => 2 * k)).card =
        ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ / 2 - ⌊x⌋₊ / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Ioc]
    have hle : ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ / 2 - ⌊x⌋₊ / 2 ≤
        ((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card := by
      rw [← hcardimg]
      exact Finset.card_le_card hsubset
    have hnat : ⌊(123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ ≤
        2 * ((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card + 1 := by
      omega
    have hcast : (⌊(123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊ : ℝ) ≤
        2 * (((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card : ℝ)
          + 1 := by
      exact_mod_cast hnat
    linarith
  -- Step (4): combine.
  have hNx : x ≤ 30 * (⌊x⌋₊ : ℝ) := by linarith
  have hN0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) / 2 := by positivity
  calc 1 * x * Real.log x ^ (2 : ℕ)
      ≤ (60 * Real.log x ^ (2 : ℕ)) * ((⌊x⌋₊ : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_right hNx hL0
        linarith
    _ ≤ (((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card : ℝ) *
          ((⌊x⌋₊ : ℝ) / 2) := mul_le_mul_of_nonneg_right hcard hN0
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even).card •
          ((⌊x⌋₊ : ℝ) / 2) := by rw [nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
          ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ hinner
