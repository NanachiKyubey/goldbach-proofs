import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- child 1 zh: 在有限区段 2 ≤ x ≤ 16384 内，每个对数平方短窗都至少含有一个可写成两奇素数之和的整数。
-- child 1 en: On the finite range 2 ≤ x ≤ 16384, every log-square window contains at least one sum of two odd primes.
-- child 2 zh: 对充分大起点 16384 ≤ x，窗内偶目标下方的奇素数对数加权和总量至少为 c x (log x)²。
-- child 2 en: For 16384 ≤ x, the total odd-prime Chebyshev mass below even targets in the window is at least c x (log x)^2.
-- child 3 zh: 对 16384 ≤ x，窗内未归一化的奇素数对对数权和总量至少占上述一维素数窗总量的固定正比例。
-- child 3 en: For 16384 ≤ x, the unnormalized odd-prime-pair logarithmic sum over the window is at least a fixed positive fraction of the 1-prime window mass.

theorem Conjectures.Cuts.Cut3444de897060c18103f0d634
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
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7) := by
  intro R
  obtain ⟨c₁, hc₁, hPrimeMass⟩ := hPrime
  obtain ⟨c₂, hc₂, hPairMass⟩ := hPair
  let a : ℝ := min (c₁ * c₂ / 493) (1 / (493 * 16384 * 65536))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨a, ha, ?_⟩
  intro x hx h W
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_sq_le : Real.log x ^ (2 : ℕ) ≤ 4 * x := by
    have hxpos : 0 < x := by linarith
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos hspos).trans (by linarith)
    have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have hsq : Real.sqrt x ^ (2 : ℕ) = x := Real.sq_sqrt hxpos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      norm_num
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc
      Real.log x ^ (2 : ℕ) ≤ (2 * Real.sqrt x) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 2
      _ = 4 * Real.sqrt x ^ (2 : ℕ) := by ring
      _ = 4 * x := by rw [Real.sq_sqrt hxpos.le]
  let conv : ℕ → ℝ := fun n =>
    ∑ p ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
  have hconv_nonneg (n : ℕ) : 0 ≤ conv n := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨_, hpPrime, _, hqPrime, _⟩ := Finset.mem_filter.mp hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.one_lt.le
    have hq1 : (1 : ℝ) ≤ ((n - p : ℕ) : ℝ) := by exact_mod_cast hqPrime.one_lt.le
    exact mul_nonneg (Real.log_nonneg hp1) (Real.log_nonneg hq1)
  have hR_nonneg (n : ℕ) : 0 ≤ R n := by
    dsimp [R]
    exact div_nonneg (hconv_nonneg n) (Nat.cast_nonneg n)
  have hmem_bounds (n : ℕ) (hn : n ∈ W) : 0 < (n : ℝ) ∧ (n : ℝ) ≤ 493 * x := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have hlow : x < (n : ℝ) := Nat.lt_of_floor_lt hlo
    have hnpos : 0 < (n : ℝ) := lt_trans (by linarith) hlow
    have hhle : (n : ℝ) ≤ x + 123 * h :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    have h493 : (n : ℝ) ≤ 493 * x := by
      dsimp [h] at hhle
      linarith [hlog_sq_le]
    exact ⟨hnpos, h493⟩
  by_cases hbig : (16384 : ℝ) ≤ x
  · have hm1 := hPrimeMass x hbig
    have hm2 := hPairMass x hbig
    have hconvSum : c₁ * c₂ * x * h ≤ ∑ n ∈ W, conv n := by
      calc
        c₁ * c₂ * x * h = c₂ * (c₁ * x * h) := by ring
        _ ≤ c₂ * ∑ n ∈ W.filter Even,
            ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left hm1 hc₂.le
        _ ≤ ∑ n ∈ W, conv n := hm2
    have hterm (n : ℕ) (hn : n ∈ W) : conv n / (493 * x) ≤ R n := by
      obtain ⟨hnpos, h493⟩ := hmem_bounds n hn
      dsimp only [R]
      exact div_le_div_of_nonneg_left (hconv_nonneg n) hnpos h493
    have hsum_R : (∑ n ∈ W, conv n) / (493 * x) ≤ ∑ n ∈ W, R n := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hmain : (c₁ * c₂ / 493) * h ≤ ∑ n ∈ W, R n := by
      have hxpos : 0 < x := by linarith
      calc
        (c₁ * c₂ / 493) * h = (c₁ * c₂ * x * h) / (493 * x) := by
          field_simp [hxpos.ne']
        _ ≤ (∑ n ∈ W, conv n) / (493 * x) :=
          div_le_div_of_nonneg_right hconvSum (by positivity)
        _ ≤ ∑ n ∈ W, R n := hsum_R
    have ha_le : a ≤ c₁ * c₂ / 493 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right ha_le (by positivity : 0 ≤ h)).trans hmain
  · have hxle : x ≤ 16384 := le_of_not_ge hbig
    obtain ⟨n, hnW, p, q, hpPrime, hpOdd, hqPrime, hqOdd, hpq⟩ := hSmall x hx hxle
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have h2 := hpPrime.two_le
      have hp2 : p ≠ 2 := by
        intro h
        subst h
        rcases hpOdd with ⟨k, hk⟩
        omega
      exact_mod_cast (show 3 ≤ p by omega)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have h2 := hqPrime.two_le
      have hq2 : q ≠ 2 := by
        intro h
        subst h
        rcases hqOdd with ⟨k, hk⟩
        omega
      exact_mod_cast (show 3 ≤ q by omega)
    have hlog3 : 1 ≤ Real.log 3 := by
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hle := Real.log_le_log (Real.exp_pos 1) hexp.le
      simpa using hle
    have hlogp : 1 ≤ Real.log (p : ℝ) := hlog3.trans (Real.log_le_log (by norm_num) hp3)
    have hlogq : 1 ≤ Real.log (q : ℝ) := hlog3.trans (Real.log_le_log (by norm_num) hq3)
    have hp_mem : p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPrime, hpOdd, ?_⟩
      simpa [show n - p = q by omega] using And.intro hqPrime hqOdd
    have hconv_ge : 1 ≤ conv n := by
      have hsingle : Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) ≤ conv n :=
        Finset.single_le_sum (f := fun (k : ℕ) => Real.log (k : ℝ) * Real.log ((n - k : ℕ) : ℝ))
          (fun k hk => by
            obtain ⟨_, hkP, _, hnkP, _⟩ := Finset.mem_filter.mp hk
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkP.one_lt.le
            have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnkP.one_lt.le
            exact mul_nonneg (Real.log_nonneg hk1) (Real.log_nonneg hnk1))
          hp_mem
      have hprod : 1 ≤ Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) := by
        rw [show n - p = q by omega]
        nlinarith only [hlogp, hlogq]
      exact hprod.trans hsingle
    obtain ⟨hnpos, hn493⟩ := hmem_bounds n hnW
    have hn_cap : (n : ℝ) ≤ 493 * 16384 := hn493.trans (by linarith)
    have hRn_ge : 1 / (493 * 16384) ≤ R n := by
      dsimp only [R]
      calc
        1 / (493 * 16384) ≤ 1 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hnpos hn_cap
        _ ≤ conv n / (n : ℝ) :=
          div_le_div_of_nonneg_right hconv_ge hnpos.le
    have hW_ge : 1 / (493 * 16384) ≤ ∑ m ∈ W, R m :=
      hRn_ge.trans (Finset.single_le_sum (fun m _ => hR_nonneg m) hnW)
    have hh_cap : h ≤ 65536 := by
      dsimp [h]
      linarith [hlog_sq_le]
    have ha_le : a ≤ 1 / (493 * 16384 * 65536) := min_le_right _ _
    calc
      a * h ≤ (1 / (493 * 16384 * 65536)) * 65536 :=
        mul_le_mul ha_le hh_cap (by positivity) (by positivity)
      _ = 1 / (493 * 16384) := by norm_num
      _ ≤ ∑ m ∈ W, R m := hW_ge
