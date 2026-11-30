import Mathlib

/-
# Basic facts about the prime logarithmic weight and its additive self-convolution

The weight is `w k = log k` on primes and `0` elsewhere, and
`conv u v n = sum over k in range (n + 1) of u k * v (n - k)`.

Everything here is elementary (pointwise positivity, a single-term bound, the
vanishing criterion in terms of prime pairs, and two upper bounds), so the module
depends on Mathlib only and is meant to be reused by any task that manipulates
the prime weight. It proves nothing about the Goldbach conjecture itself: the
statements only relate the weight to its own convolution.
-/

namespace Conjectures.Goldbach.PrimeWeightBasics_aux

/-- The prime logarithmic weight: `log k` on primes, `0` elsewhere. -/
noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- Additive convolution of two weights at `n`. -/
noncomputable def conv (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))

/-- On a prime the weight is the logarithm. -/
theorem w_of_prime {k : ℕ} (h : Nat.Prime k) : w k = Real.log (k : ℝ) := by
  simp [w, h]

/-- Off the primes the weight vanishes. -/
theorem w_eq_zero_of_not_prime {k : ℕ} (h : ¬ Nat.Prime k) : w k = 0 := by
  simp [w, h]

/-- The weight is strictly positive on primes. -/
theorem w_pos_of_prime {k : ℕ} (h : Nat.Prime k) : 0 < w k := by
  rw [w_of_prime h]
  exact Real.log_pos (by exact_mod_cast h.one_lt)

/-- The weight is non-negative everywhere. -/
theorem w_nonneg (k : ℕ) : 0 ≤ w k := by
  by_cases h : Nat.Prime k
  · exact (w_pos_of_prime h).le
  · rw [w_eq_zero_of_not_prime h]

theorem w_zero : w 0 = 0 := w_eq_zero_of_not_prime Nat.not_prime_zero

theorem w_one : w 1 = 0 := w_eq_zero_of_not_prime Nat.not_prime_one

theorem w_two : w 2 = Real.log 2 := by
  rw [w_of_prime Nat.prime_two]
  norm_num

/-- On a prime the weight is at most the logarithm (in fact equal to it). -/
theorem w_le_log {k : ℕ} (h : Nat.Prime k) : w k ≤ Real.log (k : ℝ) :=
  (w_of_prime h).le

/-- Uniform bound by the logarithm of the cut-off. -/
theorem abs_w_le_log {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    |w k| ≤ Real.log (n : ℝ) := by
  rw [abs_of_nonneg (w_nonneg k)]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases h : Nat.Prime k
  · rw [w_of_prime h]
    exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk)
  · rw [w_eq_zero_of_not_prime h]
    exact hlog

/-- The weight is bounded by the logarithm at every index, prime or not. -/
theorem w_le_log_all (k : ℕ) : w k ≤ Real.log (k : ℝ) := by
  by_cases h : Nat.Prime k
  · exact w_le_log h
  · rw [w_eq_zero_of_not_prime h]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hk)

/-- The convolution of two non-negative weights is non-negative. -/
theorem conv_nonneg_of_nonneg {u v : ℕ → ℝ} (n : ℕ) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    0 ≤ conv u v n := by
  unfold conv
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hu k) (hv (n - k)))

/-- A single non-negative term is bounded by the whole convolution. -/
theorem term_le_conv_of_nonneg {u v : ℕ → ℝ} {n p : ℕ} (hp : p ≤ n)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    u p * v (n - p) ≤ conv u v n := by
  unfold conv
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hu k) (hv (n - k)))
    (Finset.mem_range.mpr (by omega))

/-- The self-convolution of the prime weight is non-negative. -/
theorem conv_nonneg (n : ℕ) : 0 ≤ conv w w n :=
  conv_nonneg_of_nonneg n w_nonneg w_nonneg

/-- A single term of the self-convolution is bounded by the whole sum. -/
theorem term_le_conv {n p : ℕ} (hp : p ≤ n) : w p * w (n - p) ≤ conv w w n :=
  term_le_conv_of_nonneg hp w_nonneg w_nonneg

/-- A prime pair at `n` makes the self-convolution strictly positive. -/
theorem conv_pos_of_pair {n p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p + q = n) :
    0 < conv w w n := by
  have hle : w p * w (n - p) ≤ conv w w n := term_le_conv (by omega)
  have hq' : n - p = q := by omega
  have hpos : 0 < w p * w (n - p) := by
    rw [hq']
    exact mul_pos (w_pos_of_prime hp) (w_pos_of_prime hq)
  linarith

/-- Quantitative form of `conv_pos_of_pair`: the product of the two logarithms
is bounded by the self-convolution. -/
theorem log_mul_log_le_conv {n p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p + q = n) :
    Real.log (p : ℝ) * Real.log (q : ℝ) ≤ conv w w n := by
  have hle : w p * w (n - p) ≤ conv w w n := term_le_conv (by omega)
  have hq' : n - p = q := by omega
  rw [hq', w_of_prime hp, w_of_prime hq] at hle
  exact hle

/-- The self-convolution vanishes exactly when `n` has no prime pair. -/
theorem conv_eq_zero_iff (n : ℕ) :
    conv w w n = 0 ↔ ∀ p ≤ n, ¬(Nat.Prime p ∧ Nat.Prime (n - p)) := by
  constructor
  · intro hz p hp hpair
    have hle : w p * w (n - p) ≤ conv w w n := term_le_conv hp
    have hpos : 0 < w p * w (n - p) :=
      mul_pos (w_pos_of_prime hpair.1) (w_pos_of_prime hpair.2)
    linarith
  · intro hno
    unfold conv
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    by_cases h : Nat.Prime k
    · have h2 : ¬ Nat.Prime (n - k) := fun hq => hno k hk' ⟨h, hq⟩
      rw [w_eq_zero_of_not_prime h2, mul_zero]
    · rw [w_eq_zero_of_not_prime h, zero_mul]

/-- Cauchy-Schwarz with the reflected weight: the self-convolution is bounded by
the sum of the squares of the weight. -/
theorem conv_le_sum_sq (n : ℕ) :
    conv w w n ≤ Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) := by
  have hcs : (conv w w n) ^ 2 ≤
      (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) *
        (Finset.sum (Finset.range (n + 1)) (fun k => (w (n - k)) ^ 2)) := by
    unfold conv
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) w (fun k => w (n - k))
  have hrefl : Finset.sum (Finset.range (n + 1)) (fun k => (w (n - k)) ^ 2) =
      Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) := by
    have h := Finset.sum_range_reflect (fun k => (w k) ^ 2) (n + 1)
    simpa only [Nat.add_sub_cancel] using h
  rw [hrefl] at hcs
  have hS : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases h : conv w w n ≤ Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)
  · exact h
  · exfalso
    have hlt : Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) < conv w w n :=
      lt_of_not_ge h
    have hsq : (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) *
        (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) < conv w w n * conv w w n :=
      mul_self_lt_mul_self hS hlt
    have hcs' : conv w w n * conv w w n ≤
        (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) *
          (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) := by
      simpa only [sq] using hcs
    linarith

/-- Crude uniform upper bound: each of the `n + 1` terms is at most `(log n)^2`. -/
theorem conv_le_nat_mul_log_sq {n : ℕ} (hn : 1 ≤ n) :
    conv w w n ≤ ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
  have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hterm : ∀ k ∈ Finset.range (n + 1), w k * w (n - k) ≤ (Real.log (n : ℝ)) ^ 2 := by
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hA : w k ≤ Real.log (n : ℝ) := (le_abs_self _).trans (abs_w_le_log hn hk')
    have hB : w (n - k) ≤ Real.log (n : ℝ) :=
      (le_abs_self _).trans (abs_w_le_log hn (by omega))
    have hmul : w k * w (n - k) ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul hA hB (w_nonneg (n - k)) hnn
    simpa only [sq] using hmul
  calc conv w w n = Finset.sum (Finset.range (n + 1)) (fun k => w k * w (n - k)) := rfl
    _ ≤ Finset.sum (Finset.range (n + 1)) (fun _ => (Real.log (n : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
        simp [Nat.cast_add, Nat.cast_one, nsmul_eq_mul]

end Conjectures.Goldbach.PrimeWeightBasics_aux

/-- Bundle of the basic facts about the prime logarithmic weight `w` and its
additive self-convolution `conv`, with the definitions written out. -/
theorem Conjectures.Goldbach.PrimeWeightBasics :
    let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let conv : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun u v n =>
      Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
    (∀ k : ℕ, ¬ Nat.Prime k → w k = 0) ∧
      (∀ k : ℕ, Nat.Prime k → 0 < w k) ∧
      (∀ k : ℕ, 0 ≤ w k) ∧
      w 0 = 0 ∧ w 1 = 0 ∧ w 2 = Real.log 2 ∧
      (∀ k : ℕ, Nat.Prime k → w k ≤ Real.log (k : ℝ)) ∧
      (∀ n k : ℕ, 1 ≤ n → k ≤ n → |w k| ≤ Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 0 ≤ conv w w n) ∧
      (∀ n p : ℕ, p ≤ n → w p * w (n - p) ≤ conv w w n) ∧
      (∀ n p q : ℕ, Nat.Prime p → Nat.Prime q → p + q = n → 0 < conv w w n) ∧
      (∀ n p q : ℕ, Nat.Prime p → Nat.Prime q → p + q = n →
        Real.log (p : ℝ) * Real.log (q : ℝ) ≤ conv w w n) ∧
      (∀ n : ℕ, conv w w n = 0 ↔ ∀ p ≤ n, ¬(Nat.Prime p ∧ Nat.Prime (n - p))) ∧
      (∀ n : ℕ, conv w w n ≤ Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) := by
  dsimp only
  refine ⟨fun k hk => Conjectures.Goldbach.PrimeWeightBasics_aux.w_eq_zero_of_not_prime hk,
    fun k hk => Conjectures.Goldbach.PrimeWeightBasics_aux.w_pos_of_prime hk,
    fun k => Conjectures.Goldbach.PrimeWeightBasics_aux.w_nonneg k,
    Conjectures.Goldbach.PrimeWeightBasics_aux.w_zero,
    Conjectures.Goldbach.PrimeWeightBasics_aux.w_one,
    Conjectures.Goldbach.PrimeWeightBasics_aux.w_two,
    fun k hk => Conjectures.Goldbach.PrimeWeightBasics_aux.w_le_log hk,
    fun n k hn hk => Conjectures.Goldbach.PrimeWeightBasics_aux.abs_w_le_log hn hk,
    fun n => Conjectures.Goldbach.PrimeWeightBasics_aux.conv_nonneg n,
    fun n p hp => Conjectures.Goldbach.PrimeWeightBasics_aux.term_le_conv hp,
    fun n p q hp hq h => Conjectures.Goldbach.PrimeWeightBasics_aux.conv_pos_of_pair hp hq h,
    fun n p q hp hq h => Conjectures.Goldbach.PrimeWeightBasics_aux.log_mul_log_le_conv hp hq h,
    fun n => Conjectures.Goldbach.PrimeWeightBasics_aux.conv_eq_zero_iff n,
    fun n => Conjectures.Goldbach.PrimeWeightBasics_aux.conv_le_sum_sq n⟩
