import GBLinnikDyadicVertical
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Pi.Bounds

open Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicParameters
open GBLinnikDyadicVertical (width)

def pad : ℝ := 32*Real.pi/(6/5)

def core (Y d : ℝ) (k : ℕ) : ℝ := 2*Real.pi*Y*width k d

def window (Y d : ℝ) (k : ℕ) : ℝ := core Y d k + pad

theorem pad_ge : 60 ≤ pad := by
  unfold pad
  linarith [Real.pi_gt_three]

theorem window_ge {Y d : ℝ} (hY : 0≤Y) (hd : 0≤d) (k : ℕ) :
    60≤window Y d k := by
  unfold window
  exact pad_ge.trans (le_add_of_nonneg_left (by unfold core width; positivity))

theorem core_mul (Y d : ℝ) (k : ℕ) : (2:ℝ)^k*core Y d k = 2*Real.pi*Y*d := by
  have h : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [← mul_pow]; norm_num
  unfold core width
  linear_combination (2*Real.pi*Y*d)*h

theorem core_sum (Y d : ℝ) (n : ℕ) :
    (∑ k ∈ range n, (2:ℝ)^k*core Y d k) = n*(2*Real.pi*Y*d) := by
  simp [core_mul]

theorem window_le {Y d : ℝ} (hY : 0≤Y) (hd : 0≤d) (k : ℕ) :
    window Y d k ≤ 2*Real.pi*Y*d+pad := by
  have h : (1/2:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold window core width
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hd h) (show 0≤2*Real.pi*Y by positivity)) le_rfl

/-- Exact total reduced-numerator multiplicity across k = 0,...,n. -/
theorem totient_sum (n : ℕ) : (∑ k ∈ range (n+1), (2^k : ℕ).totient) = 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub, mul_one, pow_succ, mul_two]

theorem padded_sum (Y d : ℝ) (n : ℕ) :
    (∑ k ∈ range n, (2:ℝ)^k*window Y d k) =
      n*(2*Real.pi*Y*d)+((2:ℝ)^n-1)*pad := by
  unfold window
  simp_rw [mul_add, sum_add_distrib, core_sum, ← sum_mul]
  have h : (∑ k ∈ range n, (2:ℝ)^k) = 2^n-1 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]

/-- Sufficient condition for the script's smaller common logarithm base
2^K max(100,U_0) even though the dyadic scan includes k=K+2. -/
theorem log_base_dominates {Y d : ℝ} {K k : ℕ} (hK : 1≤K) (hk : k≤K+2)
    (hC : max 400 (6*pad) ≤ 2*Real.pi*Y*d) :
    (2:ℝ)^k * max 100 (window Y d k) ≤
      (2:ℝ)^K * max 100 (2*Real.pi*Y*d+pad) := by
  have hq : (2:ℝ)^k ≤ 4*(2:ℝ)^K := by
    have h := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hk
    rwa [pow_add,show (2:ℝ)^2=4 by norm_num,mul_comm] at h
  have hq₀ : (2:ℝ)≤(2:ℝ)^K := by
    simpa using (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hK : (2:ℝ)^1≤(2:ℝ)^K)
  have hp : 0≤pad := by linarith [pad_ge]
  have h400 : 400≤2*Real.pi*Y*d := (le_max_left _ _).trans hC
  have h600 : 6*pad≤2*Real.pi*Y*d := (le_max_right _ _).trans hC
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 100 (2*Real.pi*Y*d+pad)) (by positivity))
    have h1 := mul_le_mul_of_nonneg_right hq (show (0:ℝ)≤100 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (show 400≤2*Real.pi*Y*d+pad by linarith)
      (show 0≤(2:ℝ)^K by positivity)
    linarith only [h1,h2]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 100 (2*Real.pi*Y*d+pad)) (by positivity))
    rw [window,mul_add,core_mul]
    have h1 := mul_le_mul_of_nonneg_right hq hp
    have h2 := mul_le_mul_of_nonneg_left (show 6*pad≤2*Real.pi*Y*d by exact h600)
      (show 0≤(2:ℝ)^K-1 by linarith)
    have h3 := mul_le_mul_of_nonneg_right hq₀ hp
    nlinarith only [h1,h2,h3]

#print axioms core_sum
#print axioms totient_sum
#print axioms padded_sum
#print axioms log_base_dominates
end GBLinnikDyadicParameters
