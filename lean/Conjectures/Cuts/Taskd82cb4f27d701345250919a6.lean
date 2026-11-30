import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Primality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

namespace PsiGrid

def errorUnits (Q a b lo hi : ℕ) : ℕ := max (hi - Q * a) (Q * b - lo)

/-- The lower enclosure belongs to the left endpoint and the upper enclosure to the right. -/
theorem cell {Q a b lo hi : ℕ} (hQ : 0 < Q)
    (hlo : (lo : ℝ) ≤ Q * Chebyshev.psi (a : ℝ))
    (hhi : (Q : ℝ) * Chebyshev.psi (b : ℝ) ≤ hi)
    (hcheck : (100 * errorUnits Q a b lo hi)^2 ≤ (94 * Q)^2 * a)
    {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  let E := errorUnits Q a b lo hi
  have hl : Q * b ≤ lo + E := by
    have : Q * b - lo ≤ E := le_max_right _ _
    omega
  have hu : hi ≤ Q * a + E := by
    have : hi - Q * a ≤ E := le_max_left _ _
    omega
  have hl' : (Q : ℝ) * b ≤ lo + (E : ℝ) := by exact_mod_cast hl
  have hu' : (hi : ℝ) ≤ Q * (a : ℝ) + (E : ℝ) := by exact_mod_cast hu
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hx := (Nat.cast_nonneg a (α := ℝ)).trans ha
  have hsq : (100 * (E : ℝ))^2 ≤ (94 * (Q : ℝ))^2 * (a : ℝ) := by exact_mod_cast hcheck
  have herr : (E : ℝ) ≤ (Q : ℝ) * (0.94 * Real.sqrt x) := by
    have hs : (100 * (E : ℝ))^2 ≤ (94 * (Q : ℝ) * Real.sqrt x)^2 := by
      rw [mul_pow (94 * (Q : ℝ)) (Real.sqrt x), Real.sq_sqrt hx]
      exact hsq.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    have h := (sq_le_sq₀ (by positivity) (by positivity)).mp hs
    linarith
  have hlow := mul_le_mul_of_nonneg_left (Chebyshev.psi_mono ha) hQ'.le
  have hhigh := mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hb) hQ'.le
  apply abs_le.mpr
  constructor
  · apply (le_of_mul_le_mul_left _ hQ')
    linarith [mul_le_mul_of_nonneg_left hb hQ'.le]
  · apply (le_of_mul_le_mul_left _ hQ')
    linarith [mul_le_mul_of_nonneg_left ha hQ'.le]

private theorem consecutive {P : ℝ → Prop} (node : ℕ → ℕ) (last : ℕ)
    (h : ∀ i ≤ last, ∀ x : ℝ, (node i : ℝ) ≤ x → x ≤ node (i+1) → P x) :
    ∀ x : ℝ, (node 0 : ℝ) ≤ x → x ≤ node (last+1) → P x := by
  induction last with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    intro x hx hy
    by_cases hk : x ≤ node (k+1)
    · exact ih (fun i hi => h i (Nat.le_succ_of_le hi)) x hx hk
    · exact h (k+1) le_rfl x (le_of_not_ge hk) hy

def node (i : ℕ) : ℕ := 100000000 + 128*i

theorem frozen_of_enclosures {Q : ℕ} (hQ : 0 < Q) (lo hi : ℕ → ℕ)
    (hl : ∀ i < 7031250, (lo i : ℝ) ≤ Q * Chebyshev.psi (node i : ℝ))
    (hu : ∀ i < 7031250, (Q : ℝ) * Chebyshev.psi (node (i+1) : ℝ) ≤ hi i)
    (hc : ∀ i < 7031250, (100 * errorUnits Q (node i) (node (i+1)) (lo i) (hi i))^2
      ≤ (94 * Q)^2 * node i) :
    ∀ x : ℝ, (10 : ℝ)^8 ≤ x → x ≤ (10 : ℝ)^9 → |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  intro x hx hy
  refine consecutive (P := fun y => |Chebyshev.psi y - y| ≤ 0.94 * Real.sqrt y)
    node 7031249 ?_ x ?_ ?_
  · intro i hi' y ha hb
    have hlt : i < 7031250 := by omega
    exact cell hQ (hl i hlt) (hu i hlt) (hc i hlt) ha hb
  · norm_num [node] at hx ⊢
    exact hx
  · norm_num [node] at hy ⊢
    exact hy

def lcmExponent (n : ℕ) := Nat.log 2 (Nat.lcmUpto n)
def bitLower (n : ℕ) := lcmExponent n * 6931471803
def bitUpper (n : ℕ) := (lcmExponent n + 1) * 6931471808

/-- The binary length of lcm(1,…,n) encloses ψ(n) to within roughly one logarithm of two. -/
theorem lcm_enclosure (n : ℕ) :
    (bitLower n : ℝ) ≤ 10000000000 * Chebyshev.psi (n : ℝ) ∧
    10000000000 * Chebyshev.psi (n : ℝ) ≤ bitUpper n := by
  let k := lcmExponent n
  have hLo : (2 : ℝ)^k ≤ (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.lcmUpto_ne_zero n)
  have hHi : (Nat.lcmUpto n : ℝ) ≤ (2 : ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.lcmUpto n)).le
  have h₁ := Real.log_le_log (by positivity : 0 < (2 : ℝ)^k) hLo
  have h₂ := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) hHi
  rw [Real.log_pow] at h₁ h₂
  rw [Chebyshev.psi_eq_log_lcmUpto]
  change (((k * 6931471803 : ℕ) : ℝ) ≤ _) ∧ (_ ≤ (((k + 1) * 6931471808 : ℕ) : ℝ))
  push_cast at *
  constructor
  · nlinarith only [h₁, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k (α := ℝ))]
  · nlinarith only [h₂, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

/-- A certificate predicate involving only natural-number arithmetic. -/
theorem frozen_of_lcm_checks
    (h : ∀ i < 7031250, (100 * errorUnits 10000000000 (node i) (node (i+1))
      (bitLower (node i)) (bitUpper (node (i+1))))^2 ≤ (94 * 10000000000)^2 * node i) :
    ∀ x : ℝ, (10 : ℝ)^8 ≤ x → x ≤ (10 : ℝ)^9 → |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x :=
  frozen_of_enclosures (Q := 10000000000) (by decide) _ _
    (fun i _ => (lcm_enclosure (node i)).1) (fun i _ => (lcm_enclosure (node (i+1))).2) h

end PsiGrid

namespace PsiBins

open Finset

def primes (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

/-- The difference of the prime-power corrections at the two endpoints. -/
noncomputable def higherIncrement (a b : ℕ) : ℝ :=
  (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi a - Chebyshev.theta a)

theorem prime_sum_bounds (a b : ℕ) (w : ℕ → ℝ) (lo hi : ℝ)
    (hl : ∀ p ∈ primes a b, lo ≤ w p) (hu : ∀ p ∈ primes a b, w p ≤ hi) :
    (primes a b).card * lo ≤ ∑ p ∈ primes a b, w p ∧
    ∑ p ∈ primes a b, w p ≤ (primes a b).card * hi := by
  constructor
  · simpa using sum_le_sum hl
  · simpa using sum_le_sum hu

theorem theta_increment (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a = ∑ p ∈ primes a b, Real.log p := by
  have h := sum_Ioc_consecutive (fun p : ℕ => if p.Prime then Real.log p else 0)
    (Nat.zero_le a) hab
  simp only [Chebyshev.theta, Nat.floor_natCast, primes, sum_filter]
  linarith only [h]

/-- A higher power is indexed by its integer value and contributes once, with
    the logarithm of its unique prime base. -/
theorem higherIncrement_eq_sum (a b : ℕ) (hab : a ≤ b) :
    higherIncrement a b =
      ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime ∧ IsPrimePow n),
        Real.log (n.minFac : ℝ) := by
  let term := fun n : ℕ => if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0
  have h := sum_Ioc_consecutive term (Nat.zero_le a) hab
  have hdiff : higherIncrement a b = ∑ n ∈ Ioc a b, term n := by
    simp only [higherIncrement, Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Nat.floor_natCast, sum_filter]
    dsimp only [term] at h ⊢
    linarith only [h]
  rw [hdiff, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp [term, ArithmeticFunction.vonMangoldt_apply, ite_and]

theorem psi_increment_eq (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a =
      (∑ p ∈ primes a b, Real.log p) + higherIncrement a b := by
  rw [← theta_increment a b hab, higherIncrement]
  ring

theorem theta_increment_bounds (a b : ℕ) (hab : a ≤ b) (lo hi : ℝ)
    (hl : lo ≤ Real.log (a + 1 : ℕ)) (hu : Real.log b ≤ hi) :
    (primes a b).card * lo ≤ Chebyshev.theta b - Chebyshev.theta a ∧
    Chebyshev.theta b - Chebyshev.theta a ≤ (primes a b).card * hi := by
  rw [theta_increment a b hab]
  apply prime_sum_bounds
  · intro p hp
    have hab' := mem_Ioc.mp (mem_filter.mp hp).1
    apply hl.trans (Real.log_le_log (by positivity) ?_)
    exact_mod_cast (Nat.succ_le_of_lt hab'.1)
  · intro p hp
    have hm := mem_filter.mp hp
    apply (Real.log_le_log (by exact_mod_cast hm.2.pos) ?_).trans hu
    exact_mod_cast (mem_Ioc.mp hm.1).2

/-- A bin advances the running enclosure using one prime count, two bounds on the
    endpoint logs, and an independent enclosure of the higher-power correction. -/
theorem psi_step {a b count : ℕ} (hab : a ≤ b) (hc : (primes a b).card = count)
    {lo hi oldLo oldHi powerLo powerHi : ℝ}
    (hl : lo ≤ Real.log (a + 1 : ℕ)) (hu : Real.log b ≤ hi)
    (hprev : oldLo ≤ Chebyshev.psi a ∧ Chebyshev.psi a ≤ oldHi)
    (hpow : powerLo ≤ higherIncrement a b ∧ higherIncrement a b ≤ powerHi) :
    oldLo + count * lo + powerLo ≤ Chebyshev.psi b ∧
      Chebyshev.psi b ≤ oldHi + count * hi + powerHi := by
  obtain ⟨hlo, hhi⟩ := theta_increment_bounds a b hab lo hi hl hu
  rw [hc] at hlo hhi
  dsimp only [higherIncrement] at hpow
  constructor <;> linarith only [hprev.1, hprev.2, hpow.1, hpow.2, hlo, hhi]

end PsiBins

namespace PsiRationalLog

def scale : ℕ := 2 ^ 32

def series (n : ℕ) (t : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range (12 + n), t ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

def argument (y : ℚ) : ℚ := (y - 1) / (y + 1)

def mantissa (p : ℕ) : ℚ := (p : ℚ) / 2 ^ (Nat.log 2 p)

def approximation (p : ℕ) : ℚ :=
  let e := Nat.log 2 p
  (e : ℚ) * series (e / 32) (argument 2) + series 0 (argument (mantissa p))

def lower (p : ℕ) : ℤ := ⌊(scale : ℚ) * approximation p⌋

def upper (p : ℕ) : ℤ := lower p + 4

theorem core {y : ℚ} (hy : 1 ≤ y) (hy' : y ≤ 2) (n : ℕ) :
    (series n (argument y) : ℝ) ≤ Real.log y ∧
      Real.log y ≤ (series n (argument y) : ℝ) +
        (1 / (16 * (scale : ℝ))) * (1 / 2 : ℝ) ^ n := by
  let t : ℝ := (argument y : ℝ)
  have h1 : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  have h2 : (y : ℝ) ≤ 2 := by exact_mod_cast hy'
  have ht : t = ((y : ℝ) - 1) / ((y : ℝ) + 1) := by simp [t, argument]
  have hden : 0 < (y : ℝ) + 1 := by linarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht3 : t ≤ 1 / 3 := by rw [ht]; apply (div_le_iff₀ hden).2; linarith
  have ht1 : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (y : ℝ) := by
    apply (div_eq_iff (by linarith : 1 - t ≠ 0)).2
    rw [ht]
    field_simp [hden.ne']
    ring
  have hlo := Real.sum_range_le_log_div ht0 ht1 (12 + n)
  have hhi := Real.log_div_le_sum_range_add ht0 ht1 (12 + n)
  rw [hratio] at hlo hhi
  have hseries : (series n (argument y) : ℝ) =
      2 * ∑ i ∈ Finset.range (12 + n), t ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    simp [series, t]
  have ht2 : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht3 2
  have hp : t ^ (2 * (12 + n) + 1) ≤ (1 / 3 : ℝ) ^ 25 * (1 / 2 : ℝ) ^ n := by
    rw [show 2 * (12 + n) + 1 = 25 + 2 * n by omega, pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ ht0 ht3 25)
      (pow_le_pow_left₀ (sq_nonneg t) (by nlinarith) n) (by positivity) (by positivity)
  have htail : 2 * (t ^ (2 * (12 + n) + 1) / (1 - t ^ 2)) ≤
      (1 / (16 * (scale : ℝ))) * (1 / 2 : ℝ) ^ n := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by nlinarith : 0 < 1 - t ^ 2)).2
    calc
      2 * t ^ (2 * (12 + n) + 1) ≤ (2 * (1 / 3 : ℝ) ^ 25) * (1 / 2 : ℝ) ^ n := by linarith
      _ ≤ ((1 / (16 * (scale : ℝ))) * (8 / 9)) * (1 / 2 : ℝ) ^ n := by
        exact mul_le_mul_of_nonneg_right (by norm_num [scale]) (by positivity)
      _ ≤ (1 / (16 * (scale : ℝ))) * (1 / 2 : ℝ) ^ n * (1 - t ^ 2) := by
        rw [mul_right_comm]
        gcongr
        nlinarith
  rw [hseries]
  constructor <;> linarith only [hlo, hhi, htail]

theorem bounds (p : ℕ) (hp : 0 < p) :
    (lower p : ℝ) ≤ (scale : ℝ) * Real.log p ∧
      (scale : ℝ) * Real.log p ≤ (upper p : ℝ) := by
  let e := Nat.log 2 p
  have hpow : 0 < (2 : ℚ) ^ e := by positivity
  have hm : 1 ≤ mantissa p := by
    apply (le_div_iff₀ hpow).2
    simpa using (show (2 : ℚ) ^ e ≤ (p : ℚ) by exact_mod_cast Nat.pow_log_le_self 2 hp.ne')
  have hm' : mantissa p ≤ 2 := by
    apply (div_le_iff₀ hpow).2
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    have hlt' : p ≤ 2 * 2 ^ e := by simpa [e, pow_succ, Nat.mul_comm] using hlt.le
    exact_mod_cast hlt'
  have hb := core (y := 2) (by norm_num) (by norm_num) (e / 32)
  have hmcore := core hm hm' 0
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hexp : (e : ℝ) * (1 / 2 : ℝ) ^ (e / 32) ≤ 32 := by
    rw [one_div_pow, ← div_eq_mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    have hn : e ≤ 32 * 2 ^ (e / 32) := by
      have := Nat.lt_two_pow_self (n := e / 32)
      omega
    exact_mod_cast hn
  have hlog : Real.log p = (e : ℝ) * Real.log 2 + Real.log (mantissa p : ℝ) := by
    have hmR : (mantissa p : ℝ) = (p : ℝ) / (2 : ℝ)^e := by simp [mantissa,e]
    rw [hmR, Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  have ha : (approximation p : ℝ) =
      (e : ℝ) * (series (e / 32) (argument 2) : ℝ) + (series 0 (argument (mantissa p)) : ℝ) := by
    simp [approximation,e]
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg _
  have hlo : (approximation p : ℝ) ≤ Real.log p := by
    rw [ha,hlog]
    exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using hb.1) he) hmcore.1
  have hhi : Real.log p ≤ (approximation p : ℝ) + 3 / (scale : ℝ) := by
    rw [ha,hlog]
    have h2b : Real.log 2 ≤ (series (e / 32) (argument 2) : ℝ) + (1 / (16 * (scale : ℝ))) * (1/2:ℝ)^(e/32) :=
      by simpa using hb.2
    have h2m : Real.log (mantissa p : ℝ) ≤ (series 0 (argument (mantissa p)) : ℝ) +
        1 / (16 * (scale : ℝ)) := by simpa using hmcore.2
    have herr := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / (16 * (scale : ℝ)))
    have hbmul := mul_le_mul_of_nonneg_left h2b he
    norm_num [scale] at hbmul h2m herr ⊢
    linarith only [hbmul, h2m, herr]
  have hfl : (lower p : ℝ) ≤ (scale : ℝ) * (approximation p : ℝ) := by
    exact_mod_cast (Int.floor_le ((scale : ℚ) * approximation p))
  have hfr : (scale : ℝ) * (approximation p : ℝ) < (lower p : ℝ) + 1 := by
    exact_mod_cast (Int.lt_floor_add_one ((scale : ℚ) * approximation p))
  constructor
  · exact hfl.trans (mul_le_mul_of_nonneg_left hlo hscale.le)
  · have h := mul_le_mul_of_nonneg_left hhi hscale.le
    rw [mul_add, mul_div_cancel₀ _ hscale.ne'] at h
    change _ ≤ ((lower p + 4 : ℤ) : ℝ)
    push_cast
    linarith

theorem width_lt (p : ℕ) :
    (upper p : ℝ) / (scale : ℝ) - (lower p : ℝ) / (scale : ℝ) < 1 / 1000000 := by
  rw [← sub_div]
  norm_num [upper, scale]

end PsiRationalLog

namespace PsiLogInterpolation

theorem log_one_add_bounds {z : ℝ} (hz : 0 ≤ z) :
    z - z^2 / 2 ≤ Real.log (1 + z) ∧ Real.log (1 + z) ≤ z := by
  constructor
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg hz)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg z) hz]
  · simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + z)

def exponent (p : ℕ) := Nat.log 2 p
def scale (p : ℕ) := 2 ^ exponent p
def bucket (p : ℕ) := p * 4096 / scale p
def residual (p : ℕ) := p * 4096 % scale p
def denominator (p : ℕ) := bucket p * scale p
noncomputable def correction (p : ℕ) : ℝ := (residual p : ℝ) / denominator p

theorem bucket_bounds (p : ℕ) (hp : 0 < p) : 4096 ≤ bucket p ∧ bucket p < 8192 := by
  have hs : 0 < scale p := pow_pos (by decide : 0 < 2) _
  have hlo : scale p ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hhi : p < 2 * scale p := by
    simpa [scale, exponent, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  constructor
  · exact (Nat.le_div_iff_mul_le hs).2 (by nlinarith)
  · exact (Nat.div_lt_iff_lt_mul hs).2 (by nlinarith)

theorem split_log (p : ℕ) (hp : 0 < p) :
    Real.log p = exponent p * Real.log 2 + Real.log ((bucket p : ℝ) / 4096) +
      Real.log (1 + correction p) ∧
    0 ≤ correction p ∧ correction p ≤ 1 / 4096 := by
  have hs : 0 < scale p := pow_pos (by decide : 0 < 2) _
  have hk := (bucket_bounds p hp).1
  have hk' : (4096 : ℝ) ≤ bucket p := by exact_mod_cast hk
  have hkp : 0 < (bucket p : ℝ) := by linarith
  have hsp : 0 < (scale p : ℝ) := by exact_mod_cast hs
  have hr : (residual p : ℝ) < scale p := by exact_mod_cast Nat.mod_lt (p * 4096) hs
  have hsplit : (bucket p : ℝ) * scale p + residual p = p * (4096 : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' (p * 4096) (scale p))
  have hz : 0 ≤ correction p := by unfold correction; positivity
  have hden : (denominator p : ℝ) = (bucket p : ℝ) * scale p := by simp [denominator]
  constructor
  · have hre : (p : ℝ) = (scale p : ℝ) * ((bucket p : ℝ) / 4096) * (1 + correction p) := by
      unfold correction
      rw [hden]
      field_simp
      nlinarith
    calc
      Real.log p = Real.log ((scale p : ℝ) * ((bucket p : ℝ) / 4096) * (1 + correction p)) :=
        congrArg Real.log hre
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
        simp [scale, Real.log_pow]
  · refine ⟨hz, ?_⟩
    unfold correction
    rw [hden, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hk' hsp.le]

theorem get_bounds (p : ℕ) (hp : 0 < p) (twoLo twoHi binLo binHi zLo zHi : ℕ)
    (h2lo : (twoLo : ℝ) ≤ 4294967296 * Real.log 2)
    (h2hi : 4294967296 * Real.log 2 ≤ twoHi)
    (hBlo : (binLo : ℝ) ≤ 4294967296 * Real.log ((bucket p : ℝ) / 4096))
    (hBhi : 4294967296 * Real.log ((bucket p : ℝ) / 4096) ≤ binHi)
    (hZlo : zLo * denominator p ≤ 4294967296 * residual p)
    (hZhi : 4294967296 * residual p ≤ zHi * denominator p) :
    ((exponent p * twoLo + binLo + (zLo - 128) : ℕ) : ℝ) ≤ 4294967296 * Real.log p ∧
    4294967296 * Real.log p ≤ ((exponent p * twoHi + binHi + zHi : ℕ) : ℝ) := by
  obtain ⟨hlog, hz, hb⟩ := split_log p hp
  have hd : 0 < (denominator p : ℝ) := by
    have hk := (bucket_bounds p hp).1
    have hs : 0 < scale p := pow_pos (by decide : 0 < 2) _
    unfold denominator
    exact_mod_cast Nat.mul_pos (by omega : 0 < bucket p) hs
  have hzl : (zLo : ℝ) ≤ 4294967296 * correction p := by
    rw [correction, ← mul_div_assoc, le_div_iff₀ hd]
    exact_mod_cast hZlo
  have hzu : 4294967296 * correction p ≤ zHi := by
    rw [correction, ← mul_div_assoc, div_le_iff₀ hd]
    exact_mod_cast hZhi
  obtain ⟨hcl, hcu⟩ := log_one_add_bounds hz
  have he : 0 ≤ (exponent p : ℝ) := Nat.cast_nonneg _
  have hrem : ((zLo - 128 : ℕ) : ℝ) ≤ 4294967296 * Real.log (1 + correction p) := by
    by_cases hzL : 128 ≤ zLo
    · rw [Nat.cast_sub hzL, Nat.cast_ofNat]
      have hsq := mul_self_le_mul_self hz hb
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (by omega : zLo ≤ 128), Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  rw [hlog]
  push_cast
  constructor
  · nlinarith only [hrem, hBlo, mul_le_mul_of_nonneg_left h2lo he]
  · nlinarith only [hzu, hcu, hBhi, mul_le_mul_of_nonneg_left h2hi he]

def ceilDiv (num den : ℕ) := num / den + if num % den = 0 then 0 else 1

theorem rounded_bounds (num den : ℕ) (hd : 0 < den) :
    (num / den) * den ≤ num ∧ num ≤ ceilDiv num den * den := by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  have h := Nat.mod_add_div num den
  rw [Nat.mul_comm den] at h
  have hr := Nat.mod_lt num hd
  unfold ceilDiv
  split <;> simp only [Nat.add_mul, Nat.zero_mul, Nat.one_mul] <;> omega

def zLower (p : ℕ) := (4294967296 * residual p) / denominator p
def zUpper (p : ℕ) := ceilDiv (4294967296 * residual p) (denominator p)

theorem log_table_get (p : ℕ) (hp : 0 < p) (twoLo twoHi binLo binHi : ℕ)
    (h2 : (twoLo : ℝ) ≤ 4294967296 * Real.log 2 ∧ 4294967296 * Real.log 2 ≤ twoHi)
    (hb : (binLo : ℝ) ≤ 4294967296 * Real.log ((bucket p : ℝ) / 4096) ∧
      4294967296 * Real.log ((bucket p : ℝ) / 4096) ≤ binHi) :
    ((exponent p * twoLo + binLo + (zLower p - 128) : ℕ) : ℝ) ≤ 4294967296 * Real.log p ∧
    4294967296 * Real.log p ≤ ((exponent p * twoHi + binHi + zUpper p : ℕ) : ℝ) := by
  have hk := (bucket_bounds p hp).1
  have hd : 0 < denominator p := Nat.mul_pos (by omega : 0 < bucket p)
    (pow_pos (by decide : 0 < 2) _)
  have h := rounded_bounds (4294967296 * residual p) (denominator p) hd
  exact get_bounds _ hp _ _ _ _ _ _ h2.1 h2.2 hb.1 hb.2 h.1 h.2

end PsiLogInterpolation

namespace PsiReducedLog

def Q : ℕ := 4294967296

structure Bounds where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Covers (v : ℝ) (I : Bounds) : Prop := (I.lo : ℝ) ≤ Q * v ∧ (Q : ℝ) * v ≤ I.hi

def quant (l u d : ℕ) : Bounds := ⟨l / d, PsiLogInterpolation.ceilDiv u d⟩
def times (I J : Bounds) := quant (I.lo * J.lo) (I.hi * J.hi) Q
def plus (I J : Bounds) : Bounds := ⟨I.lo + J.lo, I.hi + J.hi⟩
def divide (I : Bounds) (d : ℕ) := quant I.lo I.hi d

private theorem quant_valid {l u d : ℕ} {v : ℝ} (hd : 0 < d)
    (hl : (l : ℝ) ≤ Q * v * d) (hu : (Q : ℝ) * v * d ≤ u) : Covers v (quant l u d) := by
  obtain ⟨hl', _⟩ := PsiLogInterpolation.rounded_bounds l d hd
  obtain ⟨_, hu'⟩ := PsiLogInterpolation.rounded_bounds u d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨le_of_mul_le_mul_right ((le_trans ?_ hl)) hd', le_of_mul_le_mul_right (hu.trans ?_) hd'⟩
  · exact_mod_cast hl'
  · exact_mod_cast hu'

private theorem times_valid {I J : Bounds} {v w : ℝ} (hv : Covers v I) (hw : Covers w J) :
    Covers (v*w) (times I J) := by
  apply quant_valid (by decide : 0 < Q)
  · push_cast
    nlinarith only [mul_le_mul hv.1 hw.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg I.lo).trans hv.1)]
  · push_cast
    nlinarith only [mul_le_mul hv.2 hw.2 ((Nat.cast_nonneg J.lo).trans hw.1) (Nat.cast_nonneg _)]

private theorem plus_valid {I J : Bounds} {v w : ℝ} (hv : Covers v I) (hw : Covers w J) :
    Covers (v+w) (plus I J) := by
  unfold plus Covers
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hv.1 hw.1, add_le_add hv.2 hw.2⟩

private theorem over_valid {I : Bounds} {v : ℝ} (hv : Covers v I) {d : ℕ} (hd : 0 < d) :
    Covers (v/d) (divide I d) := by
  apply quant_valid hd
  all_goals rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
  exacts [hv.1, hv.2]

def terms (t sq : Bounds) : ℕ → Bounds × Bounds
  | 0 => (t, ⟨0,0⟩)
  | k+1 => let (power, sum) := terms t sq k
           (times power sq, plus sum (divide power (2*k+1)))

private theorem terms_valid {r : ℝ} {t sq : Bounds} (ht : Covers r t) (hs : Covers (r*r) sq) (n : ℕ) :
    Covers (r^(2*n+1)) (terms t sq n).1 ∧
    Covers (∑ i ∈ Finset.range n, r^(2*i+1) / (2*(i:ℝ)+1)) (terms t sq n).2 := by
  induction n with
  | zero => simpa [terms, Covers] using ht
  | succ k ih =>
    simp only [terms, Finset.sum_range_succ]
    constructor
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, pow_two]
      exact times_valid ih.1 hs
    · apply plus_valid ih.2
      simpa using over_valid ih.1 (d := 2*k+1) (by omega)

def reducedLog (a b : ℕ) : Bounds :=
  let t := quant ((a-b)*Q) ((a-b)*Q) (a+b)
  let sum := (terms t (times t t) 12).2
  ⟨2*sum.lo, 2*sum.hi+1⟩

theorem reduced_log_valid (a b : ℕ) (hb : 0 < b) (hlo : b ≤ a) (hhi : a ≤ 2*b) :
    Covers (Real.log ((a:ℝ) / b)) (reducedLog a b) := by
  let y : ℚ := (a:ℚ) / b
  let r : ℝ := PsiRationalLog.argument y
  let t := quant ((a-b)*Q) ((a-b)*Q) (a+b)
  let sum := (terms t (times t t) 12).2
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hab : 0 < (a:ℝ) + b := by positivity
  have hy : (y : ℝ) = (a:ℝ) / b := by simp [y]
  have hr : r = ((a:ℝ)-b) / ((a:ℝ)+b) := by
    simp only [r, PsiRationalLog.argument, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, hy]
    field_simp
  have ht : Covers r t := by
    have he : (((a-b)*Q : ℕ) : ℝ) = Q * r * (a+b : ℕ) := by
      rw [hr]
      push_cast [Nat.cast_sub hlo]
      field_simp
    exact quant_valid (by omega) he.le he.ge
  have hh := (terms_valid ht (times_valid ht ht) 12).2
  have h1 : 1 ≤ y := (le_div_iff₀ (by exact_mod_cast hb : (0:ℚ) < b)).2 (by simpa using (show (b:ℚ) ≤ a by exact_mod_cast hlo))
  have h2 : y ≤ 2 := (div_le_iff₀ (by exact_mod_cast hb : (0:ℚ) < b)).2 (by exact_mod_cast hhi)
  obtain ⟨hsLo, hsHi⟩ := PsiRationalLog.core h1 h2 0
  simp only [PsiRationalLog.series, Nat.add_zero, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    hy, pow_zero, mul_one] at hsLo hsHi
  change Covers (∑ i ∈ Finset.range 12, r^(2*i+1) / (2*(i:ℝ)+1)) sum at hh
  change ((2*sum.lo : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2*sum.hi+1 : ℕ) : ℝ)
  push_cast
  norm_num [PsiRationalLog.scale] at hsHi
  norm_num [Q, Covers, r] at hh ⊢
  constructor
  · linarith only [hh.1, hsLo]
  · linarith only [hh.2, hsHi]

def logBounds (p : ℕ) : Bounds :=
  let two := reducedLog 2 1
  let bin := reducedLog (PsiLogInterpolation.bucket p) 4096
  let e := PsiLogInterpolation.exponent p
  ⟨e * two.lo + bin.lo + (PsiLogInterpolation.zLower p - 128),
   e * two.hi + bin.hi + PsiLogInterpolation.zUpper p⟩

/-- Fixed-point enclosure for the logarithm of a positive integer. -/
theorem bounds (p : ℕ) (hp : 0 < p) : Covers (Real.log p) (logBounds p) := by
  have hk := PsiLogInterpolation.bucket_bounds p hp
  have ht := reduced_log_valid 2 1 (by decide) (by decide) (by decide)
  have hb := reduced_log_valid (PsiLogInterpolation.bucket p) 4096
    (by decide) hk.1 (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at ht
  exact PsiLogInterpolation.log_table_get p hp _ _ _ _ ht hb

end PsiReducedLog

namespace PsiBase

def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 184 then decide n.Prime else decide (n.Coprime (Nat.factorial 184))

theorem smallPrimeFlag_spec (n : ℕ) (hn : n ≤ 33600) :
    smallPrimeFlag n = true ↔ n.Prime := by
  by_cases h : n ≤ 184
  · simp [smallPrimeFlag, h]
  · simp only [smallPrimeFlag, h, ite_false, decide_eq_true_eq]
    rw [Nat.coprime_factorial_iff (by omega)]
    constructor
    · intro hm
      by_contra hnot
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
      have hv : 185^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · intro hp
      rw [hp.minFac_eq]
      omega

def smallPrimes : List ℕ := (List.range 33601).filter smallPrimeFlag

theorem mem_smallPrimes {p : ℕ} : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 33600 := by
  simp only [smallPrimes, List.mem_filter, List.mem_range]
  constructor
  · intro ⟨hlt, hf⟩
    exact ⟨(smallPrimeFlag_spec p (by omega)).mp hf, by omega⟩
  · intro ⟨hp, hle⟩
    exact ⟨by omega, (smallPrimeFlag_spec p hle).mpr hp⟩

theorem smallPrimes_nodup : smallPrimes.Nodup := List.nodup_range.filter _

theorem smallPrimes_set : smallPrimes.toFinset = Nat.primesLE 33600 := by
  ext p
  simp [mem_smallPrimes, Nat.mem_primesLE, and_comm]

def seedLCM : ℕ := (smallPrimes.map fun p => p ^ Nat.log p 33600).prod

theorem seedLCM_eq : seedLCM = Nat.lcmUpto 33600 := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← smallPrimes_set,
      List.prod_toFinset _ smallPrimes_nodup]
  rfl

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def seed_bitLength : seedLCM.log2 = 48520 := by decide +kernel

/-- Initial enclosure at a multiple of 840 above every base prime used by the sieve. -/
theorem seed_psi : 33631 ≤ Chebyshev.psi (33600 : ℝ) ∧
    Chebyshev.psi (33600 : ℝ) ≤ 33633 := by
  let M := Nat.lcmUpto 33600
  have hv : Nat.log 2 M = 48520 := by
    rw [← Nat.log2_eq_log_two, ← seed_bitLength, seedLCM_eq]
  have hpos : M ≠ 0 := Nat.lcmUpto_ne_zero _
  have hLo : (2 : ℝ)^(Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hpos
  have hHi : (M : ℝ) ≤ (2 : ℝ)^((Nat.log 2 M)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have hl := Real.log_le_log (by positivity) hLo
  have hu := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hpos) hHi
  rw [Real.log_pow, hv] at hl hu
  change 33631 ≤ Chebyshev.psi (33600 : ℕ) ∧ Chebyshev.psi (33600 : ℕ) ≤ 33633
  rw [Chebyshev.psi_eq_log_lcmUpto]
  change 33631 ≤ Real.log M ∧ Real.log M ≤ 33633
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hl hu
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end PsiBase

namespace WheelSieve

def power (i : ℕ) : ℕ := 1 <<< i

theorem power_eq (i : ℕ) : power i = 2 ^ i := by simp [power, Nat.shiftLeft_eq]

def mask (width p : ℕ) : ℕ :=
  (power (p * (2 + width / p)) - 1) / (power p - 1) * (power p - 2)

private def digits (p n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (2 ^ p : ℕ) ^ k) * (2 ^ p - 2)

private theorem mask_eq (width p : ℕ) (hp : 2 ≤ p) :
    mask width p = digits p (2 + width / p) := by
  have h : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) (by omega)
  simp only [mask, power_eq, pow_mul, digits]
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

private theorem digits_succ (p n : ℕ) :
    digits p (n+1) = 2 ^ p * digits p n + (2 ^ p - 2) := by
  simp only [digits, geom_sum_succ]
  ring

private theorem digits_bit (p n j : ℕ) (hp : 2 ≤ p) (hj : j < p*n) :
    (digits p n).testBit j = true ↔ ¬ p ∣ j := by
  have hb : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · by_cases hz : j = 0
      · subst j
        rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb]
        simp
      · have hbit : (1 : ℕ).testBit j = false :=
          Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hz)
        have hnd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) h
        rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb, hbit]
        simp [h,hnd]
    · have hj' : j-p < p*n := by rw [Nat.mul_succ] at hj; omega
      refine (ih (j-p) hj').trans (not_congr ?_)
      have hsub := Nat.sub_add_cancel (by omega : p ≤ j)
      constructor
      · intro hd
        exact hsub ▸ dvd_add hd (dvd_refl p)
      · exact fun hd => Nat.dvd_sub hd (dvd_refl p)

theorem mask_testBit (width p k i : ℕ) (hp : 2 ≤ p) (hi : i < width) :
    (mask width p >>> (k % p)).testBit i = true ↔ ¬ p ∣ k+i := by
  rw [Nat.testBit_shiftRight, mask_eq width p hp, digits_bit p _ _ hp]
  · exact not_congr (((Nat.mod_modEq k p).add_right i).dvd_iff (dvd_refl _))
  · have h₁ := Nat.mod_lt k (by omega : 0 < p)
    have h₂ := Nat.mod_lt width (by omega : 0 < p)
    have h₃ := Nat.div_add_mod width p
    rw [Nat.mul_add, Nat.mul_two]
    omega

private theorem phase_dvd (step start residue p inv i : ℕ)
    (hinv : step*inv ≡ 1 [MOD p]) :
    p ∣ start+residue*inv+i ↔ p ∣ step*(start+i)+residue := by
  have hf : step*(start+residue*inv+i) ≡ step*(start+i)+residue [MOD p] := calc
    _ = step*(start+i) + (step*inv)*residue := by ring
    _ ≡ step*(start+i)+1*residue [MOD p] :=
      (hinv.mul_right residue).add_left _
    _ = _ := by simp
  have hb : inv*(step*(start+i)+residue) ≡ start+residue*inv+i [MOD p] := calc
    _ = (step*inv)*(start+i)+residue*inv := by ring
    _ ≡ 1*(start+i)+residue*inv [MOD p] := (hinv.mul_right _).add_right _
    _ = _ := by ring
  exact ⟨fun h => (hf.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right h step),
         fun h => (hb.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right h inv)⟩

abbrev Entry := ℕ × ℕ × ℕ

def prepare (width : ℕ) (bases : List (ℕ × ℕ)) : List Entry :=
  bases.map fun b => (b.1, b.2, mask width b.1)

def segment (width start residue : ℕ) (data : List Entry) : ℕ :=
  data.foldl (fun a p => Nat.land a (p.2.2 >>> ((start + residue*p.2.1) % p.1))) (power width-1)

private theorem fold_bits {α : Type*} (data : List α) (f : α → ℕ) (acc i : ℕ) :
    (data.foldl (fun a e => Nat.land a (f e)) acc).testBit i = true ↔
      acc.testBit i = true ∧ ∀ e ∈ data, (f e).testBit i = true := by
  induction data generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    change (((acc &&& f e).testBit i = true) ∧ _) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem segment_testBit (width start residue i : ℕ) (bases : List (ℕ × ℕ))
    (hi : i < width)
    (hentries : ∀ e ∈ bases, 2 ≤ e.1 ∧ 210*e.2 ≡ 1 [MOD e.1]) :
    (segment width start residue (prepare width bases)).testBit i = true ↔
      ∀ e ∈ bases, ¬ e.1 ∣ 210*(start+i)+residue := by
  rw [segment, fold_bits]
  have hbit : (power width - 1).testBit i = true := by simp [power_eq,hi]
  simp only [hbit, true_and, prepare, List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  rw [mask_testBit width e.1 _ i (hentries e he).1 hi]
  exact not_congr (phase_dvd 210 start residue e.1 e.2 i (hentries e he).2)

theorem segment_prime (width start residue cutoff i : ℕ) (bases : List (ℕ × ℕ))
    (hi : i < width) (hr : residue.Coprime 210)
    (hc : 1 ≤ cutoff) (hlo : cutoff < 210*(start+i)+residue)
    (hhi : 210*(start+i)+residue < (cutoff+1)^2)
    (hentries : ∀ e ∈ bases, 2 ≤ e.1 ∧ e.1 ≤ cutoff ∧ 210*e.2 ≡ 1 [MOD e.1])
    (hcover : ∀ p, p.Prime → p ≤ cutoff → ¬ p ∣ 210 → ∃ inv, (p,inv) ∈ bases) :
    (segment width start residue (prepare width bases)).testBit i = true ↔
      (210*(start+i)+residue).Prime := by
  rw [segment_testBit width start residue i bases hi
    (fun e he => ⟨(hentries e he).1,(hentries e he).2.2⟩)]
  let n := 210*(start+i)+residue
  change (∀ e ∈ bases, ¬ e.1 ∣ n) ↔ n.Prime
  change cutoff < n at hlo
  change n < (cutoff+1)^2 at hhi
  constructor
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hlim : n.minFac ≤ cutoff := by
      by_contra hall
      have := Nat.pow_le_pow_left (by omega : cutoff+1 ≤ n.minFac) 2
      omega
    have hcop : n.Coprime 210 := by simpa [n, Nat.Coprime] using hr
    have hskip : ¬ n.minFac ∣ 210 := by
      intro hd
      have h1 := Nat.dvd_gcd (Nat.minFac_dvd n) hd
      rw [show n.gcd 210 = 1 from hcop] at h1
      exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    obtain ⟨inv, he⟩ := hcover n.minFac hp hlim hskip
    exact h (n.minFac,inv) he (Nat.minFac_dvd n)
  · intro hn e he hd
    have he' := hentries e he
    rcases hn.eq_one_or_self_of_dvd e.1 hd with h1 | h2 <;> omega

def inverse210 (p : ℕ) : ℕ := ((210 : ZMod p)⁻¹).val

theorem inverse210_spec {p : ℕ} (h : p.Coprime 210) :
    210 * inverse210 p ≡ 1 [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  simpa [inverse210] using ZMod.mul_val_inv h.symm

def basesOfPrimes (primes : List ℕ) : List (ℕ × ℕ) :=
  (primes.filter fun p => decide (p.Coprime 210)).map fun p => (p, inverse210 p)

theorem segment_prime_of_list (width start residue cutoff i : ℕ) (primes : List ℕ)
    (hprimes : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ cutoff)
    (hi : i < width) (hr : residue.Coprime 210) (hc : 1 ≤ cutoff)
    (hlo : cutoff < 210*(start+i)+residue)
    (hhi : 210*(start+i)+residue < (cutoff+1)^2) :
    (segment width start residue (prepare width (basesOfPrimes primes))).testBit i = true ↔
      (210*(start+i)+residue).Prime := by
  apply segment_prime width start residue cutoff i _ hi hr hc hlo hhi
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨hmem,hcop⟩ := List.mem_filter.mp hp
    exact ⟨((hprimes p).mp hmem).1.two_le, ((hprimes p).mp hmem).2,
      inverse210_spec (of_decide_eq_true hcop)⟩
  · intro p hp hlim hnd
    refine ⟨inverse210 p, List.mem_map.mpr ⟨p,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨(hprimes p).mpr ⟨hp,hlim⟩,
      decide_eq_true (hp.coprime_iff_not_dvd.mpr hnd)⟩

end WheelSieve

namespace PackedCounts

def byte (v i : ℕ) : ℕ := Nat.mod (v >>> (8*i)) 256

def half (width h : ℕ) : ℕ := (2^width-1)/(2^h+1)

def combine (width v h : ℕ) : ℕ := (v &&& half width h) + ((v >>> h) &&& half width h)

def addR (width : ℕ) (seg : ℕ → ℕ) (acc : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  let c := combine width (combine width (seg r) 1) 2
  (acc.1 + (c &&& half width 4), acc.2 + ((c >>> 4) &&& half width 4))

def packed (width : ℕ) (seg : ℕ → ℕ) (rs : List ℕ) : ℕ × ℕ :=
  rs.foldl (addR width seg) (0,0)

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 256 * pack n (fun i => f (i+1)) + f 0

private theorem byte_bit (v i j : ℕ) :
    (byte v i).testBit j = (decide (j<8) && v.testBit (8*i+j)) := by
  change ((v >>> (8*i)) % (2^8)).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem pack_bit (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i<256) (j : ℕ) :
    (pack n f).testBit j = if j/8<n then (f (j/8)).testBit (j % 8) else false := by
  induction n generalizing f j with
  | zero => simp [pack]
  | succ n ih =>
    change ((2^8) * pack n (fun i => f (i+1)) + f 0).testBit j = _
    rw [Nat.testBit_two_pow_mul_add _ (i:=8) (h 0 (by omega)) j]
    by_cases hj : j<8
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, ↓reduceIte]
      rw [ih (fun i => f (i+1)) (fun i hi => h _ (by omega))]
      simp only [show (j-8)/8 + 1 = j/8 by omega, show (j-8) % 8 = j % 8 by omega]
      by_cases k : j/8 < n+1
      · simp [k, show (j-8)/8<n by omega]
      · simp [k, show ¬(j-8)/8<n by omega]

private theorem byte_pack (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i<256) (i : ℕ) (hi : i<n) :
    byte (pack n f) i = f i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [byte_bit, pack_bit _ _ h]
  by_cases hj : j<8
  · simp [hj, show (8*i+j)/8=i by omega, show (8*i+j) % 8=j by omega, hi]
  · have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (h i hi)
        (show 256 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ j)))
    simp [hj,z]

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [← ih]
    omega

private theorem half_pack {m h : ℕ} (hm : m*(2^h+1) = 255) (n : ℕ) :
    half (8*n) h = pack n (fun _ => m) := by
  have eqn : (pack n (fun _ => m))*(2^h+1)+1 = 256^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      simp only [pack, pow_succ]
      nlinarith only [ih, hm]
  dsimp [half]
  rw [pow_mul]
  change (256^n-1)/(2^h+1) = _
  rw [show 256^n-1 = (pack n (fun _ => m))*(2^h+1) by omega]
  exact Nat.mul_div_cancel _ (by positivity)

private theorem masked {m s : ℕ} (hs : s≤8) (hm : m < 2^(8-s)) (n v : ℕ) :
    ((v >>> s) &&& pack n (fun _ => m)) =
      pack n (fun i => (byte v i >>> s) &&& m) := by
  have hm8 : m < 256 := hm.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8-s≤8))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack_bit _ _ (fun _ _ => hm8),
    pack_bit _ _ (fun _ _ => lt_of_le_of_lt Nat.and_le_right hm8)]
  split_ifs with hj
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, byte_bit]
    by_cases k : s+j % 8<8
    · simp [k, show 8*(j/8)+(s+j % 8)=s+j by omega]
    · have hfalse : m.testBit (j % 8) = false := Nat.testBit_lt_two_pow
        (hm.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
      simp [k,hfalse]
  · simp

private def cmb (v h m : ℕ) : ℕ := (v &&& m) + ((v >>> h) &&& m)

private theorem combine_pack {h m : ℕ} (hs : h≤8) (hm : m*(2^h+1)=255)
    (hb : m < 2^(8-h)) (n v : ℕ) :
    combine (8*n) v h = pack n (fun i => cmb (byte v i) h m) := by
  have hm8 : m < 256 := hb.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8-h≤8))
  unfold combine
  rw [half_pack hm n, masked hs hb]
  have head := masked (s:=0) (by decide : 0≤8) hm8 n v
  simp only [Nat.shiftRight_zero] at head
  rw [head, pack_add]
  rfl

private def c4 (x : ℕ) : ℕ := cmb (cmb x 1 85) 2 51

private theorem pack_congr (k : ℕ) (a b : ℕ → ℕ) (he : ∀ i<k, a i=b i) : pack k a=pack k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    rw [ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i hi => he _ (by omega)), he 0 (by omega)]

private theorem c4_packed (n v : ℕ) :
    combine (8*n) (combine (8*n) v 1) 2 = pack n (fun i => c4 (byte v i)) := by
  rw [combine_pack (m:=51) (by decide) (by decide) (by decide),
      combine_pack (m:=85) (by decide) (by decide) (by decide)]
  have h (i : ℕ) : cmb (byte v i) 1 85 < 256 := by
    unfold cmb
    have h₁ : byte v i &&& 85 ≤ 85 := Nat.and_le_right
    have h₂ : ((byte v i >>> 1) &&& 85) ≤ 85 := Nat.and_le_right
    omega
  apply pack_congr
  intro i hi
  rw [byte_pack _ _ (fun j _ => h j) _ hi]
  rfl

/-- Number of set bits in the four consecutive positions beginning at k. -/
def four (v k : ℕ) : ℕ :=
  ((Finset.range 4).filter (fun j => v.testBit (k+j))).card

private theorem four_le (v k : ℕ) : four v k ≤ 4 :=
  (Finset.card_filter_le ..).trans_eq (Finset.card_range 4)

private theorem byte_four_table : ∀ x : Fin 256,
    c4 x.val &&& 15 = four x.val 0 ∧
    ((c4 x.val >>> 4) &&& 15) = four x.val 4 := by decide +kernel

private theorem byte_four (v i off : ℕ) (ho : off = 0 ∨ off = 4) :
    four (byte v i) off = four v (8*i+off) := by
  unfold four
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [byte_bit]
  have hsmall : off+j<8 := by omega
  simp [hsmall,Nat.add_assoc]

private theorem one_class (n v : ℕ) (off : ℕ) (ho : off = 0 ∨ off = 4) :
    let c := combine (8*n) (combine (8*n) v 1) 2
    (c >>> off) &&& half (8*n) 4 = pack n (fun i => four v (8*i+off)) := by
  dsimp only
  rw [c4_packed, half_pack (m:=15) (by decide), masked (s:=off) (by omega)
    (by rcases ho with rfl|rfl <;> decide)]
  apply pack_congr
  intro i hi
  have hb (j : ℕ) : c4 (byte v j)<256 := by
    unfold c4 cmb
    have a := Nat.and_le_right (n:=cmb (byte v j) 1 85) (m:=51)
    have b := Nat.and_le_right (n:=cmb (byte v j) 1 85 >>> 2) (m:=51)
    change (cmb (byte v j) 1 85 &&& 51) + ((cmb (byte v j) 1 85 >>> 2) &&& 51)<256
    omega
  rw [byte_pack _ _ (fun j _ => hb j) _ hi, ← byte_four v i off ho]
  have h := byte_four_table ⟨byte v i, Nat.mod_lt _ (by decide : 0<256)⟩
  rcases ho with rfl|rfl
  · simpa using h.1
  · exact h.2

private def total (seg : ℕ → ℕ) (rs : List ℕ) (k : ℕ) : ℕ :=
  (rs.map (fun r => four (seg r) k)).sum

private theorem total_le (seg : ℕ → ℕ) (rs : List ℕ) (k : ℕ) :
    total seg rs k ≤ 4 * rs.length := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    change four (seg r) k + total seg rs k ≤ _
    simp only [List.length_cons]
    have := four_le (seg r) k
    omega

private theorem fold_eq (n : ℕ) (seg : ℕ → ℕ) (rs : List ℕ) (acc : ℕ × ℕ) :
    rs.foldl (addR (8*n) seg) acc =
      (acc.1 + pack n (fun i => total seg rs (8*i)),
       acc.2 + pack n (fun i => total seg rs (8*i+4))) := by
  induction rs generalizing acc with
  | nil =>
    have zero : pack n (fun _ => 0) = 0 := by induction n <;> simp_all [pack]
    simp [total,zero]
  | cons r rs ih =>
    have hlo := one_class n (seg r) 0 (Or.inl rfl)
    simp only [Nat.shiftRight_zero,Nat.add_zero] at hlo
    have hhi := one_class n (seg r) 4 (Or.inr rfl)
    simp only [List.foldl_cons, ih, addR, hlo,hhi, Nat.add_assoc,pack_add]
    rfl

/-- The two words store consecutive 840-integer cells in alternate bytes.
    Each of the at most 48 residue classes contributes between zero and four. -/
theorem byte_counts (n : ℕ) (seg : ℕ → ℕ) (rs : List ℕ) (hrs : rs.length ≤ 48)
    (i : ℕ) (hi : i<n) :
    byte (packed (8*n) seg rs).1 i = (rs.map (fun r => four (seg r) (8*i))).sum ∧
    byte (packed (8*n) seg rs).2 i = (rs.map (fun r => four (seg r) (8*i+4))).sum := by
  unfold packed
  rw [fold_eq]
  simp only [Nat.zero_add]
  constructor <;> apply byte_pack <;> try exact hi
  · intro j _
    have := total_le seg rs (8*j)
    omega
  · intro j _
    have := total_le seg rs (8*j+4)
    omega

def residues : List ℕ := (List.range 210).filter (fun r => r.Coprime 210)

private theorem mem_residues (r : ℕ) : r ∈ residues ↔ r<210 ∧ r.Coprime 210 := by
  simp [residues]

private theorem residue_card (start k : ℕ) (hstart : 0 < start+k) :
    ((residues.toFinset ×ˢ Finset.range 4).filter (fun x =>
      (210*(start+k+x.2)+x.1).Prime)).card =
      ((Finset.Ioc (210*(start+k)) (210*(start+k)+840)).filter Nat.Prime).card := by
  apply Finset.card_bij (fun x _ => 210*(start+k+x.2)+x.1)
  · intro x hx
    obtain ⟨⟨hr,hj⟩,hp⟩ := (Finset.mem_filter.mp hx).imp_left Finset.mem_product.mp
    obtain ⟨hr',hc⟩ := (mem_residues _).1 (List.mem_toFinset.1 hr)
    have hj' := Finset.mem_range.1 hj
    have hrpos : x.1 ≠ 0 := by
      intro hz
      simp [hz] at hc
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hp⟩
  · rintro ⟨r,j⟩ hx ⟨s,l⟩ hy he
    have hr := (mem_residues r).1 (List.mem_toFinset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)
    have hs := (mem_residues s).1 (List.mem_toFinset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hy).1).1)
    dsimp only at he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro p hp
    obtain ⟨⟨hl,hu⟩,hpp⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_Ioc.mp
    have hcop : p.Coprime 210 := hpp.coprime_iff_not_dvd.2 fun hd => by
      have := Nat.le_of_dvd (by decide : 0<210) hd
      omega
    have hc : (p % 210).Coprime 210 := by
      change (p % 210).gcd 210 = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop
    have hr : p % 210 ≠ 0 := by
      intro hz
      simp [hz] at hc
    let j := p/210-(start+k)
    have hj : j<4 := by dsimp [j]; omega
    have he : 210*(start+k+j)+p % 210=p := by dsimp [j]; omega
    refine ⟨(p % 210,j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_,Finset.mem_range.2 hj⟩,
      Eq.mpr (congrArg Nat.Prime he) hpp⟩,he⟩
    exact List.mem_toFinset.2 ((mem_residues _).2 ⟨Nat.mod_lt _ (by decide),hc⟩)

private theorem total_card (width start k : ℕ) (seg : ℕ → ℕ) (hk : k+4≤width)
    (hs : ∀ r ∈ residues, ∀ j<width, (seg r).testBit j = true ↔ (210*(start+j)+r).Prime)
    (hstart : 0 < start+k) :
    total seg residues k = ((Finset.Ioc (210*(start+k)) (210*(start+k)+840)).filter Nat.Prime).card := by
  rw [← residue_card start k hstart, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  unfold total
  rw [← List.sum_toFinset (l:=residues) (fun r => four (seg r) k) (List.nodup_range.filter _)]
  apply Finset.sum_congr rfl
  intro r hr
  unfold four
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have h := hs r (List.mem_toFinset.1 hr) (k+j) (by have := Finset.mem_range.1 hj; omega)
  simp [h, Nat.add_assoc]

/-- In a complete wheel block above the wheel primes, these are the prime
counts of the two consecutive intervals of length 840 represented by byte i. -/
theorem prime_cells (n start : ℕ) (seg : ℕ → ℕ)
    (hs : ∀ r ∈ residues, ∀ j<8*n, (seg r).testBit j = true ↔ (210*(start+j)+r).Prime)
    (i : ℕ) (hi : i<n) (hstart : 0 < start+8*i) :
    let words := packed (8*n) seg residues
    let a := 210*(start+8*i)
    byte words.1 i = ((Finset.Ioc a (a+840)).filter Nat.Prime).card ∧
    byte words.2 i = ((Finset.Ioc (a+840) (a+1680)).filter Nat.Prime).card := by
  dsimp only
  obtain ⟨e,o⟩ := byte_counts n seg residues (by decide +kernel) i hi
  change _ = total seg residues (8*i) at e
  change _ = total seg residues (8*i+4) at o
  rw [e,o,total_card (8*n) start _ seg (by omega) hs hstart,
    total_card (8*n) start _ seg (by omega) hs (by omega)]
  simp only [show 210*(start+(8*i+4)) = 210*(start+8*i)+840 by omega,
    show 210*(start+8*i)+840+840 = 210*(start+8*i)+1680 by omega, and_self]

def read (evenWord oddWord k : ℕ) : ℕ :=
  byte (if Nat.mod k 2 = 0 then evenWord else oddWord) (k/2)

/-- Split the two words together, keeping at most 16 bytes per word in each
    leaf and returning even and odd cell counts in chronological order. -/
def unpackCounts (n evenWord oddWord : ℕ) : List ℕ :=
  if n≤16 then List.ofFn (fun i : Fin (2*n) => read evenWord oddWord i.val)
  else
    let h := n/2
    let pow := 2^(8*h)
    unpackCounts h (Nat.mod evenWord pow) (Nat.mod oddWord pow) ++
      unpackCounts (n-h) (evenWord >>> (8*h)) (oddWord >>> (8*h))
termination_by n
decreasing_by all_goals omega

theorem length_unpackCounts (n evenWord oddWord : ℕ) :
    (unpackCounts n evenWord oddWord).length = 2*n := by
  induction n using Nat.strong_induction_on generalizing evenWord oddWord with
  | ind n ih =>
    rw [unpackCounts]
    split
    · simp
    · rename_i hn
      simp only [List.length_append, ih (n/2) (by omega), ih (n-n/2) (by omega)]
      omega

private theorem byte_take (v h i : ℕ) (hi : i<h) :
    byte (Nat.mod v (2^(8*h))) i = byte v i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [byte_bit, byte_bit]
  change (decide (j<8) && (v % 2^(8*h)).testBit (8*i+j)) = _
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j<8
  · simp [hj, show 8*i+j<8*h by omega]
  · simp [hj]

private theorem byte_drop (v h i : ℕ) :
    byte (v >>> (8*h)) i = byte v (h+i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [byte_bit, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc]

private theorem read_take (e o h k : ℕ) (hk : k<2*h) :
    read (Nat.mod e (2^(8*h))) (Nat.mod o (2^(8*h))) k = read e o k := by
  unfold read
  split <;> exact byte_take _ _ _ (by omega)

private theorem read_drop (e o h k : ℕ) (hk : 2*h≤k) :
    read (e >>> (8*h)) (o >>> (8*h)) (k-2*h) = read e o k := by
  unfold read
  have hm : Nat.mod (k-2*h) 2 = Nat.mod k 2 := by change (k-2*h) % 2 = k % 2; omega
  rw [hm]
  split <;> rw [byte_drop, show h+(k-2*h)/2=k/2 by omega]

theorem getElem?_unpackCounts (n e o k : ℕ) (hk : k<2*n) :
    (unpackCounts n e o)[k]? = some (read e o k) := by
  induction n using Nat.strong_induction_on generalizing e o k with
  | ind n ih =>
    rw [unpackCounts]
    split
    · simp [hk]
    · rename_i hn
      rw [List.getElem?_append, length_unpackCounts]
      split
      · rename_i hsmall
        rw [ih (n/2) (by omega) _ _ _ hsmall, read_take _ _ _ _ hsmall]
      · rename_i hlarge
        rw [ih (n-n/2) (by omega) _ _ _ (by omega), read_drop _ _ _ _ (by omega)]

theorem getElem_unpackCounts (n e o k : ℕ) (hk : k<(unpackCounts n e o).length) :
    (unpackCounts n e o)[k] = read e o k := by
  have h := getElem?_unpackCounts n e o k (by rwa [length_unpackCounts] at hk)
  simpa only [List.getElem?_eq_getElem hk, Option.some.injEq] using h

theorem unpack_prime_count (n start : ℕ) (seg : ℕ → ℕ)
    (hs : ∀ r ∈ residues, ∀ j<8*n, (seg r).testBit j = true ↔ (210*(start+j)+r).Prime)
    (k : ℕ) (hk : k<2*n) (hstart : 0<start) :
    let words := packed (8*n) seg residues
    let a := 210*start + 840*k
    (unpackCounts n words.1 words.2)[k]? =
      some (((Finset.Ioc a (a+840)).filter Nat.Prime).card) := by
  dsimp only
  rw [getElem?_unpackCounts _ _ _ _ hk]
  congr 1
  have h := prime_cells n start seg hs (k/2) (by omega) (by omega)
  dsimp only at h
  unfold read
  split
  · rename_i he
    change k % 2 = 0 at he
    rw [h.1, show 210*(start+8*(k/2)) = 210*start+840*k by omega]
  · rename_i ho
    change ¬k % 2 = 0 at ho
    rw [h.2, show 210*(start+8*(k/2))+840 = 210*start+840*k by omega,
      show 210*(start+8*(k/2))+1680 = 210*start+840*k+840 by omega]

/-- The final block can end between the even and odd cells of its last byte. -/
def cellStream (count e o : ℕ) : List ℕ :=
  (unpackCounts ((count+1)/2) e o).take count

theorem length_cellStream (count e o : ℕ) : (cellStream count e o).length = count := by
  unfold cellStream
  apply List.length_take_of_le
  rw [length_unpackCounts]
  omega

theorem getElem?_cellStream (count e o k : ℕ) (hk : k<count) :
    (cellStream count e o)[k]? = some (read e o k) := by
  unfold cellStream
  rw [List.getElem?_take_of_lt hk]
  apply getElem?_unpackCounts
  omega

end PackedCounts

namespace WheelCounts
private def pairs0 : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181),(211,210),(223,120),(227,40),(229,12),(233,81),(239,206),(241,171),(251,202),(257,82),(263,129),(269,155),(271,231),(277,62),(281,186),(283,31),(293,60),(307,288),(311,117),(313,79),(317,237),(331,93),(337,268),(347,309),(349,118),(353,274),(359,53),(367,187),(373,254),(379,74),(383,352),(389,113),(397,259),(401,380),(409,372),(419,2),(421,419),(431,39),(433,233),(439,23),(443,154),(449,387),(457,37),(461,371),(463,183),(467,149),(479,276),(487,109),(491,325),(499,240),(503,103),(509,366),(521,196),(523,132),(541,152),(547,435),(557,496),(563,437),(569,84)]
private def pairs100 : List (ℕ × ℕ) := [(571,242),(577,294),(587,355),(593,545),(599,174),(601,83),(607,396),(613,505),(617,285),(619,563),(631,628),(641,58),(643,346),(647,114),(653,227),(659,568),(661,469),(673,266),(677,216),(683,335),(691,589),(701,464),(709,341),(719,517),(727,682),(733,185),(739,461),(743,46),(751,211),(757,602),(761,395),(769,260),(773,600),(787,401),(797,482),(809,235),(811,112),(821,778),(823,678),(827,382),(829,754),(839,4),(853,459),(857,151),(859,45),(863,300),(877,71),(881,709),(883,349),(887,283),(907,203),(911,603),(919,442),(929,668),(937,879),(941,354),(947,708),(953,59),(967,769),(971,504),(977,870),(983,763),(991,420),(997,508),(1009,197),(1013,931),(1019,296),(1021,141),(1031,977),(1033,851),(1039,945),(1049,5),(1051,1046),(1061,96),(1063,572),(1069,56),(1087,88),(1091,878),(1093,432),(1097,350),(1103,541),(1109,639),(1117,250),(1123,123),(1129,543),(1151,433),(1153,291),(1163,72),(1171,329),(1181,613),(1187,1057),(1193,926),(1201,509),(1213,826),(1217,736),(1223,1124),(1229,357),(1231,170),(1237,807),(1249,1136)]
private def pairs200 : List (ℕ × ℕ) := [(1259,6),(1277,225),(1279,67),(1283,446),(1289,1111),(1291,916),(1297,105),(1301,1047),(1303,515),(1307,417),(1319,760),(1321,1126),(1327,297),(1361,512),(1367,1022),(1373,85),(1381,388),(1399,473),(1409,208),(1423,969),(1427,863),(1429,279),(1433,1317),(1439,418),(1447,944),(1451,1375),(1453,1197),(1459,1327),(1471,1464),(1481,134),(1483,798),(1487,262),(1489,78),(1493,519),(1499,1292),(1511,1216),(1523,747),(1531,1305),(1543,169),(1549,745),(1553,318),(1559,1121),(1567,1470),(1571,591),(1579,985),(1583,98),(1597,1270),(1601,831),(1607,1431),(1609,544),(1613,1252),(1619,239),(1621,687),(1627,829),(1637,990),(1657,1081),(1663,1370),(1667,770),(1669,1518),(1693,911),(1697,299),(1699,89),(1709,1473),(1721,1385),(1723,681),(1733,850),(1741,1484),(1747,391),(1753,192),(1759,846),(1777,1667),(1783,450),(1787,1336),(1789,1116),(1801,506),(1811,940),(1823,1415),(1831,776),(1847,1117),(1861,257),(1867,1218),(1871,1773),(1873,1543),(1877,867),(1879,1709),(1889,9),(1901,172),(1907,336),(1913,665),(1931,1554),(1933,764),(1949,1123),(1951,1663),(1973,404),(1979,1423),(1987,1864),(1993,503),(1997,1493),(1999,1247),(2003,124)]
private def pairs300 : List (ℕ × ℕ) := [(2011,565),(2017,1604),(2027,1805),(2029,686),(2039,301),(2053,1398),(2063,1896),(2069,601),(2081,1972),(2083,1716),(2087,964),(2089,1900),(2099,10),(2111,191),(2113,1137),(2129,1835),(2131,1512),(2137,173),(2141,1723),(2143,847),(2153,1056),(2161,1842),(2179,1048),(2203,556),(2207,1650),(2213,137),(2221,624),(2237,1992),(2239,757),(2243,1741),(2251,954),(2267,1371),(2269,443),(2273,2089),(2281,315),(2287,1492),(2293,1889),(2297,1061),(2309,11),(2311,2300),(2333,811),(2339,2016),(2341,1661),(2347,190),(2351,1892),(2357,752),(2371,2021),(2377,532),(2381,1576),(2383,261),(2389,1149),(2393,490),(2399,1725),(2411,907),(2417,1807),(2423,150),(2437,1938),(2441,1267),(2447,2179),(2459,363),(2467,1257),(2473,1684),(2477,1498),(2503,2062),(2521,2509),(2531,229),(2539,133),(2543,884),(2549,2197),(2551,1810),(2557,207),(2579,1486),(2591,1715),(2593,284),(2609,1876),(2617,2455),(2621,986),(2633,163),(2647,2105),(2657,2366),(2659,899),(2663,2067),(2671,1132),(2677,1364),(2683,1827),(2687,1625),(2689,525),(2693,2475),(2699,784),(2707,1766),(2711,2569),(2713,2235),(2719,2473),(2729,13),(2731,2718),(2741,248),(2749,144),(2753,957),(2767,224),(2777,886)]
private def pairs400 : List (ℕ × ℕ) := [(2789,1607),(2791,2379),(2797,626),(2801,1854),(2803,307),(2819,2027),(2833,715),(2837,2121),(2843,176),(2851,801),(2857,2272),(2861,1485),(2879,425),(2887,1471),(2897,1752),(2903,2668),(2909,845),(2917,1903),(2927,1352),(2939,14),(2953,1589),(2957,521),(2963,1030),(2969,2559),(2971,2108),(2999,1728),(3001,2558),(3011,1993),(3019,1452),(3023,619),(3037,2849),(3041,1144),(3049,1902),(3061,860),(3067,2439),(3079,1041),(3083,2393),(3089,456),(3109,607),(3119,906),(3121,431),(3137,1449),(3163,1702),(3167,558),(3169,166),(3181,2257),(3187,258),(3191,2568),(3203,1571),(3209,1849),(3217,720),(3221,2132),(3229,1553),(3251,1223),(3253,821),(3257,2435),(3259,2033),(3271,919),(3299,487),(3301,1399),(3307,1685),(3313,2256),(3319,648),(3323,3054),(3329,967),(3331,460),(3343,2754),(3347,1546),(3359,16),(3361,3345),(3371,305),(3373,1815),(3389,2921),(3391,2406),(3407,1087),(3413,1674),(3433,376),(3449,2480),(3457,3243),(3461,1302),(3463,874),(3467,2592),(3469,2164),(3491,1812),(3499,1183),(3511,1488),(3517,1792),(3527,2133),(3529,689),(3533,3247),(3539,1028),(3541,489),(3547,2314),(3557,1643),(3559,3237),(3571,3554),(3581,324),(3583,1928),(3593,1249),(3607,292)]
private def pairs500 : List (ℕ × ℕ) := [(3613,1428),(3617,1154),(3623,1777),(3631,3095),(3637,814),(3643,399),(3659,2631),(3671,1381),(3673,927),(3677,2749),(3691,1037),(3697,2940),(3701,1921),(3709,1254),(3719,549),(3727,1899),(3733,2542),(3739,730),(3761,3564),(3767,1740),(3769,3428),(3779,18),(3793,2041),(3797,669),(3803,1322),(3821,3075),(3823,1511),(3833,1880),(3847,861),(3851,2549),(3853,422),(3863,791),(3877,3637),(3881,1460),(3889,2426),(3907,3107),(3911,2030),(3917,3488),(3919,1325),(3923,3045),(3929,580),(3931,1666),(3943,2685),(3947,2387),(3967,2588),(3989,19),(4001,362),(4003,2154),(4007,706),(4013,1395),(4019,3464),(4021,2853),(4027,326),(4049,2333),(4051,3453),(4057,908),(4073,834),(4079,2933),(4091,1539),(4093,1033),(4099,2557),(4111,1155),(4127,3675),(4129,1396),(4133,3208),(4139,611),(4153,2828),(4157,2514),(4159,812),(4177,2725),(4201,4181),(4211,381),(4217,743),(4219,221),(4229,3645),(4231,3002),(4241,3413),(4243,1677),(4253,2086),(4259,2454),(4261,3632),(4271,2827),(4273,468),(4283,877),(4289,3084),(4297,4031),(4327,3441),(4337,3862),(4339,1467),(4349,642),(4357,2220),(4363,2971),(4373,4019),(4391,4161),(4397,2031),(4409,21),(4421,400),(4423,2380),(4441,3151),(4447,360)]
private def pairs600 : List (ℕ × ℕ) := [(4451,3582),(4457,1422),(4463,2189),(4481,2966),(4483,491),(4493,920),(4507,4228),(4513,1139),(4517,3377),(4519,2819),(4523,280),(4547,4049),(4549,1538),(4561,1933),(4567,2327),(4583,4212),(4591,634),(4597,2999),(4603,3792),(4621,4599),(4637,817),(4639,243),(4643,1614),(4649,4007),(4651,3300),(4657,377),(4663,1843),(4673,2292),(4679,2696),(4691,3105),(4703,963),(4721,1776),(4723,1192),(4729,2950),(4733,293),(4751,2466),(4759,1609),(4783,3257),(4787,2895),(4789,935),(4793,4405),(4799,1394),(4801,663),(4813,3965),(4817,2225),(4831,4808),(4861,3449),(4871,3920),(4877,1556),(4889,2817),(4903,537),(4909,2361),(4919,3537),(4931,1855),(4933,1245),(4937,3691),(4943,306),(4951,1391),(4957,3942),(4967,4423),(4969,1680),(4973,3860),(4987,2541),(4993,3400),(4999,976),(5003,4598),(5009,1455),(5011,692),(5021,4758),(5023,4138),(5039,24),(5051,457),(5059,265),(5077,411),(5081,4089),(5087,1623),(5099,2938),(5101,4348),(5107,1143),(5113,560),(5119,2462),(5147,3848),(5153,319),(5167,4109),(5171,2684),(5179,1751),(5189,766),(5197,2648),(5209,1017),(5227,3410),(5231,4957),(5233,4311),(5237,2419),(5261,476),(5273,1833),(5279,4550),(5281,3747),(5297,1690),(5303,2601),(5309,3059)]
private def pairs700 : List (ℕ × ℕ) := [(5323,583),(5333,1092),(5347,5016),(5351,2013),(5381,2793),(5387,4797),(5393,4186),(5399,797),(5407,2755),(5413,3686),(5417,3276),(5419,1058),(5431,750),(5437,3547),(5441,5156),(5443,4484),(5449,4956),(5471,495),(5477,965),(5479,287),(5483,1906),(5501,4427),(5503,2175),(5507,1757),(5519,3180),(5521,4706),(5527,1237),(5531,3661),(5557,5213),(5563,1404),(5569,3474),(5573,345),(5581,1568),(5591,2902),(5623,3829),(5639,1638),(5641,779),(5647,3684),(5651,5355),(5653,4657),(5657,2613),(5659,5147),(5669,27),(5683,3058),(5689,298),(5693,1979),(5701,4045),(5711,4596),(5717,1824),(5737,1284),(5741,3800),(5743,629),(5749,2765),(5779,3605),(5783,358),(5791,1627),(5801,3011),(5807,5171),(5813,4512),(5821,2467),(5827,2969),(5839,1140),(5843,5370),(5849,1699),(5851,808),(5857,3821),(5861,5554),(5867,2710),(5869,5338),(5879,28),(5881,5853),(5897,1039),(5903,2052),(5923,2341),(5927,1891),(5939,3422),(5953,652),(5981,2250),(5987,4476),(6007,4777),(6011,3120),(6029,890),(6037,3076),(6043,4115),(6047,3657),(6053,5563),(6067,3958),(6073,5003),(6079,5529),(6089,29),(6091,6062),(6101,552),(6113,2125),(6121,4343),(6131,4934),(6133,2424),(6143,3013),(6151,5243),(6163,675),(6173,1264)]
private def pairs800 : List (ℕ × ℕ) := [(6197,4633),(6199,3867),(6203,384),(6211,1745),(6217,4944),(6221,3229),(6229,2106),(6247,3183),(6257,3784),(6263,5756),(6269,1821),(6271,866),(6277,4095),(6287,2904),(6299,30),(6301,6271),(6311,571),(6317,1113),(6323,2198),(6329,5455),(6337,513),(6343,2507),(6353,3116),(6359,3664),(6361,5422),(6367,1425),(6373,698),(6379,3068),(6389,4594),(6397,6001),(6421,1804),(6427,5111),(6449,952),(6451,2734),(6469,1263),(6473,5949),(6481,895),(6491,6151),(6521,590),(6529,342),(6547,530),(6551,5272),(6553,2590),(6563,3219),(6569,3785),(6571,5601),(6577,1472),(6581,4356),(6599,4745),(6607,6198),(6619,4129),(6637,5278),(6653,5164),(6659,983),(6661,2823),(6673,4544),(6679,1304),(6689,1943),(6691,924),(6701,6350),(6703,5522),(6709,6102),(6719,32),(6733,3623),(6737,1187),(6761,5441),(6763,2673),(6779,3906),(6781,5780),(6791,4495),(6793,744),(6803,1393),(6823,1722),(6827,5104),(6829,4260),(6833,423),(6841,1922),(6857,6106),(6863,5327),(6869,1014),(6871,2912),(6883,4687),(6899,2004),(6907,4506),(6911,6549),(6917,3195),(6947,1224),(6949,364),(6959,5998),(6961,4939),(6967,564),(6971,5610),(6977,2226),(6983,3425),(6991,5959),(6997,1566),(7001,4634),(7013,1436),(7019,5047),(7027,6592)]
private def pairs900 : List (ℕ × ℕ) := [(7039,4391),(7043,436),(7057,5612),(7069,2390),(7079,1045),(7103,6528),(7109,2065),(7121,6748),(7127,3292),(7129,6484),(7151,647),(7159,375),(7177,581),(7187,2293),(7193,3528),(7207,1613),(7211,4773),(7213,790),(7219,3472),(7229,5198),(7237,6789),(7243,1828),(7247,5418),(7253,449),(7283,5653),(7297,3718),(7307,4419),(7309,1427),(7321,1011),(7331,6947),(7333,6041),(7349,35),(7351,7316),(7369,386),(7393,2922),(7411,6317),(7417,1660),(7433,1522),(7451,2803),(7457,5575),(7459,4653),(7477,5946),(7481,3883),(7487,6667),(7489,2532),(7499,1107),(7507,3825),(7517,4546),(7523,6914),(7529,2187),(7537,4917),(7541,7146),(7547,3486),(7549,6866),(7559,36),(7561,7525),(7573,4075),(7577,1335),(7583,2636),(7589,6541),(7591,5386),(7603,3005),(7607,2427),(7621,6496),(7639,3674),(7643,1565),(7649,5500),(7669,4784),(7673,475),(7681,2158),(7687,6113),(7691,3992),(7699,2603),(7703,5979),(7717,3932),(7723,5259),(7727,4673),(7741,1069),(7753,6387),(7757,3583),(7759,7057),(7789,408),(7793,2709),(7817,2494),(7823,3837),(7829,4511),(7841,5190),(7853,1608),(7867,7380),(7873,1987),(7877,5889),(7879,4915),(7883,488),(7901,4101),(7907,7041),(7919,1169),(7927,4039),(7933,5402),(7937,4800),(7949,2309)]
private def pairs1000 : List (ℕ × ℕ) := [(7951,1098),(7963,6560),(7993,4301),(8009,6903),(8011,5684),(8017,649),(8039,4632),(8053,882),(8059,3876),(8069,5802),(8081,3040),(8087,6046),(8089,5046),(8093,501),(8101,2276),(8111,4210),(8117,7228),(8123,6305),(8147,4927),(8161,1127),(8167,5328),(8171,7743),(8179,7439),(8191,8152),(8209,430),(8219,7084),(8221,5833),(8231,6624),(8233,3254),(8237,2628),(8243,4043),(8263,905),(8269,3977),(8273,1694),(8287,7774),(8291,3119),(8293,2093),(8297,6203),(8311,2335),(8317,6614),(8329,2816),(8353,5688),(8363,7686),(8369,2431),(8377,5465),(8387,3874),(8389,7630),(8419,441),(8423,2928),(8429,7265),(8431,5982),(8443,3337),(8447,2695),(8461,7212),(8467,1895),(8501,3198),(8513,527),(8521,2394),(8527,6781),(8537,7602),(8539,2887),(8543,6631),(8563,5831),(8573,7879),(8581,1185),(8597,3971),(8599,7821),(8609,41),(8623,4640),(8627,1520),(8629,452),(8641,6131),(8647,700),(8663,4249),(8669,4995),(8677,1942),(8681,5746),(8689,4179),(8693,1780),(8699,6255),(8707,8168),(8713,2199),(8719,5439),(8731,2453),(8737,6948),(8741,4537),(8747,7789),(8753,6794),(8761,3713),(8779,1714),(8783,8072),(8803,7252),(8807,4068),(8819,42),(8821,8779),(8831,799),(8837,1557),(8839,463),(8849,7627),(8861,7131)]
private def pairs1100 : List (ℕ × ℕ) := [(8863,3503),(8867,2829),(8887,1989),(8893,974),(8923,2252),(8929,5570),(8933,553),(8941,2512),(8951,4646),(8963,6957),(8969,1324),(8971,3802),(8999,2614),(9001,1243),(9007,5876),(9011,8539),(9013,7425),(9029,43),(9041,818),(9043,4866),(9049,474),(9059,7808),(9067,734),(9091,7749),(9103,997),(9109,4381),(9127,8562),(9133,2305),(9137,6831),(9151,2571),(9157,7282),(9161,4755),(9173,7120),(9181,3891),(9187,4681),(9199,1796),(9203,8458),(9209,2675),(9221,8738),(9227,4262),(9239,44),(9241,9197),(9257,1631),(9277,751),(9281,7469),(9283,3669),(9293,4558),(9311,6163),(9319,4482),(9323,1909),(9337,8759),(9341,3514),(9343,2358),(9349,5832),(9371,4864),(9377,8350),(9391,3980),(9397,4788),(9403,6403),(9413,8651),(9419,2736),(9421,1301),(9431,8937),(9433,7771),(9437,4359),(9439,8585),(9461,856),(9463,5092),(9467,1668),(9473,3293),(9479,8170),(9491,7638),(9497,3030),(9511,8107),(9521,6302),(9533,1952),(9539,6859),(9547,8956),(9551,3593),(9587,8537),(9601,4069),(9613,6546),(9619,1878),(9623,8844),(9629,2797),(9631,1330),(9643,7944),(9649,8776),(9661,9615),(9677,1705),(9679,507),(9689,8351),(9697,785),(9719,5600),(9721,8286),(9733,1066),(9739,4684),(9743,1995),(9749,7010),(9767,7302)]
private def pairs1200 : List (ℕ × ℕ) := [(9769,6094),(9781,2748),(9787,7783),(9791,5082),(9803,7609),(9811,4158),(9817,5002),(9829,1919),(9833,9037),(9839,2858),(9851,9335),(9857,4553),(9859,8967),(9871,9824),(9883,5318),(9887,1742),(9901,7025),(9907,802),(9923,4867),(9929,5721),(9931,8465),(9941,6580),(9949,4785),(9967,9350),(9973,2517),(10007,8911),(10009,3384),(10037,6070),(10039,1960),(10061,9534),(10067,4650),(10069,9158),(10079,48),(10091,913),(10093,5431),(10099,529),(10103,3512),(10111,7174),(10133,4970),(10139,5842),(10141,8644),(10151,6719),(10159,4886),(10163,2081),(10169,7312),(10177,9547),(10181,3830),(10193,631),(10211,5300),(10223,7935),(10243,6975),(10247,6197),(10253,9423),(10259,2980),(10267,6698),(10271,9733),(10273,8463),(10289,49),(10301,932),(10303,5544),(10313,3585),(10321,7323),(10331,8314),(10333,4084),(10337,3298),(10343,5073),(10357,2318),(10369,4987),(10391,3909),(10399,6487),(10427,9285),(10429,3526),(10433,8098),(10453,7118),(10457,6324),(10459,2042),(10463,9616),(10477,6835),(10487,4844),(10499,50),(10501,10451),(10513,5657),(10529,9075),(10531,7472),(10559,6084),(10567,2365),(10589,7614),(10597,9941),(10601,3988),(10607,7930),(10613,657),(10627,8451),(10631,5518),(10639,3597),(10651,4514),(10657,5430),(10663,7261),(10667,6451),(10687,6972),(10691,10131)]
private def pairs1300 : List (ℕ × ℕ) := [(10709,51),(10711,10660),(10723,5770),(10729,562),(10733,3731),(10739,9256),(10753,4250),(10771,9181),(10781,7136),(10789,5189),(10799,7765),(10831,3043),(10837,8618),(10847,9659),(10853,8424),(10859,1603),(10861,4603),(10867,5537),(10883,10002),(10889,3163),(10891,1504),(10903,8982),(10909,9922),(10937,1927),(10939,573),(10949,9437),(10957,887),(10973,5382),(10979,6326),(10987,2459),(10993,1204),(11003,2253),(11027,8244),(11047,8785),(11057,9846),(11059,3739),(11069,1634),(11071,4692),(11083,7547),(11087,6705),(11093,10195),(11113,9155),(11117,5135),(11119,10113),(11131,11078),(11149,584),(11159,9618),(11161,7919),(11171,8990),(11173,4416),(11177,3566),(11197,2506),(11213,2296),(11239,7011),(11243,696),(11251,3161),(11257,8952),(11261,5845),(11273,8750),(11279,1665),(11287,5751),(11299,2206),(11311,1562),(11317,7383),(11321,10728),(11329,10304),(11351,1027),(11353,6109),(11369,9799),(11383,4499),(11393,5588),(11399,6568),(11411,7553),(11423,2339),(11437,10729),(11443,2888),(11447,8558),(11467,9119),(11471,5954),(11483,8913),(11489,1696),(11491,4870),(11497,5858),(11503,7833),(11519,3346),(11527,7520),(11549,55),(11551,11496),(11579,9980),(11587,938),(11593,4582),(11597,3700),(11617,2600),(11621,7692),(11633,2382),(11657,8715),(11677,9286),(11681,6063),(11689,3952),(11699,1727)]
private def pairs1400 : List (ℕ × ℕ) := [(11701,4959),(11717,7086),(11719,2288),(11731,1620),(11743,9674),(11777,2075),(11779,617),(11783,4096),(11789,10161),(11801,9497),(11807,3767),(11813,5794),(11821,10076),(11827,2647),(11831,7831),(11833,1296),(11839,5694),(11863,2994),(11867,8872),(11887,9453),(11897,10594),(11903,9239),(11909,1758),(11923,8119),(11927,7213),(11933,10967),(11939,3468),(11941,1649),(11953,9847),(11959,10877),(11969,57),(11971,11914),(11981,1084),(11987,2112),(12007,972),(12011,9666),(12037,2694),(12041,7970),(12043,1319),(12049,5795),(12071,4541),(12073,3047),(12097,9620),(12101,6281),(12107,10781),(12109,4094),(12113,9402),(12119,1789),(12143,11160),(12149,3529),(12157,7931),(12161,11524),(12163,10020),(12197,2149),(12203,4242),(12211,8664),(12227,3901),(12239,7052),(12241,10434),(12251,8109),(12253,1342),(12263,2511),(12269,8822),(12277,11517),(12281,4620),(12289,7666),(12301,3456),(12323,9565),(12329,1820),(12343,8405),(12347,7467),(12373,10193),(12377,5717),(12379,11259),(12391,12332),(12401,1122),(12409,650),(12413,4315),(12421,8813),(12433,4914),(12437,3968),(12451,10613),(12457,2788),(12473,2554),(12479,8973),(12487,11714),(12491,4699),(12497,9343),(12503,774),(12511,3515),(12517,9954),(12527,11155),(12539,1851),(12541,5315),(12547,6393),(12553,8548),(12569,3651),(12577,8205),(12583,10366),(12589,11450)]
private def pairs1500 : List (ℕ × ℕ) := [(12601,12541),(12611,1141),(12613,6787),(12619,661),(12637,1023),(12641,10173),(12647,4035),(12653,6206),(12659,7294),(12671,8387),(12689,9124),(12697,11911),(12703,3206),(12713,787),(12721,3574),(12739,4307),(12743,9891),(12757,6500),(12763,8691),(12781,1765),(12791,12121),(12799,11641),(12809,61),(12821,1160),(12823,6900),(12829,672),(12841,9111),(12853,5080),(12889,6199),(12893,2640),(12899,9275),(12907,12108),(12911,4857),(12917,9657),(12919,8059),(12923,800),(12941,6717),(12953,10054),(12959,1913),(12967,6607),(12973,8834),(12979,2534),(12983,11932),(13001,12320),(13003,10712),(13007,6008),(13009,11832),(13033,7013),(13037,2297),(13043,4534),(13049,11247),(13063,5163),(13093,1434),(13099,6300),(13103,2683),(13109,9426),(13121,4936),(13127,9814),(13147,10455),(13151,6826),(13159,4449),(13163,10217),(13171,5582),(13177,6714),(13183,8977),(13187,7975),(13217,6105),(13219,12023),(13229,63),(13241,1198),(13249,694),(13259,11428),(13267,1074),(13291,11329),(13297,2976),(13309,6401),(13313,2726),(13327,12502),(13331,5015),(13337,9971),(13339,8321),(13367,11903),(13381,5671),(13397,8102),(13399,2616),(13411,1852),(13417,8753),(13421,12718),(13441,13377),(13451,1217),(13457,2371),(13463,4680),(13469,11609),(13477,1091),(13487,4303),(13499,7778),(13513,1480),(13523,2769),(13537,12699),(13553,839)]
private def pairs1600 : List (ℕ × ℕ) := [(13567,10789),(13577,12090),(13591,5760),(13597,6928),(13613,12511),(13619,3956),(13627,8890),(13633,11231),(13649,65),(13669,716),(13679,11790),(13681,9707),(13687,1108),(13691,11018),(13693,5412),(13697,4370),(13709,7899),(13711,11687),(13721,9082),(13723,1503),(13729,6603),(13751,5173),(13757,10285),(13759,8583),(13763,852),(13781,7153),(13789,4662),(13799,2037),(13807,7035),(13829,4017),(13831,1910),(13841,13116),(13859,66),(13873,7465),(13877,2445),(13879,727),(13883,4826),(13901,11187),(13903,5495),(13907,4437),(13913,6824),(13921,11866),(13931,9221),(13933,1526),(13963,3524),(13967,10442),(13997,12464),(13999,4733),(14009,2068),(14011,5938),(14029,2739),(14033,12897),(14051,13315),(14057,6493),(14071,14004),(14081,1274),(14083,7578),(14087,2482),(14107,1142),(14143,1549),(14149,6805),(14153,2898),(14159,10181),(14173,3577),(14177,10599),(14197,11290),(14207,12651),(14221,6027),(14243,13090),(14249,4139),(14251,1968),(14281,14213),(14293,7691),(14303,4972),(14321,11525),(14323,5661),(14327,4571),(14341,12224),(14347,3211),(14369,10332),(14387,10756),(14389,8976),(14401,4046),(14407,11457),(14411,7480),(14419,4875),(14423,11195),(14431,6116),(14437,7356),(14447,8737),(14449,2821),(14461,1997),(14479,13169),(14489,69),(14503,7804),(14519,12514),(14533,5744),(14537,4638),(14543,7133),(14549,8383)]
private def pairs1700 : List (ℕ × ℕ) := [(14551,12403),(14557,3258),(14561,9638),(14563,1595),(14591,5489),(14593,3683),(14621,7589),(14627,13025),(14629,4946),(14633,11358),(14639,2161),(14653,9978),(14657,8864),(14669,4261),(14683,12096),(14699,70),(14713,7917),(14717,2593),(14723,5118),(14731,10452),(14737,1193),(14741,11863),(14747,4705),(14753,7236),(14759,8504),(14767,3305),(14771,9777),(14779,7108),(14783,3027),(14797,13881),(14813,917),(14821,4164),(14827,11791),(14831,7698),(14843,11521),(14851,6294),(14867,8991),(14869,2903),(14879,4322),(14887,9712),(14891,14111),(14897,6881),(14923,8030),(14929,782),(14939,12876),(14947,1210),(14951,12032),(14957,4772),(14969,8625),(14983,1641),(15013,3789),(15017,11227),(15031,4223),(15053,11684),(15061,6383),(15073,10264),(15077,9118),(15083,13862),(15091,2084),(15101,14310),(15107,6978),(15121,15049),(15131,1369),(15137,2667),(15139,793),(15149,13057),(15161,12201),(15173,7442),(15187,3399),(15193,1664),(15199,7310),(15217,14275),(15227,11384),(15233,943),(15241,4282),(15259,5159),(15263,11847),(15269,2254),(15271,6472),(15277,7784),(15287,9245),(15289,2985),(15299,4444),(15307,9986),(15313,12615),(15319,13933),(15329,73),(15331,15258),(15349,804),(15359,13238),(15361,10899),(15373,6076),(15377,4906),(15383,7545),(15391,13119),(15401,10194),(15413,3156),(15427,14472),(15439,9631),(15443,956)]
private def pairs1800 : List (ℕ × ℕ) := [(15451,4341),(15461,8025),(15467,13773),(15473,12010),(15493,10550),(15497,9372),(15511,2142),(15527,7172),(15541,15467),(15551,1407),(15559,815),(15569,13419),(15581,12539),(15583,6159),(15601,13298),(15607,3493),(15619,7512),(15629,11238),(15641,5884),(15643,3948),(15647,11698),(15649,9762),(15661,4400),(15667,12459),(15671,8134),(15679,5301),(15683,12173),(15727,10260),(15731,14907),(15733,12961),(15737,7269),(15739,14315),(15749,75),(15761,1426),(15767,2778),(15773,5483),(15787,1278),(15791,12708),(15797,5040),(15803,7751),(15809,9109),(15817,3540),(15823,1733),(15859,9893),(15877,12626),(15881,8243),(15887,14147),(15889,5372),(15901,6739),(15907,8105),(15913,10836),(15919,3108),(15923,14634),(15937,10397),(15959,76),(15971,1445),(15973,8595),(15991,11346),(16001,12877),(16007,5107),(16033,1756),(16057,15063),(16061,6042),(16063,4054),(16067,12012),(16069,10024),(16073,995),(16087,12793),(16091,8352),(16097,14334),(16103,12499),(16111,6828),(16127,9753),(16139,4688),(16141,2229),(16183,8708),(16187,2852),(16189,848),(16193,5629),(16217,5174),(16223,7957),(16229,9351),(16231,13835),(16249,7815),(16253,3328),(16267,15260),(16273,4107),(16301,8461),(16319,2409),(16333,11122),(16339,3190),(16349,4749),(16361,15504),(16363,13480),(16369,14888),(16381,16303),(16411,11644),(16417,1329),(16421,13215),(16427,5241)]
private def pairs1900 : List (ℕ × ℕ) := [(16433,8060),(16447,3681),(16451,10889),(16453,1802),(16477,15457),(16481,6200),(16487,12326),(16493,1021),(16519,5585),(16529,2440),(16547,10007),(16553,15213),(16561,2287),(16567,10808),(16573,13653),(16603,8934),(16607,2926),(16619,14324),(16631,13384),(16633,6574),(16649,9593),(16651,14193),(16657,3728),(16661,11028),(16673,3414),(16691,6279),(16693,4213),(16699,10417),(16703,1034),(16729,5656),(16741,7095),(16747,8533),(16759,3272),(16763,15406),(16787,7754),(16811,1521),(16823,5848),(16829,14505),(16831,11942),(16843,6657),(16871,11167),(16879,8118),(16883,3457),(16889,12144),(16901,6358),(16903,4266),(16921,4754),(16927,13461),(16931,8788),(16937,15082),(16943,13151),(16963,11551),(16979,4932),(16981,2345),(16987,11082),(16993,13999),(17011,16930),(17021,1540),(17027,3000),(17029,892),(17033,5921),(17041,12091),(17047,1380),(17053,6740),(17077,3822),(17093,3500),(17099,12295),(17107,16048),(17117,12797),(17123,1060),(17137,13628),(17159,2533),(17167,8747),(17183,15792),(17189,4993),(17191,2374),(17203,14172),(17207,7948),(17209,15652),(17231,1559),(17239,903),(17257,1397),(17291,11445),(17293,1894),(17299,8320),(17317,16245),(17321,6516),(17327,12954),(17333,1073),(17341,4872),(17351,9006),(17359,5869),(17377,8854),(17383,11837),(17387,10515),(17389,3395),(17393,15985),(17401,2403),(17417,8045),(17419,15843)]
private def pairs2000 : List (ℕ × ℕ) := [(17431,17348),(17443,9386),(17449,914),(17467,1414),(17471,14060),(17477,5576),(17483,8575),(17489,10077),(17491,14909),(17497,3916),(17509,8421),(17519,12597),(17539,10941),(17551,4931),(17569,5940),(17573,13640),(17579,2595),(17581,7451),(17597,10642),(17599,3436),(17609,5115),(17623,14518),(17627,8142),(17657,3111),(17659,925),(17669,15229),(17681,14229),(17683,6989),(17707,3963),(17713,1940),(17729,12748),(17737,16639),(17747,13268),(17749,11072),(17761,4990),(17783,13803),(17789,2626),(17791,7540),(17807,10769),(17827,11630),(17837,8239),(17839,16225),(17851,17766),(17863,9612),(17881,12687),(17891,14398),(17903,8781),(17909,10319),(17911,15267),(17921,11862),(17923,1963),(17929,8623),(17939,12899),(17957,13425),(17959,11203),(17971,5049),(17977,14296),(17981,9333),(17987,16017),(17989,6082),(18013,12266),(18041,17096),(18043,14864),(18047,8336),(18049,16416),(18059,86),(18061,17975),(18077,3185),(18089,15591),(18097,1465),(18119,10440),(18121,15446),(18127,4057),(18131,12001),(18133,1986),(18143,3715),(18149,13050),(18169,11334),(18181,5108),(18191,9442),(18199,6153),(18211,7718),(18217,9282),(18223,12409),(18229,3559),(18233,16757),(18251,17295),(18253,15037),(18257,8433),(18269,87),(18287,3222),(18289,958),(18301,12985),(18307,1482),(18311,14736),(18313,7238),(18329,10561),(18341,12140),(18353,3758),(18367,17230)]
private def pairs2100 : List (ℕ × ℕ) := [(18371,6911),(18379,11465),(18397,14630),(18401,9551),(18413,14292),(18427,9389),(18433,12552),(18439,3600),(18443,16950),(18451,2548),(18457,12041),(18461,17494),(18481,18393),(18493,9951),(18503,6432),(18517,1499),(18521,14905),(18523,7321),(18539,10682),(18541,15804),(18553,2032),(18583,4690),(18587,13896),(18593,1151),(18617,16578),(18637,9496),(18661,2577),(18671,17693),(18679,16989),(18691,18602),(18701,1692),(18713,6505),(18719,16134),(18731,15074),(18743,9193),(18749,10803),(18757,4198),(18773,3844),(18787,17624),(18793,4743),(18797,14053),(18803,1164),(18839,2781),(18859,3682),(18869,5481),(18899,90),(18911,1711),(18913,10177),(18917,3333),(18919,991),(18947,6045),(18959,10924),(18973,2078),(18979,9128),(19001,7148),(19009,11858),(19013,1177),(19031,9878),(19037,16952),(19051,8074),(19069,3723),(19073,17529),(19079,5542),(19081,2635),(19087,12452),(19121,1730),(19139,16496),(19141,13581),(19157,6112),(19163,9399),(19181,12696),(19183,2101),(19207,18018),(19211,7227),(19213,4849),(19219,11989),(19231,5403),(19237,15298),(19249,6508),(19259,2843),(19267,9817),(19273,13124),(19289,5603),(19301,18290),(19309,17562),(19319,92),(19333,10403),(19373,9502),(19379,11166),(19381,16520),(19387,4339),(19391,12835),(19403,3973),(19417,18215),(19421,7306),(19423,4902),(19427,14524),(19429,12120),(19433,1203),(19441,5462)]
private def pairs2200 : List (ℕ × ℕ) := [(19447,15465),(19457,17326),(19463,15107),(19469,2874),(19471,8252),(19477,9924),(19483,13267),(19489,3805),(19501,2693),(19507,12726),(19531,19438),(19541,1768),(19543,10516),(19553,6797),(19559,16858),(19571,15750),(19577,6246),(19583,9605),(19597,4386),(19603,2147),(19609,9431),(19661,10205),(19681,8341),(19687,10031),(19697,11912),(19699,3846),(19709,5725),(19717,12863),(19727,9112),(19739,94),(19751,1787),(19753,10629),(19759,1035),(19763,6870),(19777,1601),(19793,9708),(19801,16878),(19813,2170),(19819,9532),(19841,7464),(19843,5008),(19853,1229),(19861,5580),(19867,15799),(19889,2936),(19891,8430),(19913,18301),(19919,5786),(19927,13000),(19937,9209),(19949,95),(19961,1806),(19963,10742),(19973,6943),(19979,17220),(19991,16088),(19993,7902),(19997,6380),(20011,17057),(20021,13252),(20023,2193),(20029,9633),(20047,18806),(20051,7543),(20063,1242),(20071,5639),(20089,6792),(20101,8519),(20107,10245),(20113,13696),(20117,12166),(20123,18494),(20129,5847),(20143,16594),(20147,9306),(20149,18326),(20161,20065),(20173,10855),(20177,3555),(20183,7016),(20201,16257),(20219,11650),(20231,13391),(20233,2216),(20249,14560),(20261,7622),(20269,12644),(20287,16133),(20297,18074),(20323,13839),(20327,12293),(20333,18687),(20341,2809),(20347,13274),(20353,16767),(20357,9403),(20359,18517),(20369,97),(20389,1068),(20393,7089)]
private def pairs2300 : List (ℕ × ℕ) := [(20399,17582),(20407,1652),(20411,16426),(20431,17415),(20441,13530),(20443,2239),(20477,15309),(20479,12775),(20483,1268),(20507,18261),(20509,6934),(20521,8697),(20533,13982),(20543,18880),(20549,5969),(20551,2838),(20563,16940),(20593,11081),(20599,1079),(20611,14624),(20627,6581),(20639,11892),(20641,17594),(20663,4231),(20681,7780),(20693,1281),(20707,16467),(20717,18448),(20719,7005),(20731,8786),(20743,14125),(20747,12547),(20749,4051),(20753,19073),(20759,6030),(20771,19683),(20773,17113),(20789,99),(20807,3666),(20809,1090),(20849,12013),(20857,4668),(20873,4274),(20879,15013),(20887,19594),(20897,15623),(20899,13037),(20903,1294),(20921,10859),(20929,7076),(20939,3091),(20947,10673),(20959,4092),(20963,19266),(20981,19882),(20983,17286),(21001,20901),(21011,1901),(21013,11307),(21017,3703),(21019,1101),(21023,7308),(21031,14922),(21059,12134),(21061,17952),(21067,4715),(21089,15164),(21101,7938),(21107,15780),(21121,5934),(21139,7147),(21143,16411),(21149,3122),(21157,10780),(21163,14411),(21169,4133),(21179,6152),(21187,13822),(21191,20081),(21193,17459),(21211,21110),(21221,1920),(21227,3740),(21247,1720),(21269,12255),(21277,4762),(21283,2331),(21313,5379),(21317,15937),(21319,13299),(21323,1320),(21341,11077),(21347,19009),(21377,12928),(21379,4174),(21383,19652),(21391,2954),(21397,13959),(21401,20280),(21407,9888)]
private def pairs2400 : List (ℕ × ℕ) := [(21419,102),(21433,11533),(21467,6849),(21481,18310),(21487,4809),(21491,14225),(21493,2354),(21499,10340),(21503,4403),(21517,20185),(21521,8096),(21523,5432),(21529,13430),(21557,19196),(21559,7289),(21563,16737),(21569,3184),(21577,10994),(21587,13055),(21589,4215),(21599,6274),(21601,2983),(21611,20479),(21613,17805),(21617,9985),(21647,3814),(21649,1134),(21661,15369),(21673,8566),(21683,10635),(21701,14364),(21713,4446),(21727,20382),(21737,16251),(21739,13561),(21751,6111),(21757,17302),(21767,19383),(21773,16900),(21787,11101),(21799,4256),(21803,20038),(21817,14233),(21821,20678),(21839,104),(21841,21737),(21851,1977),(21859,1145),(21863,7600),(21871,15518),(21881,17609),(21893,10738),(21911,14503),(21929,15768),(21937,20579),(21943,5538),(21961,6170),(21977,19570),(21991,9320),(21997,11208),(22003,14983),(22013,20231),(22027,14370),(22031,20877),(22037,10179),(22039,20045),(22051,21946),(22063,11872),(22067,3888),(22073,7673),(22079,19030),(22091,17778),(22093,8732),(22109,12739),(22111,18847),(22123,2423),(22129,10643),(22133,4532),(22147,20776),(22153,5591),(22157,16565),(22159,13823),(22171,6229),(22189,7502),(22193,17226),(22229,6457),(22247,10276),(22259,106),(22271,2015),(22273,11985),(22277,3925),(22279,1167),(22283,7746),(22291,15816),(22303,8815),(22307,7117),(22343,4575),(22349,16070),(22367,16722),(22369,13954)]
private def pairs2500 : List (ℕ × ℕ) := [(22381,6288),(22391,11622),(22397,19944),(22409,3308),(22433,20617),(22441,3099),(22447,14644),(22453,18497),(22469,107),(22481,2034),(22483,12098),(22501,15965),(22511,18116),(22531,19205),(22541,14920),(22543,2469),(22549,10845),(22567,21170),(22571,8491),(22573,5697),(22613,17552),(22619,3339),(22621,9587),(22637,13690),(22639,4420),(22643,20810),(22651,3128),(22669,20618),(22679,108),(22691,2053),(22697,3999),(22699,1189),(22709,19573),(22717,1839),(22721,18285),(22727,7251),(22739,13102),(22741,19384),(22751,15059),(22769,16372),(22777,21367),(22783,5750),(22787,17036),(22807,18137),(22811,11840),(22817,20318),(22853,21003),(22859,6640),(22861,3157),(22871,21673),(22877,10567),(22901,2072),(22907,4036),(22921,16263),(22937,7318),(22943,11253),(22961,15198),(22963,2515),(22973,4704),(22993,5803),(23003,1424),(23011,6465),(23017,18304),(23021,11949),(23027,20505),(23029,7786),(23039,3401),(23041,9765),(23053,15698),(23057,13944),(23059,4502),(23063,21196),(23071,3186),(23081,21872),(23087,10664),(23099,110),(23117,4073),(23131,16412),(23143,9147),(23159,13344),(23167,5185),(23173,2538),(23189,16674),(23197,21761),(23201,8728),(23203,5856),(23209,14478),(23227,18471),(23251,9854),(23269,4543),(23279,6762),(23291,22071),(23293,19189),(23297,10761),(23311,23200),(23321,2110),(23327,4110),(23333,8111),(23339,20116),(23357,7452)]
private def pairs2600 : List (ℕ × ℕ) := [(23369,13465),(23371,19921),(23399,16825),(23417,17507),(23431,6583),(23447,20879),(23459,3463),(23473,15984),(23497,15329),(23509,21382),(23531,2129),(23537,4147),(23539,1233),(23549,20297),(23557,1907),(23561,18961),(23563,9313),(23567,7519),(23581,20100),(23593,2584),(23599,11350),(23603,4833),(23609,16976),(23623,5962),(23627,17664),(23629,14740),(23633,1463),(23663,18367),(23669,3494),(23671,10032),(23677,12064),(23687,14325),(23689,4625),(23719,21573),(23741,2148),(23743,12776),(23747,4184),(23753,8257),(23761,16859),(23767,1924),(23773,9396),(23789,13707),(23801,15754),(23813,4876),(23819,17127),(23827,22352),(23831,8965),(23833,6015),(23857,18972),(23869,8070),(23873,18530),(23879,3525),(23887,12171),(23893,16270),(23899,4666),(23909,6945),(23911,3302),(23917,15603),(23929,21764),(23957,4221),(23971,17008),(23977,1941),(23981,19299),(23993,11768),(24001,20458),(24007,5373),(24019,11552),(24023,4919),(24029,17278),(24043,6068),(24049,15002),(24061,6760),(24071,12494),(24077,21440),(24083,18693),(24091,10210),(24097,12278),(24103,16413),(24107,14579),(24109,4707),(24113,22161),(24121,3331),(24133,19881),(24137,11149),(24151,24036),(24169,1266),(24179,20840),(24181,17157),(24197,7720),(24203,11871),(24223,2653),(24229,11653),(24239,17429),(24247,22746),(24251,9123),(24281,12603),(24317,14706),(24329,7067),(24337,15877),(24359,116)]
private def pairs2700 : List (ℕ × ℕ) := [(24371,2205),(24373,13115),(24379,1277),(24391,17306),(24407,7787),(24413,11974),(24419,14070),(24421,20816),(24439,11754),(24443,5005),(24469,15264),(24473,1515),(24481,6878),(24499,8283),(24509,3618),(24517,12492),(24527,14833),(24533,22547),(24547,16014),(24551,23265),(24571,24454),(24593,8549),(24611,19806),(24623,12077),(24631,20995),(24659,17731),(24671,9281),(24677,18449),(24683,1528),(24691,6937),(24697,19640),(24709,8354),(24733,16842),(24749,7189),(24763,20400),(24767,11440),(24781,24663),(24793,13341),(24799,1299),(24809,21383),(24821,19975),(24841,21174),(24847,5561),(24851,16449),(24859,11956),(24877,23337),(24889,15526),(24907,19807),(24917,22188),(24919,8425),(24923,19345),(24943,16985),(24953,22933),(24967,16288),(24971,23663),(24977,11537),(24979,22719),(24989,119),(25013,8695),(25031,20144),(25033,9894),(25037,7988),(25057,5608),(25073,5134),(25087,23534),(25097,18763),(25111,7055),(25117,19974),(25121,13039),(25127,22375),(25147,12813),(25153,17128),(25163,23126),(25169,7311),(25171,3476),(25183,20746),(25189,22910),(25219,1321),(25229,21745),(25237,2043),(25243,9977),(25247,8055),(25253,12386),(25261,21532),(25301,9518),(25303,6386),(25307,18920),(25309,15788),(25321,7114),(25339,8567),(25343,19671),(25349,3742),(25357,12920),(25367,15341),(25373,23319),(25391,24061),(25409,121),(25411,25290),(25423,13680),(25439,21926)]
private def pairs2800 : List (ℕ × ℕ) := [(25447,2060),(25453,10060),(25457,8122),(25463,12489),(25469,14675),(25471,21711),(25523,1580),(25537,20308),(25541,13257),(25561,10833),(25577,15468),(25579,4994),(25583,23512),(25589,7433),(25601,24260),(25603,21092),(25609,23292),(25621,25499),(25633,13793),(25639,1343),(25643,8914),(25657,2077),(25667,8189),(25673,12592),(25679,14796),(25693,2814),(25703,5263),(25717,24125),(25733,1593),(25741,7232),(25747,20475),(25759,8709),(25763,19997),(25771,10922),(25793,23705),(25799,7494),(25801,3563),(25819,23483),(25841,2338),(25847,4554),(25849,1354),(25867,2094),(25873,10226),(25889,14917),(25903,2837),(25913,5306),(25919,18637),(25931,9755),(25933,6545),(25939,16181),(25943,1606),(25951,7291),(25969,8780),(25981,11011),(25997,15722),(25999,5076),(26003,23898),(26017,16973),(26021,24658),(26029,23674),(26041,25917),(26053,14019),(26083,10309),(26099,15038),(26107,5843),(26111,17283),(26113,2860),(26119,12562),(26141,9834),(26153,1619),(26161,7350),(26171,13584),(26177,23310),(26183,20323),(26189,3866),(26203,17843),(26209,5117),(26227,17110),(26237,12119),(26249,125),(26251,26126),(26261,2376),(26263,14132),(26267,4628),(26293,10392),(26297,8390),(26309,15159),(26317,5890),(26321,17422),(26339,18939),(26347,24716),(26357,19705),(26371,7409),(26387,23497),(26393,20486),(26399,3897),(26407,13455),(26417,15976),(26423,24284),(26431,3650)]
private def pairs2900 : List (ℕ × ℕ) := [(26437,17247),(26449,24056),(26459,126),(26479,1387),(26489,22831),(26497,2145),(26501,21327),(26513,13004),(26539,12764),(26557,24913),(26561,9992),(26573,1645),(26591,13802),(26597,23684),(26627,16103),(26633,24477),(26641,3679),(26647,17384),(26669,127),(26681,2414),(26683,14358),(26687,4702),(26693,9279),(26699,23012),(26701,18945),(26711,21496),(26713,10558),(26717,8524),(26723,13107),(26729,15401),(26731,22785),(26737,5984),(26759,19241),(26777,20019),(26783,1658),(26801,13911),(26813,20812),(26821,11367),(26833,18272),(26839,5240),(26849,7799),(26861,25454),(26863,22130),(26879,128),(26881,26753),(26891,2433),(26893,14471),(26903,9352),(26921,21665),(26927,8591),(26947,6031),(26951,17839),(26953,2952),(26959,12966),(26981,10150),(26987,20176),(26993,1671),(27011,14020),(27017,24058),(27031,11456),(27043,18415),(27059,7860),(27061,3737),(27067,17658),(27073,22303),(27077,12507),(27091,26962),(27103,14584),(27107,4776),(27109,1420),(27127,2196),(27143,13313),(27179,19543),(27191,10229),(27197,20333),(27211,7645),(27239,4021),(27241,11545),(27253,18558),(27259,5322),(27271,3766),(27277,17795),(27281,25852),(27283,22476),(27299,130),(27329,23555),(27337,2213),(27361,23322),(27367,6125),(27397,25701),(27407,20490),(27409,17098),(27427,21811),(27431,14238),(27437,24432),(27449,4052),(27457,13990),(27479,7982),(27481,3795),(27487,17932)]
private def pairs3000 : List (ℕ × ℕ) := [(27509,131),(27527,4850),(27529,1442),(27539,23736),(27541,19541),(27551,22172),(27581,18256),(27583,3021),(27611,10387),(27617,20647),(27631,7763),(27647,24619),(27653,21464),(27673,18844),(27689,8043),(27691,3824),(27697,18069),(27701,26250),(27733,14923),(27737,4887),(27739,1453),(27743,9644),(27749,23917),(27751,19690),(27763,10973),(27767,8859),(27773,13622),(27779,16006),(27791,18395),(27793,3044),(27799,13370),(27803,5693),(27809,19996),(27817,26095),(27823,7022),(27827,20804),(27847,22145),(27851,14456),(27883,18987),(27893,25635),(27901,3853),(27917,12895),(27919,25393),(27941,2528),(27943,15036),(27947,4924),(27953,9717),(27961,19839),(27967,2264),(27983,13725),(27997,6266),(28001,18534),(28019,20147),(28027,26292),(28031,10545),(28051,7881),(28057,22312),(28069,9490),(28081,11901),(28087,14311),(28097,16992),(28099,5486),(28109,8165),(28111,3882),(28123,23168),(28151,2547),(28163,9790),(28181,22679),(28183,11139),(28201,24038),(28211,18673),(28219,13572),(28229,20298),(28277,25180),(28279,9561),(28283,21953),(28289,4176),(28297,14418),(28307,17119),(28309,5527),(28319,8226),(28349,135),(28351,28216),(28387,2298),(28393,11222),(28403,13931),(28409,16369),(28411,24217),(28429,13673),(28433,5822),(28439,20449),(28447,26686),(28463,1762),(28477,22646),(28493,22116),(28499,4207),(28513,19416),(28517,17246),(28537,18617),(28541,27046)]
private def pairs3100 : List (ℕ × ℕ) := [(28547,13186),(28549,25966),(28559,136),(28571,2585),(28573,15375),(28579,1497),(28591,20286),(28597,2315),(28603,11305),(28607,9127),(28619,16490),(28621,24396),(28627,6407),(28631,18951),(28643,5865),(28649,20600),(28657,26883),(28661,10782),(28663,7234),(28669,17884),(28687,22813),(28697,25554),(28703,22279),(28711,12168),(28723,19559),(28729,5609),(28751,27245),(28753,23687),(28759,26157),(28771,28634),(28789,1508),(28793,10009),(28807,2332),(28813,11388),(28817,9194),(28837,6454),(28843,3159),(28859,20751),(28867,27080),(28871,10861),(28879,18015),(28901,15001),(28909,9774),(28921,12257),(28927,14739),(28933,19702),(28949,8409),(28961,27444),(28979,138),(29009,25003),(29017,2349),(29021,23355),(29023,11471),(29027,9261),(29033,14240),(29059,13976),(29063,5951),(29077,27277),(29101,8176),(29123,22605),(29129,4300),(29131,12346),(29137,14846),(29147,17627),(29153,26793),(29167,19028),(29173,24033),(29179,26539),(29191,29052),(29201,2642),(29207,5146),(29209,1530),(29221,20733),(29231,23524),(29243,14343),(29251,24933),(29269,14077),(29287,27474),(29297,21903),(29303,1814),(29311,8235),(29327,26115),(29333,22768),(29339,4331),(29347,14953),(29363,26986),(29383,24206),(29387,13574),(29389,26730),(29399,140),(29401,29261),(29411,2661),(29423,10228),(29429,25365),(29437,2383),(29443,11637),(29453,14446),(29473,3228),(29483,6037),(29501,11098)]
private def pairs3200 : List (ℕ × ℕ) := [(29527,23481),(29531,15328),(29537,26302),(29567,17881),(29569,5773),(29573,27179),(29581,4085),(29587,19302),(29599,26921),(29611,29470),(29629,1552),(29633,10301),(29641,21031),(29663,14549),(29669,17095),(29671,25291),(29683,3251),(29717,22217),(29723,1840),(29741,15437),(29753,23094),(29759,4393),(29761,12613),(29789,8653),(29803,24552),(29819,142),(29833,16053),(29837,5257),(29851,21180),(29863,11803),(29867,9529),(29873,14652),(29879,17216),(29881,25470),(29917,28065),(29921,11256),(29927,22374),(29947,23815),(29959,10129),(29983,20417),(29989,5855),(30011,28439),(30013,24725),(30029,143),(30047,5294),(30059,25908),(30071,24200),(30089,17337),(30091,25649),(30097,6736),(30103,3297),(30109,14481),(30113,6166),(30119,21657),(30133,7605),(30137,22531),(30139,18801),(30161,15655),(30169,10200),(30181,12791),(30187,15381),(30197,18262),(30203,27758),(30211,4172),(30223,24898),(30241,30097),(30253,16279),(30259,1585),(30269,26089),(30271,21478),(30293,14858),(30307,6783),(30313,3320),(30319,14582),(30323,6209),(30341,11414),(30347,22688),(30367,24149),(30389,4486),(30391,12880),(30403,20703),(30427,19850),(30431,28837),(30449,145),(30467,5368),(30469,1596),(30491,24538),(30493,12052),(30497,9730),(30509,17579),(30517,6830),(30529,14683),(30539,21959),(30553,7711),(30557,22845),(30559,19063),(30577,24316),(30593,23746),(30631,4230),(30637,19987)]
private def pairs3300 : List (ℕ × ℕ) := [(30643,25244),(30649,27876),(30661,30515),(30671,2775),(30677,5405),(30689,26451),(30697,2485),(30703,12135),(30707,9797),(30713,15064),(30727,6877),(30757,28853),(30763,7764),(30773,1905),(30781,8648),(30803,23909),(30809,4548),(30817,15702),(30829,6019),(30839,8958),(30841,4259),(30851,29235),(30853,25417),(30859,28067),(30869,147),(30871,30724),(30881,2794),(30893,10739),(30911,24876),(30931,26365),(30937,6924),(30941,20480),(30949,14885),(30971,11651),(30977,23159),(30983,1918),(31013,24072),(31019,4579),(31033,21132),(31039,6060),(31051,4288),(31063,25590),(31069,28258),(31079,148),(31081,30933),(31091,2813),(31121,25045),(31123,12301),(31139,17942),(31147,6971),(31151,20619),(31153,3412),(31159,14986),(31177,29247),(31181,11730),(31183,7870),(31189,19456),(31193,1931),(31219,10555),(31223,24235),(31231,13236),(31237,15916),(31247,18897),(31249,6101),(31253,28723),(31259,9080),(31267,20398),(31271,29633),(31277,14447),(31307,5516),(31319,26994),(31321,22223),(31327,2536),(31333,12384),(31337,9998),(31357,7018),(31379,22563),(31387,29444),(31391,11809),(31393,7923),(31397,23473),(31469,9141),(31477,20535),(31481,29832),(31489,28640),(31511,2851),(31513,16957),(31517,5553),(31531,22372),(31541,25383),(31543,12467),(31547,10065),(31567,7065),(31573,3458),(31583,6467),(31601,11888),(31607,23630),(31627,25151),(31643,24561),(31649,4672)]
private def pairs3400 : List (ℕ × ℕ) := [(31657,16130),(31663,21561),(31667,19151),(31687,20672),(31699,28831),(31721,2870),(31723,17070),(31727,5590),(31729,1662),(31741,22521),(31751,25552),(31769,18305),(31771,27081),(31793,6510),(31799,22865),(31817,23787),(31847,28359),(31849,10768),(31859,4703),(31873,21704),(31883,29302),(31891,4404),(31907,14738),(31957,2587),(31963,12633),(31973,15682),(31981,27260),(31991,21175),(32003,6553),(32009,23016),(32027,23944),(32029,19980),(32051,16636),(32057,28546),(32059,10839),(32063,24887),(32069,4734),(32077,16344),(32083,21847),(32089,6265),(32099,9324),(32117,14835),(32119,29213),(32141,2908),(32143,17296),(32159,27718),(32173,12716),(32183,15785),(32189,18547),(32191,27439),(32203,3527),(32213,6596),(32233,8135),(32237,24101),(32251,9061),(32257,25652),(32261,16745),(32297,19532),(32299,6306),(32303,29688),(32309,9385),(32321,30628),(32323,26628),(32327,14932),(32341,32187),(32353,17409),(32359,1695),(32363,11250),(32369,27899),(32371,22968),(32377,2621),(32381,26059),(32401,27618),(32411,21453),(32413,3550),(32423,6639),(32429,23318),(32441,12204),(32443,8188),(32467,25819),(32479,10981),(32491,13770),(32497,16558),(32503,22133),(32507,19659),(32531,30827),(32533,26801),(32537,15029),(32561,2946),(32563,17522),(32569,1706),(32573,11323),(32579,28080),(32587,2638),(32603,15991),(32609,18789),(32611,27797),(32621,21592),(32633,6682),(32647,30626)]
private def pairs3500 : List (ℕ × ℕ) := [(32653,8241),(32687,29107),(32693,25376),(32707,16665),(32713,22276),(32717,19786),(32719,6388),(32749,29786),(32771,2965),(32779,1717),(32783,11396),(32789,28261),(32797,2655),(32801,26397),(32803,12965),(32831,21731),(32833,3596),(32839,15794),(32843,6725),(32869,20504),(32887,26153),(32909,4858),(32911,13948),(32917,16772),(32933,30267),(32939,9568),(32941,4549),(32957,15223),(32969,157),(32971,32814),(32983,17748),(32987,5812),(32993,11469),(32999,28442),(33013,13048),(33023,16197),(33029,19031),(33037,7394),(33049,15895),(33053,6768),(33071,12441),(33073,8347),(33083,2048),(33091,9297),(33107,29481),(33113,25702),(33119,4889),(33149,9629),(33151,4578),(33161,31424),(33179,158),(33181,33023),(33191,3003),(33199,1739),(33203,11542),(33211,23564),(33223,13131),(33247,7441),(33287,24886),(33289,20766),(33301,9356),(33311,17290),(33317,29668),(33329,4920),(33331,14126),(33343,22705),(33347,20167),(33349,6511),(33353,30653),(33359,9690),(33377,15417),(33391,33232),(33403,17974),(33409,1750),(33413,11615),(33427,2706),(33457,7488),(33461,22148),(33469,16097),(33479,24073),(33487,31414),(33493,8453),(33503,2074),(33521,17399),(33529,11336),(33533,26028),(33547,17093),(33563,30846),(33569,9751),(33577,21905),(33581,31822),(33587,15514),(33589,30550),(33599,160)]
def allPairs := [pairs0,pairs100,pairs200,pairs300,pairs400,pairs500,pairs600,pairs700,pairs800,pairs900,pairs1000,pairs1100,pairs1200,pairs1300,pairs1400,pairs1500,pairs1600,pairs1700,pairs1800,pairs1900,pairs2000,pairs2100,pairs2200,pairs2300,pairs2400,pairs2500,pairs2600,pairs2700,pairs2800,pairs2900,pairs3000,pairs3100,pairs3200,pairs3300,pairs3400,pairs3500].flatten

set_option maxRecDepth 32768 in
def allPairs_eq : allPairs = WheelSieve.basesOfPrimes PsiBase.smallPrimes := by decide +kernel

def width : ℕ := 32768
def start (b : ℕ) : ℕ := 160 + b*width
def cutoff (b : ℕ) : ℕ := (210*(start b + width)).sqrt

def active (b : ℕ) := allPairs.filter (fun e => decide (e.1 ≤ cutoff b))
def raw (b : ℕ) := WheelSieve.prepare width (active b)
def words (b : ℕ) := PackedCounts.packed width
  (fun r => WheelSieve.segment width (start b) r (raw b)) PackedCounts.residues

def spread (bits : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v % (2^bits)
  | depth+1, v =>
    let half := 2^depth
    spread bits depth (v % (2^(bits*half))) + ((spread bits depth (v >>> (bits*half))) <<< (8*half))

def decodeWord (bits baseline encoded : ℕ) : ℕ :=
  spread bits 12 encoded + baseline * ((WheelSieve.power width - 1) / 255)

end WheelCounts

namespace WheelCounts

theorem word_prime_cells (b i : ℕ) (hb : b < 146) (hi : i < 4096) :
    let a := 210*(start b + 8*i)
    PackedCounts.byte (words b).1 i = ((Finset.Ioc a (a+840)).filter Nat.Prime).card ∧
    PackedCounts.byte (words b).2 i = ((Finset.Ioc (a+840) (a+1680)).filter Nat.Prime).card := by
  have bounds : 1 ≤ cutoff b ∧ cutoff b ≤ 32000 := by
    unfold cutoff start width
    constructor
    · apply Nat.le_sqrt'.mpr
      omega
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt'.mpr
      norm_num
      omega
  apply PackedCounts.prime_cells 4096 (start b)
    (fun r => WheelSieve.segment width (start b) r (raw b)) _ i hi (by simp [start])
  intro r hr j hj
  obtain ⟨hrlt,hrcop⟩ : r < 210 ∧ r.Coprime 210 := by
    simpa [PackedCounts.residues] using hr
  have htop : 210*(start b+j)+r < (cutoff b+1)^2 := by
    have h := Nat.lt_succ_sqrt' (210*(start b + width))
    change _ < ((210*(start b+width)).sqrt+1)^2
    apply lt_trans _ h
    change j < width at hj
    omega
  apply WheelSieve.segment_prime width (start b) r (cutoff b) j (active b)
    hj hrcop bounds.1 (by unfold start width; omega) htop
  · intro e he
    obtain ⟨hall,hle⟩ := List.mem_filter.mp he
    rw [allPairs_eq] at hall
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hall
    obtain ⟨hmem,hcop⟩ := List.mem_filter.mp hp
    exact ⟨(PsiBase.mem_smallPrimes.mp hmem).1.two_le, of_decide_eq_true hle,
      WheelSieve.inverse210_spec (of_decide_eq_true hcop)⟩
  · intro p hp hlim hnd
    refine ⟨WheelSieve.inverse210 p, List.mem_filter.mpr ⟨?_,decide_eq_true hlim⟩⟩
    rw [allPairs_eq]
    refine List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact PsiBase.mem_smallPrimes.mpr ⟨hp,by omega⟩
    · exact decide_eq_true (hp.coprime_iff_not_dvd.mpr hnd)

end WheelCounts


namespace WheelCounts

def correction (places : List ℕ) : ℕ :=
  places.foldl (fun v j => v + WheelSieve.power (8*j+5)) 0

def decodeCompact (baseline encoded : ℕ) (plus minus : List ℕ) : ℕ :=
  decodeWord 5 baseline encoded + correction plus - correction minus

end WheelCounts
namespace WheelCounts

def cells0 : ℕ × ℕ :=
  (decodeCompact 43 0x6b44f63809425132410e6bd8a3c18c9850a69969689945bd2a7a588439ea7b9696256f3494c738ce32ea483485694a84b96b51d893b9683b0a78a54b4b94e638cc3a98939c2c7a50e4b5ad3224a4296952d6e61da919e48295107b185721881adc3509474a20d78d8942a0a5ac467c559521515252b38d8c1b148532844c98d914c74270d62492fadd54c16c528e6649294a9e9809b1801268b64a71ccd634e7855447a087424c84390693d4d634d04b4cb228e94912f241d05acc7324724294f2450b7914731886310e42a5c94096963827aecac714a67014e6b98e224caa98102a64b8364a7a9475a4f473ce89996e3ad126498f1b6751956dac14b8a1244ad067a16b4345238d6e6ba2c71c8b6061f1bd475b5d09b147645aa4c5ae530e85ade72b4c9729c93956e309103352c755d043631981ac5c5343c9e7639624b5a36ba051a5107ad4342d536c56a6346d2beb0648a79398901991649e75e50b22d0982d54600d1818cd4a8af4ca8aaaded832c91adce5d510599ad136c9694ee436d052d607408d1cc30614e7a1d77140a67a57f7adc82acc751e6a535ec42de45a56b1b588731a47b048394885864e325e4825c863d6d4ac466914b53d2c6b62e620842995263e87dc10b79527748f26994d5a92f3450a81dcd404ea6c12b8b6a85942c5948c4a9213aaac6aa8a2a18e5aae5191ae64a652a9d061525420cc618515b18833ca9650737bc476be6a322285c9456926d5d4ce3a204282697b9ad5bd39525e7634f32b56faad6c6c088528e452d2b3b62d48d471f1529a1924b08bab16573d50695090ccec53e0b6bd29cb96d2ac7474c644ba6e8252f725e878ccc6c8c473e8b6a2ee8a8cd3ba2b712c152d07829ad4c86bab095a3d4482d8f3c0e76c20f7b12e3ad301c1ee498cb539f334dc84d0ea9a86b840dc839e83b8ed5b5b22bc71534676a9167aa87820b103ce66264b7c5d26b90d19d4b815af731b172cf692a2433d103b888590a6a41cf7b1925c20851625a42284b18a52c34b4d2d7216731d07526292adcb41a2c435cf939c4bcdf26326a600cd4a1aeb1e6b68c32641862152e9e09342cff4e5696aa4c12de7b35ab524cf2ad4c734ee45c84734f363284440a56ba24733ea5b6719c50e2a8ec7354b8b8d274870a118b436a963e8e9ad70ab5116b910437cb55d053310b7b4307052dfb6ed3ada9ac1eb651c83b20c3b5b24a9f282ca299dd891cb0b38ce23630654ec3bced634e73399082a89531ca5a94f9214e84dce809ca3a94a630ae5a1a99296c4c4cd5ae0c61d0a941335b1e789e0c5bcd1699ac44da29bdd098da6c3498841cb715a5a254a51587a9f2462c8291d248c9647bd0621eaf6b10c925513212651c0f644e72b1ab5a58b91a2d3b1525b5da2912a598f64b5496b58aa32535b9a393e0762a67a04eb521026baae4aa4b4d623456684c98c0a22c61e281b903544f6740e5425ee399f441d8b732338b5875b62c99c8d5b0a95ae6c5dd898b5b0849286460d9a2824ad6b1ad161b1e9341e873dcf731ca4a5296392b5c2aca0aac39d0f73d703a28b4ad6eac6283ad4b79b266ba3fc42333c4ea3c4b11ae2d539686a98b83e335994c6a54a9bd4fab612295d42a28c51d443a132a3d126c1456ae704ad6e35613ba14d69ced63a0d7eda9741cd3c69e8952b7b9b0919eb5c58f43b1374a4e5b9da2b1d653c664bcc9739275497442aba796aca6552a39acc3ec9691e79ba0892d297aa068ca076b59243ca8651707099579d32f99264b06e9c92afb2c8729af94daa70c8d7284e8b5d39b50a11d743adee44dea7ca8e729714456d440d67d2a95624d2598c0acf7699b05e1844ba2bdacd22b5c7225e84ae11639d13160a702875c22baad93b3ce662d43a5df05d5a0a416f32dae5ad8f5adab42df2528cb95d335460a5318275a8674e491d1d16314f1596bace4b61551721b4bfd08732f2745ce014ae442818ad8781dbc941a26d12e7b40c719b57d8f14c56ba5873ac925538ab712c86b1a88acd75b9aa1b5ea22db15bd76544cd939d783692499e9751895852c7462b85d4479e0d9a92f4a6317a9734a5e5852cc8b8a85b9e94d4f07cd2d842a862cb3345089cd08a29818b1706a09b539eca55b52a6119460a642f7442315c9e57b8cd732cb725eb629cfa3d707298934ea9bad936992a6dd54816c636250931385e96e83daa72e086cace6b5ee738143e14f532702d2131a974829f17d6693cd6b1b9f57b5ed5416573130516a54a53c54e31ad8f44b9716294faa6e6749d0794e46c6cb9e20b7a2cd7bd0f8366c5396c63e139214d83e0c645efaa96cb2d35b418b7a2a952e0b822115a62e9c20d7c1245c56fb3d8b7c6374ceec5c1977c1cdac55a88a709b6887428a946f052e6a5c90e1aea4851c793a2b8c22f8c2d249d2b33e52aba8992632b4af01d95793cec642d4a46526b14781927ba58e8494779a2e939902bd529bf6a52dac81e1b63aaf738d893d30831ea8326f7b8f084170a3994741cf8be4dc564e3ba256aa558c9336567683592549524d8ed9610d84852aad6e8d632f36b2936b66c9e3a2e366d2260b8ea5390e73930bbd235cdd28614b8b129acda399aba555947ae319bd2fa2ecb945d27c5f44c1d186eb0744f5a71687422e72d5074e92aceec7410f4ba71ad66954d347b90974eac7d5cf7d572855aa52d90c340c93a2bb162e9ba92539ca59e917424a4a1ce9ca52840a7c0171dc6f213db093dac6630e4548f651b13c63372db562a31b45e6941f766fe983232366a99c60f72d6f845517a1d4455373b694626aa859ea74e2da9a2e9c16ead55183b4c6bed6b664884e35ca22f23eb656aeb6f230a26556b14f6de735a291d462a31e0d831927b2dcaca0c8523225a1aa51ef656106c18ec25d71b1ad7c232abe6e89632eadf4a4e4f63e307427c9ba8ba46acbb22d83635ac6ed94b9ab3e6c9b4f573a76831efa3e6e7d19eacef35b8a85be8f9d1f2b19b36dab0a35929ca1ed2e1b8db1249ed2bc5b485ad192606e9f307d70e761f54ba11b4b0c6b1d2cd4d569e9293b867552e83d32a5253845b0a21cd869ee8ba1573d349d655a4a146daf2b32731d9fb6d23b846417c9128cad17ce996e9d6a270d861f47526f8daf894a1834df784273c5218b27aee52fade83474e907bb5b5d74ebc5adcd192eea7255e2ea7629fbe35a6db19cab0a5753abe328d6b8ad778a3a8eeb5b574ab69beb0a5dd2b53935cd1394f36cde35b42b65c714bb2595c914ad253a4f12acb795bb52bce27bd29c63650cd6d4cc2ba663b9c4e708f30e84fb7cda55a41f1c5a6f90833ed6d3bca2fb5d52ebb2ca3f7675edbe6797b45f166bb9b76359e1d0de34ef6a7b8e9f995358e59a0ccd7caee32f4c548729a9d72dbb779c4b15a4ef3c737fb4eb9a62d734e7186abce3a0d9d714e6e75bc7bce5afad5415b77f8b6237667b9dd2fbe5b1f5bc56fd27ea7b5f76afabcf1fc567aadb59cda4fc535fe72b6c83b5c57b6b6f5ea7bd7df6fccf31ef07f1bf03204f3ce5afec1394de2c1d0094eeb61f735effed91efddf86c1ee3df1f07ef8365d87a211b450e3bb28cc4ff147f858048c66 [0,1,2,3,4,5,6,8,9,12,13,14,15,19,20,22,23,24,26,28,30,33,35,40,42,47,56,61,62,64,70,79,81,86,110,139,149,173,203,237,248,313,493,552,1021] [1862,2067,2079,2188,2292,2731,2749,2801,2852,3032,3186,3452,3660,3758,3879], decodeCompact 43 0x21dae3b52b69cac525ae18d917a0cb51d86645f86be29729c20a5da2a4a54a4ca7b7e66c8e752e017406f53e0a71fef49d42745276954d329829c1d052c906316632d2b9418d32e70219ad5416bb1d913c1a55c586630856c12d4096e4b5ab4a12b79caf6353213544438c76850881e053cd28635eb8356d690eb7520b6216523610399b0696092b9091356355068848678a9265444b4b20633d8b5b5e65b86a5990963967919b080e4f1212d8a52b4220a525085a5ad8a44873ca98b1ee4b0727a9875afe95da68445a5519b370d0f78e4c7358b5b8736352891d8a7364f68d4a49d288b0f5840ee3418c455a93122e7a87088c516536e2bde409d065bd2c94cef5b0c0618cc5ade762d925352b3b1e26b16b59c89439702ace814cd1894cf4b96b8292972549629e97368e6154e6b12a12c6a720625a4a7531ad311692b4778a2694ad3139964f09847c94e6960d691c39a9cc53be4736228b8e33ace4815655212d235b01b12f41a4c5378961d032c12494a06ab4cf335ae6b02d8b94a7c610329c7aad8c6384e11dcc6a96f72a1078c975b5aa2a536619482b92b8cd845d06caa94a38dec490afcbd8c435263b0f4539a92b5b261505aa992411a8ab1116210d851ce753e9914cd6b4ec4a10c1c0e72460b391c491a206b1863a5cb80586731ac63d0e8becf23c6b3352a691c799a023c0ebb312f3c5e831e0e6c94710acb6764a52090590e02390e40d498bd71431ac2b1653b1a26adab53d297259061109548b301e0f61949399ac8346c8bd15939264a5a7525eb7750fa156ca4223414ea4c526632a7335717b8c27a9b32f28a699af328ab4bccb6218a6a5f492ce721930525cb32586528c83bcb66d5137b6c95198e4a5ea59d8c5200b546915add271069035c56b086549475b96e7351e5b90539dac72534834f37221581d877a90b30e2932e2d7b5663c0a98a9d224e4f721014224c4b52851e4e630cc291e6844c5499ca5a9115a1139194d5a58ba3d1e5d604815abb1253fb5b36c1695a08c4aa889c5f05bdb0a81a9599b150937535566296969db0431e89b9f24a8cd5226c7a60b6b5c29467022a09524cf930c889d0c83dc974d8913e0c042473b9c53a9d421cf4641c6518c884168b2dcd679740c9d0840ec2b0674a62775d871aa6c74d671bdae04d47729ea0918f69e8c5aa6b6adc8919d77a93031d717b86c693e9945d069d2a635c8724cd645ca730e54c26d2b6273a567528d053a057bd48324632a28f6b54b421c663a8e33dd183cd073e087cd6e52db272932a526d3b1b4921d05d1923da29219f13ad0e324f239150351085da0a218724ad0d7256e6a5c8622882cd1b9c9425362a4ccf1b96887492b2bd805c48fb35ce5b1ec449e883564b3709326ad717df64dea555d3340cc4b98c8a90a691503ae2e93dee739d04adebb2a6d83a874be0b630918a84552d8b7b86c52dac8ae4b79ceab360c8b9cd7c04daad1330a4f5b1439310d52639941cca2df17290d442075b1c36261733a9059d8f6acec31128ab249549437a18b5b8c46cdc283e06bbdaa64208bc8b0351626b64a5a56c42351a29b1511c62b629532067c14d7a98a55153346254ad88ad84f54d525c54ac25344d533819f36273009def449296b52817cea92d8c621e759dadb0d30b21d34c571722687b1707a28b83d917a929412d069dca8a1eb328f57204c5296f7b52d4412b741679a98b52d73636494a56faaced844b360db2501b2a21ef445935ada99c0cd1316b4cee6639e99c9294520a6ca6d144c75b96859ec7625a67209032c8e6be0e41a8e1c20e7ae687d10a9c56c6adc554d4d4966d7b5937aeac65da9349935b2117e44d414cc63e1362db74cd034ba4c7e64b71ced5b2ca699a64d1e95a5cc4349144ead63dac9b538741c78c8cf6298b8b5d262d6e7ba6e8b5a2a41545cdf764db18cdaf639835b613a34b87bd6d3d5ac6b58b8e5d54ad09b3e8f436457360aaa5f366fee3d18b54a52516af6ab506b9921c27642e0c5a1eb9cde8515ee84a0e7cde63a1525b9adb294f62d4d0b273842106daa973951a2dce1c1537a21121db29318b7a22db1a296296eacd7473e663b0ed7a98c9c2283ba4e1a7126ad326c96d9d1696a5796562c6992e7b9f0459edaa5947da677b2c82c590541888ca4373951ac1f7621a16319085a6931dcc2290d5c22a641ed639a463670b35b78c0c88416d9a12d332876c6919b1aa9726d7a9626d68a82a126a6ee5d16d4316e8be757398fabef64b6b05a5146a9f39bcf58a56f535a93cdf47c6c1752a96b0327c98f5d19174db63b0f5831f25b9867b9464c9597322b91e89ad8f94aa2f5319162eab7c1385b0b7850cd9d4896c9d4331cf7b8ea2ae2d941ac5c2a9335c45c1eb431704327334952741867c24c71b10c15106394b3a5ef9b2719c5b2b228c949c553db1396705dde33af0d6d52a9c892bbb6f92a0663ae89464e925f279911769849b6368d55123dd66424fa25f08528872db2941cb5be4f755ef4160b62e46a2aeda296a7a2148b1722c96f61e0bb2d90633ab9460e4d28b8dd45545ed439d66c2166c150855378c591639eebc14d64d91bd5d27c1ee82278965d28aa2c941f0b41cb2225434e327b627c9db75b9e97d54d7c61892554ac217825657ba6a7caabb21378bdf283d08af5925df0ba398acc570d95f47222b1c5aa751f0caa29b4a4b73148cc8d2bc68e431f3ad1f7955eb7c577ac5b073d739b75bb130c69db2d3a6fbbec941a16ab6b7c46515ae2f654ee561b26b67352a096391264a73cc0d3b4d4cdcacf6da6daa2118ca0e621e7959cc73d778c5b6049e864e0f6c17175973a3d54ad81184e2973e516c6156c275ac273c521a79e0e8c4bcac3096b572adaa9b2976832567c58ea421084af44da50ac9eda6293816905d28a8e23091910e4649bca22731ea85e7365251916956432dba9534d14bb63965d67132593a2acd92dd3352cf8aeb2a557354df47db768e7119c233839f69bf1572957772066b5d1955aedce77345ceab2efe52b2b59d1be6a7a5a4d9ddf5dd294a36908be988b6149232cd9a51bde149cdd0ee9f27ee7cb515b8bf519ae4b4da2f8d5105e72d5c6b264df37becc82a349b571ace117e75585a92049fbbdd7075a519699292eadbd673492b26c0b0a56cf85ded6d1b49aa90c49f68bad5fbe188aecc9d93973ed8bda728ddd5859d48da50ae556a321ca3fb349e6cb5313b32f77deb474b34ae634b528d4de95cc6b4a471da4f3ea4d8fed9fa7c66f9e34ef39d764f4eb5a4fab5ef88290ae5cc75f15b46b97bb996caf4aeebeecdb5b734e92eb0be30eb56f7abe36dd6d7b6a73e1ec9ad6c2bb6918df31cf328b469896299c79a2a3d6e94d75c3db9152ef8eb361c975e4f1abfe73c664fa3f378cf78c2f7aac312ac7725eb98a1ffdc0b19b5abbc65f794ef986f34ce71cb7756d67609ea7583a9caee92ecf96ebe7765b78a53cce5bf6f8756f6ff5e4ee2a631fc0e33c6344002d4c5efb9fb3cb135d68a42dff3badfd9e6019c7765ffef9fdf61e7f9dc6fff06ba4c7ee0de7a3d1323f0099d7f8417800c90791f4e5d8d1d1209fe93ab17524 [0,1,3,4,6,9,10,11,13,14,16,17,19,21,22,24,25,27,28,33,34,36,38,40,44,48,51,60,68,73,84,86,90,102,103,104,110,116,126,160,190,235,243,256,280,346,875] [1825,2218,2500,2501,2717,2794,2931,2944,3048,3150,3369,3513,3549,3571,3701,3781,4021,4041])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked0 : words 0 = cells0 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells1 : ℕ × ℕ :=
  (decodeCompact 37 0x7c6a7ab8ed9d58599dcd83a4d688939f2b18c64f999d235327816898395283ce993e8f838ee60a2f7bd6734d916558fad9b25399944a4a61d14a298ea461a8291023dac9c64f9cece42db07a5d5a218e652917d7107158c652a754df14452e94d4c82d919acaf6f192805d56a56e8c4ced9151b45874cd6f8ce946bd0f85574241f05a94e826d35cd4874aaa3b5bc8b982750f16990faa5cd6d18d8ae0c8a6d09558d4e0ed43a8b8ba2534b1443a6f02e2dbe96d8462a71172941e51458a531786c9a252e34d354a536ac49e4d4a68d7458e6448d44a489b1148220982db0732946336b3da64cc21364e4c5149651e4f6256c8b9958c5f2a1dcf9c551549b0655e86b93983baa422327a1b04cda99b1905c18f9b66aa35ac8a95692da7714ef84b1295e5b9bf467d6b1b3a37529ed821877b936426c48cdc5a35a95ca2f8b2478b4f26b9d30c9eb5aa4c7c62d7358a3f9503b167440ae5b6af9aa519b47071d924b90c7adc9551db8ab4d6253794a893e149841a8a2d4933a123d1717ca103be35931785412f8ae4e5cdb0b456f7cf6c92e7754dc87658ccc729b556d2b9327dd136bad2341d26ca0242a508a20d8bdd45c5ad84ae8c5a6665d736253565a4b6ce8d8d1934d60e74252a258e7c1f57a60b4ca095a10e9baca4c9d1935cf62eed8106851d0a5c5f56cf0d7ce33c2d056c52c745eea2992631ab53ea84aa32412cc3c1ab8228b745508326b7ad666cb90925ac54d999e22a9d2537d1b849cc69bd925356cc578e8b1d57bb10922f67270f5bed04b4c9941ed6c60d6ba9b835aa829af8bd314a6ac8bd2e8c1675328964d2c3b7087c0f344d708b18ebbe515ca6c9b1ca6b57173a11c3b30641e694d68caef76ca0963990439af39e15725297496b93a283a192845b59b531839f08410fd25d092d94631f65a9ec5cd2c829b289710741b7828d3b4050ba60c455a8a460daab48731cf994b0add274462bbaa098cdcb8c6ce42289635aebd1d513eb25d5cfa5da973b699384d82d2981b72835058b5f1398d06c26d9d1ca6b292aca76aadaf736910d14b64d4d5ca11abe1023a35449d392eb062e455b2ae9c17b45127a4d798218a49a49821b073650ab66bac66e4a56d4262b3b5ab9ae2e7ea2ee1e6d6bd6b5c6029aa2c52d503b1c6abe128560a79e7283a6f7eeb39d5f4932105e4d27ca105b55492b498c2aa722045d08c52f1282b6aa62936ddf26b0ca9b28a7c1a38364e6aa509bcd672d4848147ae5f26952bcbdea735b17ae367b9d6051cfa457059d9062a2b93a8f961f46c298b2dcf8b10b646af8b52b121807d12d4ad13c35ae43ecc6baae9da6e9d8ca93284949945bad07a4d1dc61099aad0be3642dd57cd10699969aada3d9aeb30eb4b5316328f4b04f6ccef6b79564d50bb328b3a8aa39ca64593a210f92e369ba32731b08464e7bd4b5b1e773db6431666cd741a5b78b9328396a3d9ed832ed491d05c6cb5b99159eb1b52ab8c1563ba0c9b5d0940f05d9e775a4ba6e5292e364b9724be8d54d8aaa5ce631e8cd18e76df74ba9169e3662a8a85412ac2166be123c1e8a11116c8ab8c26d6a592239319b64a96da8a3e8dbccd4441cd3321546a8b60e585d649826dc6e30e4558f646ad9a8f3730f14460b85ee79d26e63a6c7226c6b4f0849ae432759b2096566f7c24e63af1735364d64c7cda78ac90866387d27093e6a69592926ea85d4854d51b354989e156b24d93d7772e89955ecab911b2d114468d856148add25b5af446f5bc2cc7414db421ea41338baa87394753f15ac20b958cf2c2337286b9bd915bd308567442ed37212a9ba6974a2c5d3958966e4adc9f30e17a595a312dc6d6d946c93d2599b633a371393968960348b6886cd87734cb9492fabcda8c14e830748398a54b524c28f83dee5264a9c67083de99214f3c0f4752109319574db3939ce8bdc6752ac729d07d1d093e4da2e6e5ad8b6c5b47a1ea43d8c63625a3a97799cb9d40b946705e155445936b2e7c2129542703aa755d96b7aa0fad1c96bd6c7a66a63dcf755456416a7b251436552d2564cd866baa76ae6e94575861ef853157d26b62a5164a6b59e889d12e7cd95455306c8ab556755ba6d7c2126c08dcc1977368d7c1ed6c9b1a5e4d4350481b0db264783a732524ab39ae8c592b328ca4aef6462c5ad7342d5872d56a794b63eaa9221baa68e32efcbc63b7c9f89b8ce4c18d6bd887566a9456694a6e5c230dca4a82ed1749d09c1e99396aac4ca9356b93e7a8b1549b24a9c192a2e8ba35ca535cc9227452a0b7b96c839a15d1ee52555b510d8456d7c2d154b295daee5bdd3dde8a6e670a59eeac5a88226ec462a6b213ade503ae2b9ce557c58e34a147b12d46da9ae58c0caac8b98c65e9674a3a63133a415880d328c94ba2d4e842329ca14449ba7a24b93daea4114aae39c50d379ed222976c1dee6b534942914c1ab8528b9718eeb5ca9ce898c1cf721b5736f7a37107b2d17452f79eb1769f341eaf6159184aaf64a717d989abe11532916b9027aa165de6b4be51ac6aa7ceb18b74d931ef8ce2a7adf46d1ad1ce069c1572c6977b9e9734ee2ba047e5716515972a29a5eca538b762daf784f1855d1944e6546d3ad5548d1b1d42157ce123b62baaa2f9ca6d4ce8c4d60c6b2f37bdce751aaa3e5063e12a6e0da9d0e4565494133c4158b5a376212583ed18518ebb31a73e6b7a635b2e117b38d5ae709295184b72f4d98429ea2c10cad977b224a6a2148ddac7e6507ade6a5a945bb101aa2fa5e0d7497463d4d8260583dce8c6717bd7ab217464aadb30ec6d276686508c5f898e159d9d87ca0ba3a529ba2d5ae2ca358eac5e7bb6bc9bfb6bc1f37262c645347be4c83d158d6e97c64bba54bd4a4962272661313cd0f9ce4f7c8eea3e37942d47b3ee5c9ca9b669847145592e73d4d4454ed5a9274cf1715937da709d1cce42324bdcc6cdd60aa1883630b2951612688c648635ea449944b5d063698945eca3df0f46ad396b695d6e5b4e86a28a9dd4ba32a8cd9b57e5b59d1898de9a6428d9b2727ba5167d4e8c1327dfb97dd4a72dd466110845688457385f097c571ab1f4e2dbd6532d72a514c18daba66baa66b3a556e6907aa988324b5bd6e65d4a8c70c86255a1e0d6a90ed40caccf2a72731735d64dd5949eac95d5a636107c266b532b66e14646506b9ea9ae353da117356e9ba0ebc94e84096825b7c45968b9d81ad938f9277d58ba4a55a42d5ac9f46b5d45d5136419113ed05c26e355ef8aef49aad14dd959fa068b9ca35df771a87909a78c070c4a105c1f37d3933b64a7650c7d98f6c68ef5a155cdaf6359953e55756b4945f079e2c82d88bcced6cab08cb2c4decf73de97cdb576e530c9e75d5eb64dd09b246045cc7c98f6d14ea4a73769287b18f73e2c725b2b4a90841a5cce135d1ce75e8f41eb574909926599b1504bf0e721f44b13555e352d9589495132312442d054e909e5ccacaea64110a490b9d1cf7d5b2752b36d2777c5f69316d83ed47222d8ad95a36567c60fc4aeaabeefebdf4636949d4f39baad7c2b3abdd69a18f4d26dab1c98b1eda1153ad62cd41f055e71c1aad4ce2a6560c [239,1996,2599,2670] [3628,3677], decodeCompact 37 0x5c646b4bd48be2c93cea745cb5cd49a1d70751e71c5906098c751e8746377a5d35b6af3b5d369e91ac14f949ef2d5399b9c75662b7cdaf52e545adf06b96db01ac8c9ac6b64bc362bb35aa6a9f09d28e5bd6e225ad5326dab0cd93ab43a14783a4aab20c7326991e2d4e1665238c829517d1c27c15275a893c8ee620eaab4f169d97419af369ed8bd69ccd829492d144edc9169bdf7252e3051def7a27b71da43d74f8362ca49687bdebc31f07c90a63d099a1b491a537d34d959aa5bd6ec4c9543b769f08968df4685d4922d77c14854d8c6c2ce94e6c53f4f34dac8ba6fa35cf3bd76a15f6726734a8b36c20d749e89c92f5d62b8a96a8b3106330553d2b526969496e4c990749f1416149b6527258f6121e32df663e6c3ba14634f073e8853632589b5632165adad9a60b8ad9432df2450f36d62d3c9ad6425093a295b58ba2a6d9bc6e92acf4cdb32b5313b1aa65976841c7a4172335ee5c6af7b9f1a45d1a6dd13c6ad8c5ea82dcf92e6d326806b6ed74e927bdf45d9498519453db28c4ae7b9958b1aa73d92945b456586750aa4378cabb2e6a44e44cec3b1b065a6aa46915b2267adea43e4c7d1ac99d716d903b3e927b0ae1498d24df2bd26f9196d99d707a9f25c5741422b3a4d459a09a42088ceb46ae043b9305da757c7728a66b7332894ff38bdeb149289650c525b13bad8b29116b62b866116322974d71836958ba50c62536c96f6c1b19bdca8b16e5b62a73f6e8716c9cdca535727366c7960d6a9e65a1087b959b4d8da318f49e50ac1529160ea35f47c5ae929331c26c8a56d6322943b747572b639edb4af77e9747bdb11c1cf73a556458614a8a4aa283d4d0bbd25b519093d344ce4a3ae678b9266425584dbc5dd7073d0695153915b36c68c4d26d7da365c0f68c4ae651eb82cb37b58b2b60f8e27653e09915144c8f36a29b33e099a1724962dc368d9d63354290835cc74c73ec9b68b32d6262d6b2d0735af82e0aa4d4a8bed0725a94daad7ca104c95269e6654e6f6cc4d63a55849918bab1752915c68973d867bf4bc14d15b15c6a54e92ee88aaee4b54d8ba8dc396b4ad4f4d64e9cd66686b56da6d64969a5366a28cf849d3919724b5b5db15576a21940eb6396f7e5b39c95546f2dbd68c7b1afc3d6cfd996b3d16a20f06c95281e2a83d4d3524caa49393d3d761ab5b1c383cca8b9ca8c64693a53632cda39398353062135856322c5d3ac9b55b62563a4c8b69981a28745f0940d3b8b10423cd532846ca913adad5a9ceab9576d1338b1af941c6632b6341c65bd53492cf810d073f533cf313362aa458e6af0a6cce3bba93c354f8b14c4aa8e3c96e651ee3398a735f46318b446165ca318b9fb7ca90742d65c54872611e1e9a7d6ab72e677b54e1d94f75515549c8838f35ce736259185617751772c2a573b669624993aaa6d25374e6aa464d9bdd0831a8556935a9d36d9a99cdf28a2ee6a6507a257836ab8b68d4c20ca1f6a8a5d5956ed7ba0e341aa6d28f8bd6572e174c98d526076b729a32f2d9acc4aa5352db5bbdd68b56d7496a3aeb2839ca6460fa422e959e863691dc18e920c8bd5e8c11ea8ad151a6b25bcb46a5f193daa855949db136c16ab1ea90a96fbb64d85d77e56723ced284200842594b26b635ed85e2fdc7481ca128c1552a1794c1ef3cd36a126b59d74526afbc9737e6915ceaf0bd689a9b1912357a94474e4f956b06b1faaa1b5e3def921ca745d1946d35b5166da6e7b63639648831b58698f941488368f3450d9516c5e21234df58c576631adb1dcba36ef9464b834b08cf133cb766412f64acdba132a41cd78db09acea64607932766320a85a319ce2c935126ae2a5cc4882e4f7d28f6ad526a1ce52696aa59861ecc54a3234158595b182e127464d4d5cd5430dacaf14b2cb6d5c9a35d084b16bad4ea35127ae496b652932356c0ee7c1b37ed337cd6a9d60c9463393e10853517c5d5d4dcebc211731903c54c835935bd514b591a362c5b5b24ce5373a31846d48b9b27456b63e2d941ca9424b6dacf93aeeb9b30a25ada44f07ba707594f7b25778dac4c8b063dd7f29b1ab16c6b20fbc9d4c3732bb6107ae27aaa8d7b9f069e526296e83915c267374a87ad6abb4dcb51db6529b294e6b9c60b1c6345d6915c8ef75eb55ba2f3d10b9428f9354ed35ed9c35182e2dab149a40af649cf036ae857e5c45b33aecd726e492ed2cd22e7d989a4dcf7de502d969728eb8bdce9371192decb3a8fabaed64daf9b6a97b1f083da6606d5aa9348d517845ac92e0d36609bd2ab5f1d1bc5f08b63762313544756396e83df16556c92e928b950341a992d114beae6b552645984457b441b2bba2c5b50b93e0f95e8c54dca852ab63ef8931ef7ca31ab1ea8be6c8d212ac9d15c5b163b72743139c12ac4a489a6a9bc5ae8a56c93d896e1b54c693a322bb41963bdca6a9f03d6d64b2ec8ba167c64b53cd2a22518be325d2af02cf083d4ca1e29a49104e21378dab826aa69db2651d363f0e946b16458c9b5aaf12336d1d3925928bdce8c2875c19785d2f65672bc66b635116c6b45535072633abb2d5bd2c7db0b3ded784a544aa0c6b1cf5a3599415057a4995df8925915b68e7d938ad0e67320a83db1852d2ab9b77bcd07b97352ab1a428c8dea78cf162470e8c5b08468e6223883e6d629e9a2987abd76742935ba128c670a29868bccb6a5b39ceb85462f8416f6de505b62ebaa4e5bab77c95584e0fce6a2336d0ce1ccb3528c467174f109c1165616ba5a10b25eb85f0bd5a72d3a71745185d1b0a49b439e064460b641f651a2a6f2148d8f42b5976256f4c22b9da2b671348b2af8b128735339baac6b68c4324b7aad183e0ccb1b0c62277b1787be6a82e08cd5b5bcaee83eae839edb116b73acb7caf22c17499eab6ba4a74df6a45d58557b556905de11645d6aa990951b18d92b84e34bbde2a41d04c1a79cad3dce6f949d69728f7b1ef759ca7da536b1b18316a8a1b19d5b1ab30e8c63654ae7949d873ab57c573835a982dd16962b62dd53b22ea2d33bbeac9318faa9f04922f7492d72a556d788941f582db78ca6d9da2659e8a7274e541cd756697f271a393a93289b3af075ab2c328cd2e2582158c50f3875db8c3058c8f34d99659e5184e68a56677ba29aa729571cf6d9c89b8706b2105a9d98c59293def5ad6ca423795aadbd1746c2ca8623253d758e5f29cdf84ae714bd7363ed4cdaac736294b2538d5ac83e75ac21b841af8c20a7d78861e09e526c8e5ce8c21b9b24e5c64a5b99766e3062a8eb6af1dc1ce32935a560c7ceee74e87840529a9ad93e94726aca8aaecd6509c5937a3133c17634a9665a704ba687e5cc9564f8b1d672f8cc4ab47a5ee7c5b462f0f93e2eb2311765ca6b6d4941306d47795256a51b0962379bb318bee6636b68aacbc42d1a266e3ed8ca56189beac53ab1acaceb55389d2594c5f1fcd908aef5bba90b29f1c41aaad08bc2d4f699988b56c851cf9b996bee2e6bc70d41d25b6f6a52545ba8b1c2cd6ba2c75eb38c2119d150cb2ac6e6d46a1ce755327b2a8a41ed765efa492a9ced17bbd98d1cd4eb51da1cfb26d1a4a53a34f3a62f1 [] [155,1731,3321,3656])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked1 : words 1 = cells1 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells2 : ℕ × ℕ :=
  (decodeCompact 35 0x7ce71b3d823c25363d768d1e663d35735aa84252ad64c60a79445b2a264d646b7a3d815bd2a6b43294e74aa9155c58e8b1727e890cb928621b47da89848ad63e7a840935d1d68ad0d639cf84954a42479416992e6d7d1889a9754a32c8da0f342703b60a6b8d282d6e3c12f7ca147d130935524425465dc84c9f16454d821ed224b04ba8944a51519efa3aa97390571d9482a91b21b9824d0ab1eeb4e157be0f5d9c49e60a8b927a51b18aded7bcd91ddef5dde9525cf7a153b50cdcde6cd2a486492e9b727761b32462f6c6077c50f745ee3b60d9d186846b77ba05955b1835779455eaa92e82a85b268c6ca73342125b6961359a9b588639548b271a3dce9c9f5ad5d88220693d8c5aa97d4daf4b251b3514bb30e8b5946be307e54ca425c6c94f519b182f559456b83b08954908ca8b7b1d6752ae7c08c5458d6398f6a68e4518e691b6746ac4d20d7e26f9ba504d0ee7c5949bccb5ca65a36746da98632366b60673e0a43590a3d15ab632ac2357b9ef8e2cf65666dd9ea4b2318aa36ba9516ca2d12d2b6ca0f552ab92d6aa428e72b72ec9cf7a9778bdaf53d1374b0f625256c20b621f0ac92e72ec77bdc95c275ba60f6b5b2c4aab73889731546c237749148b11876615828d35c1958de589a66b63953cc5368be7c83696a0a103beceaeeb7790909350e7b9d29360fb4628826cb940b27cdaf556154bf2bd50eec4eb822dd1b48cf539ee8c96c9c9ce6b12f8590e8c60fe420834a4e5e1f48be756162faa52b5aa56a3eb2937d07ce555a5ef7b66e4b2eaa5a2f95d506d2af6d20d9aa2873e74a970e90ad92bed46a9cd64a1a4b9ec8ad308ce0b4c5535554e53df1a4a902368f4421069d50a2db684d327518e9347483a1671e6e44d3391e337adf7338d4dbdd67ca8b833b6c372d62db18c619cc1304266369dc89299379d8b5364da59b44c54e64293841c85b198bc9b06d60d7c9502dd48726aa934eb4aad3636cd4b1969e6ec4b9b1d2a2f9c95262991b466bdba50744cb4558e7ba538cca983dee9aa2f3cd6e965e48a6739be7175a0fb3a2eeddec7bd718cdd4956138c211a3e5085a8d43db26a9b26d17073653955d0b60eb55d562d9718429273dce745aea222c64ef47362d830ee5364dab22e8cb348414c31e552a6529b2b281da075e7785a4a81629a9dafa5a0eae24e8de2e742b25acce93e0f759cd9b56b3bd6a20db672550838b04e9aa7adce641f465f278d4137590c4cab1765b37ca127a1aa9320eacdad6d9ec8e9596ab30c3191ea0d37beed8b536bae5481a28b42536a546891ce855f36d1ad5a3296b9096bdec7ce1183ec87c92e736ae9b4eaab918d3d96846568c50f83114625aa93e288c612c4e52348ec9c1cda464d7312d855d76c18b6b56ea154b7922ba41f28b312b4dd7b3e53ac1b19d6717dd549c6f66be2c9ce137514f8520ca32518b94c956888496c8ca1384e729dcf2ad9cb7b1eacaed2347107caee4209363674629ef9c8b34b9d47c30b5d14e7dab6b42ae391c7a2e0e8a5899310f53df48bb35926966a20f5c208639164b66f9292ce661063904a412d61db57becc53d4a712108b2119be137e2135c59578ed78e627668d48dd6fbc6704ca0f7392f8b60ea31d2946aab3ecea5df1b45139324f6c9338358f6b2b894266c3210b31f2ad6af9c2148b64d6322d3e2118d1907b78ea32479b9909c2cefc9977ce4b9b117941f27d212634ef7b5885ceae131ef8ad5175a9f93e2f83dac8bab1a5590a92eda43119d6ce72aa98392f321ed7bd4f7ae4eab4efa49cb7baa79d26bd41d6bbed49d10c442168395942b2f4c20b6c5cab2d2c9488f631d5a512dac5af82da6941f2b31f1955709c8d5a2e953bd90dcb588b4cf8412c9ba92ab5d474b516654aab5f028db04baccbd6ad7460345211aba3b22e8dab2666428e447309be2c53aec86b2ebe8707d30a75c6f4954b6252b7d2cf82a32abef678e0d9ba5632df14b1cf74e6a9b3b17adcca9a2e76df2755717b50f6e1d27d999a4e3439dac452f1e4eaa836b4536b95d72b870ee7de558ba0955a0ea2dd74de49439b384d6e8d24c25248436f45da725d6aa65a348b1d34c4f262f0a751a9dc9ea74631e21305264cd31ce86a8e9d1358465573d935372f6a248c419463f0c83a0b82528c26cf73a2e9c66a6e24b2bdabac1f29bb904cb4f9b5f96b5929d22f6424e9d23451a4f735f16268f6c26d6acd6f3d6e91db15caebab22c6b194635f8355d14beaa1d25889aca4c9348d6aa6c0b0ab1734c2308d971534ee9a654942716b8f394d70631897c1599d22faf5efe4d2d4b9ae8db17609c7748ed862cf5c24f5c62783e718cd2e9c4f1b398e5226f621c48cd948348daa6de5c9667be8871db28c1309d9d372951bc64c9423173d6b5ca9395316ad2c76c109b21ef659f18358c5d578e2532b418e8ce2e93e4da62519ad2c6c20a93e89569f4852546ded0ae98c8add1e31969358c561f86268baa3549da355556c6b1f263e776d20c65d6a94e2d62b3567648b41ec4c30c7c9369d1f55bab374eeba41d4536336c66aaa1d843a108a578646cf64a707be4e5bdd4ab54679dad6b1eb7c659d51d675db581d8db3a535ce486598f3c5786d9d26b9765a2ad6c5945a66f9514973d0b5bdee949b4848e8eae94bc1d46b2b0c27d38b92fa5071d3e4a6bf4e6c16e93a4c54a52757d79d64e1bdf2a5a138c2518d9ac6c1281c56d5ceac649d57e1af4c9d585eac9425064e02a5f6ac4daaa11af7423453d54ba5cb4498f5e9c089e6e9ce8d83d57ac572845187b5e97beed4c20db2a559c5749c1cf76d7aa35f59c56a6464382b496d654949ad65aa9b1df6a5db4651339492f6a59790611a5d8f549c47bd895b44a85a0eb55f16ba0893d095c1480cebab56367d5725a18f6c1b2655e7a616c54a6ef49066e6e665a36845947bd6f8ad516a655bbda783d9382a0fac60b74a8d5bdee83a7144de99b634cb92e74d6d7302b2c1b6c528ea5a34b3a2cc48ea3cf1323e4fab2af6c5583566c9a1f54b1759c57373d6dc456c855e83b915755b483e4b938d2dd1726b6b05c634cb5556a5907b4f13490ea71d27b576444ed43d6a65a0da3ecfa9a51a39ca84b935cacf1da768a5a96ced1968bf846d4741f06dab0928aba3af0439aebbecc84a50c21757a58c599d08b1b35ba1f53acb85653ac29484d31a2593634f56c5d264d4cb464a83a583da2db58eb5b6f36c68e92d8c543538a632ad654926d25ac7b85d125356c6bdf2849566c24d5ddba449b572e52b514bbb60d2d96a6e1b364ab54af29939d0361b2e6ad35bd6d8bef16cdb369e2a8df8d6979145d358b1f063ef24c2f6b5a1553a47d4d2a7cecc9dd5384b2b6bfb67cccf84d9484a947ce539bd708d5921be047c8ee62e72cd1b13dd6f8b96c8365464e829363c0575a3cd589c9909c12e535a9637316c08fdb6cf42653b2a2e6db36345d36ae7a62aee749d26b2907fa4f6aecef51b192df4b0a382b28ecae4b9b1ac64e13292e98c5309524e7ba8e5669274937a22eb8e1eb9ca0dd41d48c9cf73e9c6a610ac5ecabcc9fd5d07bd8e9e5cc95a69ab2d35b956542bc8b9f1356a953e2e [204,999,2685,4033] [2108], decodeCompact 35 0xb6607756339293269ab4020e76b60f725cda42f392d0c4525862d0641dcbc494f846b77d2336ad706cd45b3d14452a7a4dac7464b3bdc56de4d63e38946917364b5d250c26527a1f03ae4b3c9f17d2077aeefe17916b9f24b10f439e4b514d8c646c25b158ef07b66da510aa590b82ed5895ae955f3aaa75a39ee8ca30a45338e6ce7a907a61749d5d57dd30659579cdab4c9cbb46344b531422738acce4aa857c6759a2319e250638adac08c4adcc728f693d0f34acc3b3ce8bed23ab6e84e51ab53282acb9c591399ea6c1968c950935279498ebb9944d5ca2da2b8c5897be9462d4e63aea74a4a85e26836304b3107d2528d5d0266187be0e7b4ee6ce6b6c9a9930b45c57b320ebcc20e739ad958f6a350c8c1143360f9c257a355679a4d78eac4ad4dab4b0bb2176c11951e4a8b0d07373163952c55cbc492d63653ae5cf631abada3063eb5aa67693dcf7294e43b4ca49ee73312aadf29c68c8b2495d0ee5a2ef7a530abdd89becb745508cdcc7be2c62490725109ae2b769878d56b5226735dad6e2757de2f8be9973cec94e5584d4793a28a2985929085be927b10c5de0bb41317bdad5362fab5927b1f17b10f931b56ad976ba2b721d55b4f174e6b8bcf54208b5b2d392ded897957c18d8b16daa66c8ca68536955c96932dce8b6b27cd6d54c4c6bdee8c26e45914be1107c0d36398d5c6cc8d212a15ca641918aaf254d945b9b57b531a490fb298b559f1a51d483d728a9f7629b462606a3e218b5f2658477d9d47bd6c91a0b53e124a8b6739b18a9527be4e5b20b954453ea57a28ae9d2b774d8b7a52d71d2f3add49ae2c84a947323e8414a6b0f46c1ccbce4b6c9908435295a1143cf29ba0b83a09721e98de2e74639cc1748394e819ee9bd49a26ac8b1d38b9aba2aeb9c663a55a7cbd6a93fc96521a7ee0f54ce49520cc4d2ef354c75a308ab13941ae5c1f0cb8307c6b65460f925f1abe2c5e5f34aa318e0f07356d53d6d5ce17839d04de4a7364b6cd7a7c62ebe2f28164d8a6d173e724364ca42324162b09d8dabe0c6d0b2640b672ed57b58c6dad14b5cd7498c9111582ea33da0d9a6d17d697ac388b216d7aa934c96e835f16cb0c696aa8ae335c7479d22c64d721ae924de0d7c9e85d1ec3bd856d56b6dd06942f1839475d5d3c3512959f1656476ad2c825d6740d08c60d9cd4b739fd7ae2c8b96f62f72946ae55608a41eb8caa55e90e5dacdc6a26db14f649aaa9dd062e358b927aa5b776a6c542188e5f1546b30a19415a1a85a5b8dda864a526da10b1d0d5cf2762e13755ab53d764da4eab9e6a9e6e9c0987c5af5df307c56d8d9ef636105496f9d62853618936754a463936187d2e97212a53a8f931119bd7429ab37560482e31925899b5d473a89469daa457c5b5cda464b5b98f43a1173e4f8de32ab2297c9d1b2135a25b17c2523a9ac4c8ed7752d9d9c59394f825f07bd447b3f69c5155be2c89d6e7312c72d8f73b339adcb5359785eaf59d52ab6df952936b9b36a1cea52d3551ef7424942b6e53e696c5efb792ebdda3b3d4cb52ac8c5d67d6d81b98ecc2708aa90b9a6c8a90ca405286513a59d19422955a157398e84de8634e482d344b28d6b60b8edcb857758c20c71daf446d1851d189c912cd7c625f280dae5adf0b53764c2d16b2735b5b8ad18b8daaa72d6c9b68c91633632928ad89a35c85de0b3be4c9b6ed7c692b61cf42db772d8d01a97bbd507263185f4c72607842584ae8ead6388b83584daba31f174a099a6d15daac8bf53bc6f8735cd7ca14845d07114f842729d5d0b44aa73d2e9a5ad8c18c8be266ce49ac894636867ae74641ae749cb839e85c99771a197ad706c20e80a8cc25b65c1fe4d36d5221652db353ed59b5d273acc8d2726286972709bbf129b5d17bd8c9c537a6154c4249a3153dc1ee73d1494eea7bf8c7bc6b9cdd2b657774a12b3db597258c4df1832cd551a89a9d0652d19464e829d3641aed4574718f1c42122ca0863a0d3ca387b5cd5c86f6cf2e8a7a65559483e0e5ee2b831ceac569765256bdcdb2dee745d4741339c76ca265a7ba9562a528c5549d60791e095ca2e545ee6de42666ac6c9527da139ce2e7b63683a0d6328d5462cac6b172e117ae4f8326db4f168d613abd226c22e8bacf2ddad7bd4b93a315baaf62d86db1f75364b8ba15431ae740f1bee85649ecbbe308ba0fab5cb5be8ee36b5922afbc74864ef4e39ec9431882a0d4e5144d9f4b36b32be917b6d4a398e7369443e718b5ebe25aa8a9b3bb0336114b6bad086e2c8c589779988cdb26b5efbbd4dbbdf26310b8be6a64290932e88bf98841b1915d59560e753b3c314fb521b5a5f3850cf832f64e273ac0cc5c12da59f75b65684667dbf119cd7274a0c3b70b8cd706b50bcba0e5b692aae2b74e49a49a944a307c60d43970bba924ba3192deed214e7414a7410e4c3b58428e9b95583cef74a6d5488c6bec82b5eb5360eb49bb75612752307a10691a0b8ce056c6757c8157de0fb2a30ad2c9a4e1694dd792e8fc4610741f784e088a9e95c194a218b9b23248dcec51568c16b8b9936468f4cdea829f64d1d6d26759e56e9be2d74a8f81dce921a9ca5d66d272525ec8366e9525bac96c8d6972668d5b9b18da1083f506d213cc2cbbadf3831ef43db2a57475ce521494473ece652b4a4216d35cc92d75b46ae7c6a98494a1e1920c1f4932aaba9e9aaaec6b2ba527525b173c558994e535a1f17b0e882df0641936d15151af0a46927a5099adb17d19672e8d542608c9b08ce69c2f0d7aef6648f752e9064de89de34bcd8474cb55c9afa34eaa21708c6d0b59d5b5a9569aeb83a0ebba539d5cf44eef832885be79a3e2d9d72a4a96f6b6f2a45745c77354e1184b199460ba4f329daaeb27292c58a8a2348d5f19d9a99c8b4bba6bcaecdaaa0e72b0d6360e3c58965e54ac2d56be336c5f2859f49534d7d56b7ba2cc424f62dd7bf269abd112b2166d1785ca0a7d158342b18be0ea9d916cf2a949e975a3442ea63564e639f59d25243a00b45eb960f373a928c66e72dd6acf339bd33a4df263210aadec7224fc3e14844efcc7ae8c2f06cb2cbf29173e997ea58da2ab73cf38ca0ca61b578acb958f4661909226d75d8b7a1e9b41929beae7a6b18666bbaf127385752db389eca949cd1ba7f7c6ab5ce0b84596841b1b29335472a362f56bec8be253846f35b959aa2536c5ea7e22e8b1d26ce6d59a5493d53955454be4e6cf13265b264df08c18ca61f3943107e54b361f36bd760567624e11535cd6c692a5658ccb56353049ce28855ed7ca78a624b7ca5774e2a9c5d79ba2c442119d2ee7bd4f5d62aa2df58598a6c9f6c2d936cd415d9cd3526e929d284a4e8c1cb8ce86945ea7c190a326b63a91441b3bc1afbda0491df55c5f26d6d6739d12a62b82a925c9ef63dccb89ace5f7e6d273a51e7a4f0b9b6f18cf1692db55a6ef7a9729bdc84bee872e15cbad274ccf9c225745ef4ba4d8d6715a1ce4d6165b1559455094ad6a35087c6ae1d66a92d6e6b5ca9baf5aa1369d14da4ab1a558f7c70c472718364ed51ad6b9583c652bbe38e420e7292ebb291742c54cd378bebd88d52 [276,1019,2097,2131,3321,4079] [1579,1968,2338,3041])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked2 : words 2 = cells2 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells3 : ℕ × ℕ :=
  (decodeCompact 34 0xab568929cc5d1b7c422493a4f5a22c64a0baed366416892994d3a969aa8c2d10d845f4731d76a26b2a62d6d68c83192cbdab8de4882732629eda26f68a22c89dd59a62f9c9498b2adc42b4851118262d7b63c9e17265104846697997263ad3d514cb2673a568e8aa6873647835d058e8b7b2afab62d5227853a56661926d1b09d584451f67daac6a25373ccf8d66fad587760f29c64a9bd8ea61734d9e87c24fa3a2f941d26b16f735aa1dd0d4d63b5ae355d69254af03aa31cbe7294189ac0ef7a925b35ef65a492ca2f451878ba46aca4fcb4cd4360f8a2b5835a98a2d761a2e3dd35628efc314a9c99183e4eb9d4b9dad583da99aa309d5ac7628e9d0ef8aa127beaf7b6476bee7bb709896cd81e505b8adad5f64e90f722edac9d2cb20a6b9d24155a4d9af6da4b42e4479e4e8b0ac84e8a7a1ee2ad338ae128532c8aa87c3a1759d959574fa3cf2749187c60c951553212aa4a132454f756758357393590545ec6b18b5ae3243a8a848ca7ba53842716360c8ca0ea51efa3198a498c8ba07a9e8f3bcf0cc5b89b2719422a6c9316a1d1a56bb4c62cb527762a2c92a88ba9ab826874fd8d849d86c68f5cb15c324eaae097a68d842146b28e7c2387d8a96c6357358f731b2c321584f319c8f99a5f0641b09dad03363192e323c2935b6eeabe9772e33736264c5487c973739286497c632ce3daad651f6656497294492daf9c36952d666b9709ce26aaa339ae90849116365b89ab0941f17d98792d915d9d6a4257bb9ec639758bd6b932c8a3def5e2e49a1f5431ec8da0e82a525424ccb8ee5bdd6341c983ba26c210bd60d94a577ca896b60a24d915cd567c9b4455b0c359464ef1925a9b8e0d5adb8b45f68d52e7c1099b991639506bf0f732505c2f672e3469d917a8ecb5213855d69c963a3a298c24c83dceabd4ea7e2843996d5df16558a922d0a4873828ce639ce82e35ac1757b252965855d333445798bd086b7056c8ee3da746c2139560cbc5915aab57256974fea5b6cd6d1d399da57d229a3e0fac97263a2b9d5b1a926c5bcb1bae5493695c3654c558f836532392e446887b20e349b15c26e74dd0959cd961cda554f6ceaf9da0c53f6744d686d9b1a8d2eb4ccf73a6d9ab14451d4346356ca26445ce33a4f9298b4baac9420dab60abbe2b5de1b755d76ca6e8ce4c84d753c6715c5eccc2b36b5d094df12b9c853a037b6475cd6cb31e9cad368b2e473d76aad95a3a34845a3a9de8d4a069d1955d62a81d36a0e8d63e02ac12f6adec7be919a9f09d2d35b6546cdd693e4e84a747d58c75592556d56b9734c1c564686819ea7cdb0c35799c0b19c34982694745759b57baba3482d2e7231395b8e545d54baaf84aa47b5c68716a5aa36add738aa0fb3570b46106a0ae665ed752344a632ece0c83e87431b4a29cca3d6b7aace8af6fc56549a4ac6c2303bd886b1d09cdf65bead7a4afa2e1493e70bb5678457096d5384650a58f3db1e5acdecbb9517d6396cdd0b4ab984e6873979acd2da3d5154a487beb17d2f422514c2ecd6a0334490babf2e9412a222d48a68a4ab3281dcc9b9f6a1beb6590d5ca6b7427092eac629957c20d93950739538cad054b08635737324f551918bed694e6b3328a4d9d2431f14c6149a9d0851eeaa5b2beaa7645d39b1e8bc12f45d70441b03be33340b095a8e6e99243987941a88398fcc976b39e764a4ea2f15951af9bdce31d6f9c7516dd6b699d3aa9b18e6cd825d0bd63159b129b24893d97cad336a6908d56d4c9d7541b093dae7ca10cbcf0d26709b531681aaada71954ac9c1ef64ded6c26ec922e9c5b072a527c255ac3f95d1e76c2d79c8b2731956c652749a6bc79b9caab55e0fbb9b7b1a0f6cdc5a318f53d8a8bd4c6616682ed933a6ea3b3093d8b4cd92de24ec3d708bd6ddbad9bc6ab62d74856cfc3133a3d275598ecae229a2283d710c5a496a8d35c20e5c90e459888b9ee8dd2c9c9ad75e8bacdf9715d1a5d957ae10835fb4b196aaa4d9adac5ea0d8c2943bdaecb6705ba359b9b23d68acb62a9d56e4a654735297fdb48d1b19998b7558e5c94ebd4f2bb2b0521eb8ce2b7da528aa34745f59aa6e639176d2ad729906498a8b6116be0a2d24fbda8d33664735ad4b3d663aef92d2e3cad5b3d738d9085326cd42cb8b1d8635ca912769464e6520f525a39ccec623b07d195615f0d1a76c2dd3455a97be6c3a4cfb3d72822d07f5af85db3acb4d5d52ba5e906551b855319d18f1c9c85de4e8c609746084c4f8846116b5b162e889ee0d7bd6e3b9aa5c64453a2d8c42cb21f7ac1af6e5f1a22b1a4e0e4ade9b49f1b9e30a35ce82eda9390abce088262d7caf09a5ab6d1b3b36368c236c99ee732d0426f1a37328a9d19e259b428ed4e8e3c1f4a3d899a72e7516c8519664ab87316ea937255db471a664c959c15d1b4dd1829727c50cd1dfa93a0f6b9d48ba967beb25bdaf3e1f4b555493a353bfad7a8f1561b25cd30621b48c2a392eaf94d6675d6c742399d28f8cdaf8c5d2a46af85296639947568c83f8e75605ac2b3badd06b4d5cd2cd533108ea989b1aa951ee6bd267b5d194d73bba37bb58d944b7936085d9d88517445e0c74ac592e107add0a3371bc5528352dc22d453ab74bbad746b18bdca5bde89c5f64b1f39a652ac4d27da738a6b163e0343e5a846704b1107ba0e3bb109957564e50936387410e815e98f64f63f2d71a8e755ae72acd8588d62b5573a0b9c1cbada3183e65a62ad7b971931f0aa98754d2f735ce65a559c60b9baf98be2b7b54cab90ba2cb45d1c75b6d374e11a314d7cd3790a5285d2f939ebbd22c8b5127acf3642398ae148a0ef54ad363193ac9344514b94232a208b5da39b2dd153b09996326b9904c990b3ad15d5edbbe388d27b83ca994e1473230b4245651ef9e1312ca732e95581d0c6e98b65d9079bd07cd519d2f47e24fdcf94a362784ee8639ed636d45ba4e55e72b3af09d56ea32aba2e7a5e4ed9ca70ab1d4636338aaa7bca125c8ec7ae94a45f72c66edc5d45adaa905f64be27be5b47a730c16129b2f08c55555e8d6c1cdacab0a4d677d58b641cc8be318baa95b590abe219c20934ecc9178b73f0faaed06c1759c77e84e56856b53424963ecff4dcd61e0aaa34d4cd4a951eb74dabb1e0a84a715b72b409f3955eb332707c509a86344552d63ab36ce759b9ccdc7156c1b6a39b07c9f08d24c5c14f9bd98a3586f2e91626378c31554eb4b3e4c736152d32b3e18bad0ed95cce62a0edb2899ccf0b2a2769ead5d68d5695465974d51b1daaad652d08cdebc658eab56b5420b63670649c7747508d99b5be0f5c796cd22d63e0c4c66f9532dba9b5895f191748842d047751925b1845f18c7389b9cea4e0973eab73230951d1436657d4f27aeeeac290945108a96e8adcf61a15439508d5ae9d54dbb6354a652895f373b17bce9092d2cb29b48de896da9b93fb45b20dac6705ad979364e7b6937b2729a2cd63695921b2acd0bacd7173e0d831b793e72fcdb59d1cb931fb542464aa4a6b5f44b798641b0a55ef53cd0addb04a1527e99274dc8e49d25ba716490f64b4bbd9937c1fcac9b5aea73439ecacdd79ce51 [646,1481] [157], decodeCompact 34 0x71ab27ca349c5772ad5663a6aab6f2ac2925a1d39d9c55cdc872985731a69ce3063eacab5e769e51832318c65383177b4e35235d78c1ce73e6d7b4b684ab5841eaab9d77ad505918e6114e84daf7656e6c5504a2ec5cb2b9bdc98da8a898ef891c7741ee4ce6c742714b20772578ac58c845d5532a8626901b62e739f22d58f945ef725cb94950229314b96e83955654957a9688a236655ceab2ea54ed4436b26b213517487423570db38ee0f786106620a8c575c39ea8ce1169d8f8be1194d3463db61c58d9b1f4c3e0d8b55476acb8c9558270b9aef742e0f5a5d29da8bcf9cc7bd9e5c17072a52d52095b0b1c3a8e9c55069190b3eae5260d9aa5243a7295653734cd7e58da6573635ab84655d44a69228ba25976498f7c2e64aa4774ecefca107b9095d2d1cccae6ccf57cd2f9b533b31cd74ceb94d687be30bd2925226d8cd6670d93739e6a48e7846b0ac548851b383df3eaa70aaa749393434212841ceaa950622919424fa4e51ae64d6b5e972090939b9ad24e356695c270432b794ac6571e972e0e7c33024e368bd11b59f6c2cc893875945ec8aa2fa48d07cdcb1ad4954dd0430f09be89cd99763536a421e5b74f93550a2b2d745b4439ec7ce795ae0b9362b624b044a513c6595412b89e2b8be6d351ce9cd8883b4a73918a3aad6c6aa0c54db2ac82b521b22539c6317cee28afadd417094948b35238ce0dcce43735cea41f3aaeb27d18f7368d6a98d5bac993e0c93f0d9c3098368b43cd39a62d449389358fa348aa31a974a149522f7b907a366fd62308b8b0c1d356c5ab6a6306d24a9296ebf236352d43b99694dae6ad930c574a544f449516aa9b9bdb84dd4da0e87bc62d72a6a868d30b714a39b274d2a936373f6a67bd6a53d5d34992955d15d23ceac195d1719420b656346ce359a9767ce674b98b834f6d3d528aa29a4630461f68cdc579a54252f6ac270741947d2505b90a73dcce62ce5b8f5725ab441f2fadd583dad7adb4b65d45cdcda49ce5511153a4582d135de89a52b38322dbd9b61bdf439e899b930b4aaf74e4f7c5b03c2157316e62d4f5db0a4c12b7e9b172f67537258ce4c9d28eb29ced2ab2a36524314aaaa5444a2e5230c831c9e1dcd7cdf46d2f44398fbd633355f18a5b0cbe29526d52262caa616a39af7558d9c9cd4b88ca3e778428642970939453ab57756cb3423484db85cdab932bc5496c6b5306bacf5ad898be15699e954d23449d24767081ab18cdb1352f25a511695b1739066b1b1951f07c24dbd1ef96270a39738554c535315c9985ca70699b39c9577526a5d1f254a4d6bdaf5a215831cd88ab0b4577d22eb3c58ba3249331897d6ae7da59b3e8f44c549918fc21ef5b93174ace8b2658998a821d74a64f6b9939a24b7d8f28c9bd835ad73b0eac20f839724de536ae0d445726298a5364cda1a84a673222b5a2f28952af65677975b373cf56de4a6326c91df519e4d5b60bb650a54a8d6de138392da31aea5a4d9b6d09bd4f7c651449d19aa69432159c1d3698b4842ad60a0b5c59573971cd1d2831664432cabad28623173a2b9a9e67c27673a2d7c6b0d360b94650a9dca93e8eac2e9ad11272e66cc6278c2f5d41e37da96424eb4350a6310e8374f5ca315e98d431d7a328c9ba5284a5348dd5a3a30ac9b2849679b70885a98d428e6c24ba2a2b6ae5393df44d9b19c5ee8560a9b207da6cf855d25ca544ca3782d98ab8f0ab62eb322d7b6788266ecd190739cf95d6a71a2f739e994e719b5d87a92d8c14ebbeb2b5b1093a30d59299ae576c9ac7d50d6aa2d736a6b5d70432034d1727d545d39988b26d729d173d259bd8974ad5a18d1941ef64dec622148b584aa5b692b13729b17c1d0840db946b5a256f955a7745f0b59ef6b5729b5e58158f96656745d4921f374955a99f239e6f932ba3a957a21f559ed2329335caf24b18d9191e5c5f37cb2f54aae851adbd1ecaaa4b93f317c570935ee5c1efb39c88bec4645b1829a49ce125a6286b66e738cd8b6527b60f8356f53e507aa6aa5327bc9ef84ad25cdeb8add85b111941f17b6b6ac98f46d7465d976de485a98d9426c645ee61e514b5ae59f789ae159ba115d2fa9a9fd635cf5bdd99346d7a3888c58f4caf8548f26ca31b4f307726f711933c359ecd746bcaa6e5506c1cd942ae82204bb0738320d5c18d8453085a97826567c997a4a67646f28a1d473b8f9b637925cba5d386c99382a41725d274197d2d3b73e317b6d685619a36255dd1464a989b513649d67b3347a92d9b1539298f73a2b92a5535d728aeb87e2f84c9b6b1cec7aa7094cd0c3e8a1bd8879e765d5cec3a487adae5bced63a1683ecc65a4f6b54e6ae538358a8328e6bdf27d2b2731cd8d9b1868ceba94e849305b1d1841f1a25ee9c6e86c270322ac64d4db54cd6c0ca8f2319b6d77c69305cc99d6cfcb2b472f2e545b3b1f075d1ef4b1ae8ce18a5e929391564e24731a9cb2324ce0bbc1d683dee42d57a5546856b54c1cbaa8f03c1aa8b2ad5ba8a72d96a3a0d639f07250f8c15095150a4e523e30dac90e94f323410c5452f7b96d8526a5499359a30641d265753823366aa4c73d2dad5679a99b7626f6aa0cad7347d60d7c9c8835d49ca6995aedb49878e1ea6ce9343157a4dcfc41906a61a84975839735c9327326cace5c9bdf079beea3e357a26a8ce107616ea513361f10935f2a3cf3938eb5bab295e4f73d5472eaf82a7073d73140cb925eebd551cc7108a8cda4714b8eccc360b7566fc32b29a9306c2a65aead71e8995e548d8ef64370a2e0b742c73c2ce5395a299d12b6aebba4c7ba507b251a460e7c2ad5c1d47a9b4552d6bd48e93a2d9276e44194831cd6e9b7599a74954c3ea6b845e665e686370bb46185c9f485a73341719c5d194e8e1ce2d7c66d5bddb9b957855494d5928aa5094e0f541cede6ec64b35bc8cb44dd143815835d58b6ef940f08b591e564f72a4b7b610619f5ab911651a99d9319b26f72d4ebd2955c52cb2e9592daa6c609a2e6f7be4f9e1b04c1d4a5569748ea53a0f8cdf19da516ba64742ef5b97454b0eac92a4d6187ea07c49f47ddedd4d948c633952187ad2da5d106498c859a98b64f7c44e7520d72c8a641eea4a107d673722537d1d761e16cc4f86be70aa657a3215ad0ae63e3275e2e830aa722ec5d693932734ea7bd45b1649b1642eccb65b5231382af07c56d7ca905aa12341f3ada0923eb33bace85585a51ab6a9d55ceb1656a6a3e28622b3d3b4abb1cd5c91aa9e27e35d791b119b5d29a63084e5325d94b59939cd339d5336cd709e18dac5d49d14b74a49cbce99aca96c8d59b56e4b20e54cb46cb697d175b496d42daf41dacc460e7b5ac7b5739bd85fd9c4b9d2c64df6bd96f432523393e63214960abb22106ce118d1ef82b95a4bcbbc4d0c3aceaab1573e53c530b5462bad6d17b69282690829b35b98eb21b2cc1703c52e6af144c1f484a1392e516d0ae63d6f641f46b5cbada0dd36928367075b2fc19746c1878c695745b21ae2b83d4ba4af0aad96a2111a1db46ce6da9e2c9d23145a5564287446d76c1ee649cba42d0649af821cd8b1b4726ac4d572ad5b16af719b68f [2346,3818] [1049,2963])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked3 : words 3 = cells3 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells4 : ℕ × ℕ :=
  (decodeCompact 33 0x89a8a465efad9335a5cfcba1282e5353dd263ed2835f3545c89458e5a216ccde7635a791a30846f384a117c9cc8b26f841777d9f1762135c642a328e3c5cf43d758da4d7a96b741a83a5d59acee62df4841b2832329e54484227b5336a14fb7268c8ae8e62e7294c4f52e906e26d6d1f2c2e549a5ea6a6ceab6d284229ac30e2bdc6dad8f5c6881d9f18a2916192a8b60f899328ddca6b2b78ce2d761306aaca936839aad0ca8538da4eb210e9462f7b2135d56c6c14f946234ce365b1f33424d5d6124d335bc58f7bded5c20eace1164635c39cc92a8eb41948c6484d630d416e9adcc5c157852766563583cec7c26c646069ca0f3af4d6527746712a2e72822578c731665af7b1b162f343b1ef6cdef6ba0aab66a85112d52736ae6d7ad6f856529b1ac9357c91ef2649e9654ae6be363be34319946c2475ca0ccdd0e7ac8d9be3394b303ae704d3329392f9bad3c1e71a8a766212b74569ab1ef64674359cb945985bab0562479c2046da4e641368c9715ca2e64f0b8ca398ce123d52f8e12fda6718c22f73af45cecc543769a6aea39f26ab2f841376e69073aaeaba6ba414a5325082e1a8e46c03dae6bab163ecd9b5d2145ee62eb3a41ae75a4e7ddef73e9774968649cc6da96931d5836298be0a8d6a9b20c9941cf935cf84d6b93e56e2296661f381a54546118a54c1db0ca4d97bb67166953a4acda50d57d52a72a4b9b250aa58f566d38a2275adb2bc68c84e0e6b2706b64da9275621d17d9d5821d29b691ac29164572cb230a3591d58ce8ce90a2ab083e6a34a2b825f4a357144e50bf6104e18d635f45993194591859d26ac12831729c593344cf9930c7c5324dd8e8bd91bb18d749afa42ae539715d572a3206932127299174df38a5ae729ed4ce558c3725c9ce9a8b743e6e93a4c3a5aa6ba37a418ec55f62ccd0a512f6b50e6d9dd44eb47130ba426b8ce71ada2f2fa0b9394d849b1a25cf5b153841f8511a6cc5f69ca18ab8f0649906b1d67b0f77b16f6d152ca5d154d54c3a74bde4d8122c84a55855d28a529415883c1b6846177ca2c7d9ae4d1c58b350c215a9384d541d17cdde9cd8fc34f4a26ab631f2b45158212b6b5eb6558e7b6919ee5a952af8c176a49ae94a4a52dac42ad4b4ed0a299675ed26330e8494c9ba93ad56d93dd196d8f3a95074d31bc1ee545527c94d44d148ce36ac1f6869b09b1ad831d25be719bf92c4e596e54f8a5a8745cdacdf589e096ca6acb5ec9be6552d6f7adf6766b71b19483dae5ddf151d5bb2551eaa4ea44ab83e1774ab13320e8c5b07c77071ee99bdd08b98b7ddeb5456f9ae7793a12b3e46625ef5c60d961e95e59124e14759b090a9685e8aac2f64eccb54a0993dd25cdcfa52558b8ab5ea1283b0e9c66fb2aca55e156adce7ae748cd87836539572f9cdd0924bb9d14f5e6687eb10bce2ada631dc6b48bdf0925a9636ec8b9568a12e831ff439d484a12c35d1b420e51d7464d559a57399debe3df3835b885dd96ad5854d567b96f651b25d2eb8ba09921f26ae8e5b611749d742defbf50b82a878c0d36b5ca799b3b3a86ac9d27d6ef5490e94a314d5939d6aea99185ab7184552635cf7ba2d93a263c25abc34e5be524d1c8b3ed05ae0b7020d8c2d6535f7bb5528a25375ef5536d1749ca964ad849ab9164e8ca2dac9d663f08b4eed64e4b32e0d6cb5a5b5caba1d02f5cf34531936713bab17276f84eeb9baadbcaae9c990c31ab55f2fab9d56ba0c6c1f0539937cdeb7a718e41715c1ad939f281eab3c649e3674b3571b45ed8ca8db532b8d2afb5623a9d975b8bd6450faad8fcce4d7d9ca836f88b1d5746917b94d639f0859ac8df535d20ea48d1549ea84a0f9ce3072e0e3c7765bb4e84c2a9c26d79d8b9528fc2deb4b6b9642726b98f4beeb7158f8b14d8b1a96c690849936496f831537465264acc63d71a3eb25ab3484a2dcc6268b27585b2c4e5677ba6b93de993a783f1bcc3e2f98ead7a2aa5d16f6b5d2a3db14d98f69f566de288b97064b4c8ddb09e1bca4545731709d1cd7af7aba5f564572756d076114a4a355216b83a4c931536ba4f9c6b4ab1b89be71942943cce74996da3c8bd18f86b10993672c5a6b9ca72cba8b8bed47e4713424ea36d15a7b2bd9d08d5f164b8bb61d16d6784ba927254b4b6947c23284649837927b6708c26db4d70945ed84108a3a9e2dd355dd6fc320a6530a7cab3a2e11b367263f148bf099c2069d15263d905aeaa925ed969f05d5f6c35b44b574ac16c6467283e5c651b27cad5ad3766ca0c735ef65674846ae535f153aea5cd159411363d88bce2c92e9374b6f9e51181a36ab54a9cd8b9c5d08a174339f0a3651d6a15745ef6be29531d86d26ea51725b5afac6f2259eeca267ab58ba5e328b3ab852747b51071e128d66e7d2277470793217625529d1cb8a19b8a132b4d518d22a93e4e5c2cf6b4f68c60d449388328e74b0e9659899ece4c5ef746b07aa6a84675539d25d711a460d5d1f6b28f24c1d5b31529c92c439bb562cf8460847a4e84a178c2958c22e6af595aa71ac1d669a148412eb5585cc3aa92a8eaba4e5bab265e478c99b8a6b18cb2b8c62d6be4dbb1716876d1ea11aa23761d136e9786be21445125a96d64d16842117ce0f52a076298a7cdd892a6e755964adf78e5d4c4deca22d2bb5d3ab77b8b5516b28f74a51acd90866754e0e673d9694650a3acf5baf68c28f835506c266455b95c15e7b21b9da2f7b67455372344f1754eb63ecb9c9b379e753af1294daf9bded6a24b7da0c832c8ea1f66aeab62aeb7cdcbe926cc41f48aa6a84deec41cc7624a941ce7e2325b1f093e498aa11e45b4935ebf2e0a81a73b4577ab2319c4d7849c66297184e5a8bde84c8e6ad28ca41b484691a458e2c95034ab39a6af935ba93d2e6b1ee89df3b4e5272e7153fcf3bab16a9b6955fa9ca6e3b5706c1b0a3e756b5d0836ce7cb4e9a6ed5ccb05baaf5d174761ab9cb2e6c5d3bccd67b586d3d6f734c98ba0d81a10b59b563a0c5d5904d24c4b22f85655a4fcc9350fbc2174c5597598e8bad4b4dac54194a3eef9ca899c52e5be127d22a73d9062e5193d91855a5ac1d0a4e36a2631a4a9183dae9ca8f679ac03cd18ce69bb55659d54d456f8cad0a56758260a5420e7ef2f72a6e2b630649d15b676936705b6315ae726bd5a829347b8ea4d9cd635d34ba6e746737cd37749d9942139daf8a3eebaaa307a97684f106c9cf9c1aa4bd9365d317514c94e95a4e6ec448b8c94ab49e0bae2e456cb34a56539ce5b5979b1f0cb62af2d2f851e76b28d8bdf27a791426aeb36cf6352b9bab1849b36c970ab597b3d378be363ce6b72117a51146b9b8cbeaf849f0a318dcc9cd8d2b474a707b5b89652f53e0fb1955cc16baea2a55509746b58c6116ceaf9be0d3da695c98ca31f475ed4c394f654ad962115f1f05bef66c5eb5be316d9288354d834afa9e0eec1458c20bbceb4731c8671b06e60d5c7f373636742555892d84b2cc41769766fc92ca92f0e85150ac553d5676936909322e9b96d53f0eab5a47e32daca4a9ce714570b4f1d4a3eda8d21193519745156ead98deeda59b254d72a491b4bd6e7e272 [102,384,551,3417] [2334,3065], decodeCompact 33 0x3d1ac5ae977b16a92e0d7c610bd250731a7a2e7793612bb5b1895d74c14d5656e7c28c69a855c1f0738d09b6895a666636295352d7b62c8d2516455385eabd324ac41cb975b6830ade42187b98dd3de881e53731b45c617cbd8a82df5519c97cd29a51e88aa3fab1937c5c992dca83272631c67c13036e3233d0b9b995ac21299d356c1fe94a2e7d20e78a77ad28b72d8a9d668a36579bda84b5e97a6b0625357c9fa6457871e767652b54d7843ad36328b9bd728b1465cead8ae28899e9955948c1ac93e2b518f1639ed9c62884d33ae0727b4aebbe4c74a736ce0bb3bc8ac6d06d5523be728cef3f1e2f56e344adad5b62f4a82c746717ba6e4b569951f8936af6c6a1716532c2cea4590426ebb3716735d1bbeab6b6cf8adaa8b243abdb09428f84acc7c5719366c8c1339c9eb746ea73df29ba4fc29d27ba376b58d9d4d17a9ed82d13a9616bda6aabacd7b2f0635ac6b28e8c5504ca15655a5649d4699cb74653b467f4aa91a4273ed52c636335baae94d537b5eb741ce3c20f431b774dd364a0d3be0f726709714e951333aa15659947ba29a2d2e99ed0639489e9f0d173095594ab185a297342278b4eafa49b272e867ca478814c7d657946136c998336884b376b3a28526760ddea8ad349220f8460c86e37641ea9d630db9929b9d27c5ab4356f64516ad5cf8c1f0ac9d5642556aa13419a88c12e638f2772107e14b9ede96b49d81e0e5ad7a58fa6739ca925b48b1ec752524cd6c9d26d7bdad8ce524b5cd645334eaea956535a1f293eb4631bb94e2e9da676b1d0aade96473474e49831b7bc0d38c96eb4e2d82a55a45488b6f56476fb418b74d0d935ce9b6748316d7a6f09ceb18d137841cb7264bf31b45c1a4936b95d76a52a6f7d99065ada5c20a9d6ad7c5d79e22c74f937cdab7db0f4e5baa518d545717bcee32aed6dcf09b6f863cacab20f9ba39412274a29853271bdeaf5cdd5bc9f3a72303b2b342eab9c5139bdd0645b49526d7b63265a0e849ca74defc39af73e6bac74f4328984653b492dbcd337d2549d5f054e7083ea8bba735b88e93d8cececf74ad18b9f07ba0e6c9eb6bd727d62aa2aaf8cd917528c766395b2f1bc18c6d96a635ec936307b6c790d546eaf37534a7c1ef5c8296cd94a45f6b3a736c0be741315bd317b92e71a537c66d8326b7c5ee6c29487a558272dbcc945b2d1ba9ac4b6b0cbda8648af64f29c61d254d33759c884a909262b957cf43af25597173e34862938d5ec529c5ab605a3e0564eee7466c6f1a97de50641aa722f4b3d30965987b96e8466c8b62ed370d6b1696af349c9f36b673744ed5c9f08bd4d7b975baef0b29147da8a82ed4e598f6d13065929ab5d5a49f3652d2556b1ac56da2e0d43e6b6466a82df0bbb8985a025e10e7aa69a4df0861109124d52da873d24841a763e966ba2f52dc583cf064e90db2a8723d47ce2c64a71d2dd164d5084def6aa55ab5cd7a6564b24fab22d935f984e547b5f1955ba7d2595e0b4b3eac641d44d20153e678b2aed460db5989639b77c26b5aeaf6ea34841548426f9d2118324e8a6308c1c864da39aa7a6a97863af0434ed7d5f579a51c496bcb1958d54aad9ce73d8c3a6ab654ecc45616c29794d45952149c2af7d2d27349182d789ca357538e9514d89f136b269abd6d45d2d92af592a306dd0c82e8fd59ad6d19044a3293a31c42293464e92df0235b27272a62568cba93532164a23494336b45097da54699ec8e4b4850eea1c90b322d6414a6b69a9bdca615c66b22992db18310b9dd0c9c66ba0989b42133c6ae74171736297d5ed0ba315a987d4633605c68cac84dcd15c3f46290aad4d071e0da334c9420f94233ac9349bf305564a94a4dc41d37d62e4cf0975aeaac693ab9979ad36b262c7b30ac56d2826b555671cb1f58550f831929aad35c9107a5777ddb35b3575b674540917aceb935d38491072def925955d153bd2359d60ec9b1282612877319aeb65a95aad5547c2af8d6c65c9acb56d77d252d35ad5564c5c9c5a4d509c5ee6bdaf7da917e577625cf936718be71821ab6ca6bb42529d6299c24c6c9ed7ae2c43f733312465ef34598f7c594629346b1f56d52db41caab32d2b60b5f2ec9b26f42a77525ce5d5cb9a4d37a8ef9d1903ce6ed4a0f5adf3dab1692e336ca8cdcdab6b615a32cf445ca72dd395e6d72172851ea83a8b8b5ce85211bbe4e8c5ea82e137de327212f9ba0f55653cb5d25396a6f1535b619772ae6b9ce65adf626afac98d93d35026b0291cc926897ced08aeb52e63299e13eb10e72e3673a72aae8aaba396c66fbbe996c6ccab50b92a8d7c7957d12e9c293b4a5b7314f9c1d1aaa9194d908725774e116df175a9d470a0a82a547ca0c93a9c83af46cd72caf6aa32b26d5f1b6637b5d746b24b7be7574dd28a1ed4d9ae77249632328ad948a20f6afec25d4283930ab9eb519716551163eae8be4fab5b6b4f50955aa946ac94f988d16f5362f5b657451c9c51348caf1741519da6f6921a5b9ecc562e6dd93635466bb89ad952641ad74aac939718a8ce34db194a0ddb5697e2069ca6c7d31184e532d5b65318a44590845108e30a949d64beb2acb0c8b5507c56c7ce33739767d50bb325272eca6dd91aa5f052b707c1d87b1b3ab2d5c4dac5d0f0c5add7b9cf7c62b72e4bad550619af5e9ce551b6765c77de936ca3a7cfb763690a9d92abdf363af1acff1836757adcb51e9b785a741ead8adf4799b1b3ef1b96eda4576959976c9c841a7793d4c84e0a6ddcaa4e689af1745d2775a52755995d2726cd547bf029bdd5a36965a9cd5566a5497e852957120dbba3563a39961ab5b9f53d1b16ae5884a4ca2a328b20fab247bc9325750e75dafa3aaab2097a2d709bd07ce272a5cb87cdf9ad98e7d17253e29845cd8df92931138d590686156b23174d916455883a178214e79a129ad493b22fa62799a9b47accea45708b2ea7aa07385b03c1f97c6108c652559ca856afae186c62aa7320f3bd89c35d0c524c8f8f18e92bce5329b12b742696d2489362de42386b63283a0e64989599f66ce688ed9854ab08b6d07a587e46d0bcad192e4a7518bbc52e6b94c7be11a311386e8d96af88dd8f8b62e9404c86966bbe71a30ad925e8842ada61f0a5d97949f1719728cdb2759cc752b493594596d4626947deaf5ccc8b434f83a6b560eda52b6b096c855d882ecb4714b64d696a619fd1ceba9898f12d4e7b38c1b98c60d8c9139e2d1948eb9a773ad59274a12a4dd4849d38318f7445062d57656576b62c4c1838c9f3b477aa5a8db458dc3e489e0b063d90749e58cd96c49af36a70ae22b53f335422c64a84724cc968ea6aa308e4cf64718c49f494e74b19d4794b78b1ee68e8e7bd73b42af5eaf082e15a2e51db2913354a7664e5b635956f1c3a93b4eee7baecd297053b144da3194292bb96fa59ea63acf89df153adb9d178899ee4e4b073332c34d47d29689ccc439f7ae1290adac86252a44659d90fb295784672af12ab5acc99d457524e61a90a3531ab94a33f8ca71c732db49cd6aab5d27a62a339b37bd357d17081de98aac27218e746b0746d73be4ed6ad39c1b08338dbaaa8 [710,770,2248,3394,3705] [888,1005,2742,2776,3524,3741,3932])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked4 : words 4 = cells4 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells5 : ℕ × ℕ :=
  (decodeCompact 33 0x431927470d6461762a6c79eeedb6307392da524ea41517b56b4ba6c9554a51e4f639907b4f2aad71641c95b20573a143d2f744669c42323c236a412e7a1b1cbe9792615829508be6a6a174dc588756316c28eb662faba3283a2d84b12a456a71e8f6caed72db252e0e53e28491769d20383e546424783dac356347de8f85e4f7adad43e6da1970a4e2f62d707b1ae859ad8296f6598a6624e6c232540b47c4ee5bcc9729edbc974bc1517c28dade6a58a6b940e7b5ecead1cb8a5b354252444f363d5099e14ab24d7a559dd61172dca64d4a94e5663173a36475b1da95707ae9cb6e5b46b5959b66f9b1f57a74a52dec84a114c5b25d98e3c5994ce6b71def4e18a5e8a64ca0c2498f5ad8c6bd4ea3d4c73da5cc5ee7c98c6464a6a5b41d10c8366d9bdf57be4c448f06cdd2a50cea358c64df0841e89bad06a8d38aecd8db2e7be40bbda8749f08266c4a6ad4cb145ca295d1b01ad297a5b1cb1f28f9035c4f293a5462dbc74a8f8c2184adf153b12ad55293699739a5acded4b6278de859bdf3a5ab962e90b15187be335b149a42de3c22d7be4969a2e8b99783dcd99e727ba4e53d0f8b26d83d0784516b42548a694642ca7ca87452aa63c6e459125ba886ce8d7e10b73a334de93349a9235ec5b5ef6b2f34f19863e534dd0d646f5622cc8518d856b32b5f27a64f932e9ba291ba1b86424c64eea5b5695c9ab75689da1ca2b88a72a0c6c68f7452c6565a745a9736ea24c2d5baaf4d1ac66288855f27a5f283a94a3db2342e77b10babab1329b26b612a8e868c108a32af8c1f04d72eb35ee429336deceb217290f95bab0776595531e4999319a9cc4c60f9a21681d0b74d1274d50439d3834b313d698ba4dac2e4636937e20c7bef37bf70b52715d2909b9109c213ab1cd9da2b8b86d479c78c2b45d62882e4ceada74a9cd5c653ac59273df9a3dd376a2a8b1f093df07324b7a6935354d1426e74a4c8498c94dd67aeac70ed67c953a432d84acb9366a591947b888cc1d27c8ca3c271739cf7ce938b56933a2b93a2c8568f8460babeae93e0e9b9f085af87db559dd308a1ee8c6513363423f7094a31539789b2b185a8d4da2f4357564da8741f16ca0c946a44c1445c2b87bdf54ded64326e636308b66b49728839f494e2d4b14f734f23d6b3839d3acecb5b9d4aa7155c1cf525d2ac92b9ca76741b64358c9c1f25530a8b51592d5363ece94caf62d5793c6d82dcf432316bd133a2308366353ef6a35726de4d3a6696bd436bde67aa0f835c83d1ac7a9b15d6efa56536b6158e59b8552da46ad99f2f72d342ba758b109762b6a65e9ae24a0be8dd19ae642ae6c9dd2e56a5359478bb1735754a1ee718309d277c4e8c8c5555d59083989d396d6558e69e4ba357542eea5c29182a038ce2cab5ae8aea86be2a65132aa6328c1ddc1e35a3db24baf1812949b5a6b16d28bd264ac4a73750621f56a5b194e359c6d76d92f5d60a4b5f493a4e84e8faaa0c859cf5ce0fdd1ce93a75915eb83db584e78ade471bdb1bb610735e94d9cd6664c95e4861e4a4d66d53b8f539b21ca092a6315415463d71846905609e93db485f4d6ba4e8363090dd55c5387d20f89978919f69de82c4a6d649acb3e734a28b93c8d5414f7d6cdcc9515b511e328f84a3491a0e85d376c2729b6137c5ec9adcca1549a1af69f56d4310a5b38eb4ef9ba5748899392a5445639b3d4ad422bb20b451db073dd39bb7253db07aad03e9107132e5e4f052d6dada75836393298a53a4b3317e74e299cdf29d52c32dea9558d9a6885c169a34ccd9e106390703eee8cd0faba6c34e4d9c5aa8f2cbcc194531f0ab0cd6364f4c9e97eeb0949b4536707b6297b9496a010c2a2f8be25932f0841136be73ad4714c22a95d7353e0dace4b6c5eb529b49cf4db31cf4a1afa32336593384dd3a48d39c50bb49d171df46cd15746eb935724a7905cdd2b29f12b9555d6787d24b7b614d2a77945315c9b7ad23a95d777b6ed452327d18d9b511bcdcdacdaaaa9547d1ae8ce6d7bc8b8b6ae9becb934e49b18b5e26f8e1f79bab5a31cd8bd4c8d66e5373633b6cac5539bc917364b933134a4f74c9e47497a8cd51a39879a5d48b275949bd7aded9ba0b6a6509c133836117a932b1ecd3515222d8f7527289aac9318ae558a935b144d0f23d4cbd1b661e2e53d4e539ea8d2f5b1a718b2b18cd6ca31569eeee4be5aa3a937272c6d2af6a8c66c278bcd877bdad6b5ceac60e9a9ac6b5cb6d14e7b53055d726ae328424de563283e1375e744cda9744f0940d5b3676b59715cecb8cf0e915708a9ca519cdb4db27a86e8c60fb50cd335bd7d88d561e86c22fb5dc89ad4c0610a5bf3885e54eb1ac649f5836f95b9547428f94f0c9ce4c0ccf58cdfcacb302bdf15a1576ca4ca0f1553a965d1707bd308aea6fd18c6360abb5c992a2b615ac9d150aca0993d8c3a8308718d94ea978e549e9689becf8a557836949620b7d6bb721335b9696499595a522c66bd716e93d2ead1e88b29175eab83d0b8c9a98469732574732367de0d9228b5bdec8ed6f652187be518432b6818f6a9ec7a98b636106c5964426fa310f4c67d642aaac6538a8688d1aa92d9294f136d2b76b2488be05656ae6534e52dce9ae31bb8aa425b2b9e8d79211b4535f02d5649149222ea41cc53d39749c7b120d7e9d56458d554cc9b24f5ba11232925d0ca49a7d8418f836b0bbe4473ef26b5f3ad50fc319b7c28e85eeb8c1f1c45f34a932ac62f82e104b18763241536d186a537d70d6b1ce64aacda8737dab1dca189110f74551831d26424f9b55468c46a3a6f3b62e83aaeabe2e44a8f4b5cd519117228d49a0d941c9bb1f1741ad5adb5bda6b471ce629f29538b93e1473a3075685705b3540c9941ba7c9cc93a189cdc79ae539a5692a2705b70eacdb1a51b0cc1f47621183cec545d65967a33e9a8ae564ba514a951a37f095a5351a6e8bf2db4d8d5da0a6c5ae7b9caab58769630351cd542b55364d861d13aa56a3c9391d526317369e10bcd0c8d18f9ca08539ee6aa168bdadc3db58ae874557492dcb7a98ec296b9b1906527b9a5ec2c528c49f3a328250dae86208866ec8c58bcc2509be3a765c58a627c423082d0b8c1f37c6b2832ce6ddf54c6cd931d1ac9bd6ca6d2ca6b6255a4c52d93ec9339f3a9e1896591ce6c78b256a51caad1d45495685151746ae64a16b7491a2d738d2f46968a545ae54d95931919269664a157a8d5a4970a36ac7e50f4e4d87cad3b45926ea4c851a383e516da484c8f76224e3de867ba2c6c56a8beec6516bda26a7d5128a6928a59033a344a8e8931b09a5af74272dddea329ce939af5e5486626fac62b8b9d07e52cd4f10b3dca845a45baa7955f0cb69189cd8732357a2b03aa8a94dee6ad2f3466d92eee4ce55cc1b8546938ca8a6560c5b5b0b5b4b1bd0c755099c20e5d50a8c9d46b9d7951488e26c6523253d958b2d363311bee483bdcd9c18f4954193a4e4326c8c2698ca724aa076da14a2d96d419a82dd19ba891bd938ca65ac2269424f94628a59657b91171d5065a505c9dd73ef7b41ab9d988bca104b1f4646b14cb116ba8bac6c75c9b5bba47a3952 [582,3469] [3456], decodeCompact 33 0x8b1705d9d26218e4c4ed9da087554f43dd0396ae4ba8ecad8a83d4d7b9738ab718306d9ca789d535ac48b632567be089ae716d24c7a9e66be91940d08cc8883ccdbc1abcaa2ba39f65a9ee7d1eca2dcc7b4ee5b97283a534c9507b5cf94da793b554ada38b54b5da3472e558a634826198b62f7c1185c57358e0e941ec9a9f67426f9b26e74d6d639f396cd0649a87ba6da36a78b4ee831cb931638c64c2a688548f37264f8a970545ed6ca345b146ad8f17c27a5b12fce8bb5c5a88cdf35b970a21aaa59cf83e11f45b232dcd74eb553a166c5af5ae7192df184277837097adb1eb1b7531793b5f1ade3138ed054130bb93263990a39b53de0c8b1b1a65d0a348d741f563e548c6525ce71cb60a6cad1a2a8f1b90b5319662eee74a0c24e2a8962eb22ab949b134e319adf47a92c9316a7ce787d9e7bba717a9b67aa274baca542149c1b283e2c8a9959a6b13b28e7418a5b14e82e6ed1df2ab1f18c94e8ce357c66e4452f69a1084f06ab26a594d84a63072df98523043a0fb5dd494c8b8ca0c91d6eabdd55b2563e270522537c0cfaccd494a90c29ea3ddf47acf58398c525cc4bb8c84e6a84a2d5ada6999eb984cc7b1d2425936c5db65aeba2e9452b557d96cab9906b6569661076db18329196653abd4b4162f3a5cf83e07849682ca2e925ab5352d5c52e9bb10642b18aaad3aa2a6c13223fec6e1f2a327632e274bd58736c864e118b1ab5560e63dd09510f95a559b9d1c3e0b72a49592706b8b292eb54394973e6cbbacaa2e8bac6af4a2085322c2de917528ccb54e529f573eac92d94b46876b1f18c96f64daf440905a9f64c1d58ae127bee339d3548dc59624dba5ab8bed655e34a56d2851cc6c9b06464b855285be4d851525c22f8c4f6ac24d74d1762d517457662db1b362e82969541907a58f6ca949a26eacdea528ae6d6b6bda885d18c9390f62dade5ad07c16675a7453631741f074d5464ad08252d0b9b85c5b284131659ce6c20e932a9b5a308c6715c5b4799d0646b069a476466da3a3663193b2e527aa146b99199a749c1d446a2a85e299b60eb40f35624891def3356b4ca0f54a4bb506e7bed253e86d462663df474eaa5bd722c66d9b674b20cf6c22c6d148ac511452d16ce4e8f4f28bd2ddc594651b47b5319dd2a75276796cc3cea98466a6218395d546ad345c99573a8e9222a432ec7c1cc6457567daf395e98418d92aeba55a99360c7b98b5c571b2253fba085562994aafbca7675a6d83f117c138abef64a5d69c27384eb94edea6b52d93d9074e378a12566c6d64ea74d21b516579894c83ad39b1b343eac5de456b68d8e2176c9554ad4a79eeeac66ca626de4a475c1f85c7d8bc1357222d654f0851f343f0353949855925d9f234e2f6ce11b45eb5be488d1143b60c75670835ce6ba237d5cdc554b6a5135b06c9b58a73d964b5747d918729cd9b9e7bb62c6b2b0ad6513b27d725d25324964a497cd515c5704b6ad551e7ac1083cd88737ae7a9305ddf3655d5d35e962a4b7a58a4c88dcb12e5e6706d1d27c8f3c420c6b5a9a1e493d20a26f0e7eb7b44a36905325b9b0ab9366de8f844b883d0b94a47b3b08c3a0f866527b24d7458a89a8e446af6352f849954d96f74a5582e6d91daa9f1939e1f1d426c62206836099ba9072a4e7454c5358e7cad9b5b047516f745ce6bdc9549aaa9290549db5db3094d909a76d3c9f0745ed8c5ee6bccfad98d79b128aa318554ee19ca8ba1191212745516d92cc92747ba518be6e4ae2e5c599448f562e4e746d082f956bab68d16e7c6ef61a44c4ab473d2db40e8cc54d59d2ff56b36da4c341905bdaf651edba50c8c96cc254a72a2e631b275e16842ae7a99c7257b9c6308250b751f785de85bd59752c87518c239f4b51ac72c506bd37b120eb4c2e845837be0b8374f845147318b3cd578cdfc9d9647bdcc84e0ea4e2f621aa59e277ae07e26506b1075bda7bc5aa84a118ad4f415908626a5b5aba5e12730ec73f337e1b76d14f82a508c22c7de2f5aced642104292f9d5934b4ab74ad27396d8c1af23a547b219844d934a8e3396983aafb3e3085ea5a311493288b3aea8b2907426e6e1158b1547a2a8622289a635535ae5ce8e6ece53a90c7c2546dd174bac28170f4d1b37458e43230d61ae83d6c6b67c62a9a936d65b54a7322b841f77c6137b66ba9ad15d5cd96310baeb1822367b9cb84a73141735d5c1312b0b362a65e0e4b6539ca6f440d2976347499174a34a3a5175670b99ad64a126362d5ba4b836aafc4acd4dec644cfa460952993a49b1535ec9ee55fbd4c73189bb9c31326b5450c5e532db66d4b9d2a3670a464b7d92f8b8ee5190b3ca2e7aded92eb46cc6fb3ca65cd698c29170cd36c8f4c478fa42d85ad529ae6f98ad17dd8b41a356ac8c64a0b5c1af64e2f6456b935e84b96ebcd2e3e2f593ed27452e6c70bb3a6d4224eaba2446e6e855647ba25a52c753e3394e528dd458219462a2f9ad547c1137a5947226c735ea699179da665cdc964969abe90ab9ed9bb7036eaa6c6726ca50869912d58c7320d73dec53e12aba667ba539e3899b668a9dab554af42e6e93a907b15182df2a2eabcba0e9ba0f7e9578ca6b7c250730896568f4957393ed4b716154637665166b6b37fe50b41b663d326bd8d55a53961ed6c393ba9f623e2a7a5aaa69e7649497da2a8de4da29c74b9cdd36727c0fa645067b931945f3636067bdd5ac9257d5cdb41ea6354dbaa56755284b633739af7420d74350960ea70a716c953c45b89551964e707462a63aad83d70662d66318e752875558c022f374e4e6caf48b5d57a94eccd564de6dcb20b8d2e9aadaca26ab8ba0ea29535bcb451eb1648f19ba727550e5c6c83c190d3c545acf1875f35d62892ad46e53842a537bdb0b42ad7c9d694d3a92a967b2098aaf1336a95aeae459e63ce876ba6b3352e951cb96dec745268aecb6b7136b510bc95284f70621d39a9f4ac590a5b728d1557364d3c5cc6b5eec11aa49f128b2b6b464e9cd6f7e253646768d93693f0b7590e92608a3dad8a8fb9ea4d63daf541b46b2c76aa0f94aa5846f764db2a2c8d73dee62a906c22c740f8c36177aa507c6523c9f275a50332b26a6ce3a972451c692628a3eac8310dbc590a2f2b8b5ceb3a8f5ae587433a3b0e39b62a7b2d2422088997585d952256e92aaea4deaac59382eec849ee4409a6a5665d9a86cdac4ba4fcdd34755b0ad9b56ba2d752740266e3d5d03994f9cd96b524c5b0e96add492e699d18f4c98fa46ae249ef6cdfa7a9ac356138c24b92d957c8af775889b5cf92e4fbc5257c69c949c9c4f0e4454d73259cbdae546cd3d10a7c653c5a934adedb4a4a8148d82b0efc532aae7484a2aaceb18e34fa66cf8d4c764533a29ef64daca3d8e6be2b72e885a70e7461574d2ea3253833338ce336aa76741c53e1ac6398d422b66aad244d76b2e498b9d254db16a1ae9b5af81dd18c1b18c52b89e4d8bea263d7662a549d5744c0f2da5f75a88e351524c1ecc41f1cbaed7ca53456668b9a775aaac390f55e964ce139b953ac9d1645543365182a387a514a516c8ba505d1c7662538ba7182e1665a8e52a75 [899,1096,1566,1917,2524,3130,3406] [1471])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked5 : words 5 = cells5 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells6 : ℕ × ℕ :=
  (decodeCompact 32 0xaba898b9b93c20771f32d34d3ae1cd8397292db499e8c949edad25474a30a598a9591774eb56418c81a50755ec9aa526a5f78b64d5b94d4aa24b4632439ae5be2eac5ce7ae8c5ca8d939ae5aaf383a6e5b5905560d9ce546460f8ea0e7cdae84e71346f05d21130e2e959b175cf46b9a48e1744ca337267184670743597beb2a3ef5b564c53fe98adeb625147cf158cdad951b2e62102c6554d167665d30b9c66468f6320a650d25424b5352c23587abe78758adcde3a3a9bc73db49b69863a177c2317d54d436154c6ec44230948e5345f64c252c56c7ab16995a866adee84a6d832118964c6c6087ce8a9b1ce759f37ad2f8ba866d1ed541f4cc9b1496cc7e9ae8567074e907c2eca3e4c69af6a4b0d8d84e9319254a7253d8f65dd36311c82a8eacde64535481e2f660545ab6f966907c9ec7b5d464dccc35c7a164965dd34ca6e6932fac6927c92ea460873e726cecd6366c8a9e36ae16acdf5b21527c1946b633a3d517c1556be2c4c931446325a6b4945979b5cf84d6da29f6b9e148d1d3ab15049e355cf537618794a0eb6db4cc9ea7b1317c9d1656516c5ea7ea9072e4c845657c8b46965294cf9929ab6b956bbe8e7cdb08a29397208549899ba7a8e5509aa91848ed6522f94a0e942326adebe41c8342297c28d7b24976a463d54e735785b97246a30869593d0ab75650861ee861d0bb2456d1f23e1538398b7ca936e8ed8adab629904ca5572e9462dce49a93725d7626b05ed6e5d20ac4dcf8ca6c83a326d1aa82cced455b2bed45c1b25cd945ae4f526737b2ab6aacdb2a766c9d17650fa35eb7a22a9b4eaa3f2c64d10d2559a59b78a630b3a9754e6a4c5685aa39c971174d086d64c545175b6f36b54f73dcc6c9d8dbdb594248a3171bae2a3c14cc3e127bd30b4191a2d7053d509d0b193d917baa993e14a26595ae73915ab7bad08416f7334e8ea10956768192e57e744a92ca498f63230bc62e8a1365aff4469736cb2e585cf7b58d39dc499e51a225492b523bd9169ed41bb167aa94742f46adef63c7c7be18dc6525b1ca7356ba31906ba57ac9f2835d11d1b78cacc74dcfa19699310f7ad518d9b0aadce842d55a2327222e8e5ee6ce30acd6732ad38d96a9b5936c211839ec745929467a96c5a9b30e7525155f0765627726d172a8742d3493573739ad83593c464e4c28e85db29adf585a73c3ab3955f153f2f23c679b24d999d07330a7330e93a1183e50ac18a24f701b9f2ac5ce84b7262cf25c1b07356a249514ca968ba6685a0e842b16464f9d24fa3df082dd58b1ad7b291a4229a3bce950ae9ba2e79df8ac68f96d3059a52741ee9329155a2d6b6f02ba6c7c15d615ef6c6496b5b4822b48ce15a42523bdcc6d94a745aa76127731edabaa74d3574bdd5b316bda96883ef5a36b18656e72d2891a527d252ba573ad5b08c232a55f975a70837d63ba2e6c5f85256c7a311c692fa5d6c4a90b7ce72243109b968846709d5559c32eaa9eb4c211bc3106599dc0a0bbd0f573a6f925977d6ce83576a41b04b1d49ad49935d465ab3fb9f0d25b0a59cf6d98a72d927da70a3db23ae71746acad18fac60c73a025b5b1552517cdf18c6106f9d02bdebf2934ad96bbb5d1ea8ec7bdaf4d257b46af53e6955535961cc7d1938e1914262c8c1104c1b7cd97161e4cb5a0c2e6b66c26d5c24d64592751af8da067de2d94dce540f2acdd35d9f5a26585d18c835f164950a31ca7a98fb39ac9df112c55db2b32a39b473e938bd75529f35498dbdd928d511756099464c8395676d4d626b8931b2c3fb48b569be12e96540d31ed8bd13536977ba2c5d2d062a0bc3593b3230b25b29bb8d6a51380e2a9bd498b68a7cde99e9ca649d196d61b42994ba30a3b5074135a49cf94acf94e737a62da4a97a9de82bbc7c11ac7da5bcba7b72dbd6430449a71ab2777b98d52eeb5df122d668bba4f4a2509c60d73634ac99584d9254e14aa4b0f0a8e9b19383a0e93eccab5ec641f16b1918496d8ce2e9362cb1f0aab5f57aed564aee65a8eb15d0aab6a94a2c82de7daf368ce759ba529b6f8a36353ddd092573a3dfd531b46c9f02b24c1c72ec364f55db07524caa1709cd707b9d46428fabad18dd93735d291a348c5b4635cd49e84d924a8c6916be4d9423095a67840f08569547992531ae752afdbdb3725b7b4174631ef7b22aac1af731b02a1509c08f9d5ce7b58d89e713b34ea6269b6e73739f69c52e93234b36ab846176b20b753295c1e9b9e30d1f107530f6ba5084ed6ad54e97f105be4f556174c6eba5ed362df3641918ca07561ce722f36ba8c33d50a428c839d5c5209a4969551b09bdae4bad56b90fcb50e2cead739e983dc893572a5a8c6520d6c96965289732128ca0d566507150b5b20f9be12535a9c496a749ed9adb049e2e662497bdd3d45b443a0a6c5aca56efb3997642b18d6765d2123c9e974a8fbc3125d26ebc1d6a4e645b5f4acea88320da9e6f946ccadd10859d0722538d6143db6953d8f9230b82f8bdba0c942b786a0f6a6705a637b51d2b21d2661c98e8b2ade896c292aae073ea788618c4cdd07330b445128c6519cb498c5b398d7164db4742468c5ac6ae1ba496c736ac53230469cc6c56a56631961ec955cfbd59a25738aa4f0867268ae24bd9b49c78c6aa735a9b384890c28ed2c612a25189d2ea53e8b83970dbccbacee72491a54a128ea2d53a6fa612dc1dd0738f19360e955f2720d744631a55c6ac0cf9c989a31ae6617395ad65c12fad2ae6cd9393e099356d8422f9adf2bc9ecc42727a06f6526e945f05bb4f731917adcc7ddaf741f4ade734d2537c5938ed8a532f5752ac8bdab9ad648be9462e0c951eb743ce861f151ae8856ed2264d8c59d8ce0f6bcaf966ada078c451509ba6fad85175230ec2907a5b1645d468e4a8c98e85210a4e8c911f88ce8f5521664d088460f6410b8564c9d2b6aa1cf8c5d343ab17ce386b2b17c64f73a296b2d3bc1eaaa6728457164db68da8884ad4a0ef4bce336520cb428c960f67a26c7363194d6ea35f47c4d06cd925c1eccc232be5349d57642f128d1a8b3e353ab7499ced73db8aa28f4b5946e31156297abeea6b9d0b3df29c9f0ad8af92a5ca3ab9f35af6c5509964d83a16791b853f176c5ab926746ad5974d6fbb5f16cd6c7b98f6c9cbb49cf5d1b3a31ea4558c4222e3c69264d916fdce9d69086d27e562e4ca703a133b3a2d6d5b35d1af92d619c1e73d5d37ced3c45e5a2d2a0d0b16bd2b93e3143e097c5cc5474d9d0778ddb083e2d89d718456ac9c503cdef6bdef8712ab4e1a64dccb322a94692729cf64e928b5327c65394cd334f146d28f4eaaa812b6659ee975874d296a3a6a7d9f293ef2639338b9b3dceeaae55063ee95ba508b2337395283e0f7d9cc92a4dbc16db1d0e7364d5ca526cdee8ce528515184611aa57683cb1536687cdf25a26e5c9657d26e3aeb089a155ad92b428c339b06b9f49ca913ddf1a54a9b49f47356a8c9f874dcfb9e53a38f0cc0ed655f184a096ca1453575a427264b0d77f4f53f74b47158321389af652a567bd706a1cf6b2d2822b36e5aeb5550539ecb4699b2930ad87756d767c9e89b279 [403,424,1842,3843] [1506,1634,2331], decodeCompact 32 0x6bf50b51497c2ea425d37b9afb35d56516a649b16962ebbd6f5b2af249d56b5cc6c628741d54ba9ccab6fbb6906ba8b82a499c16d6c12cacf46a3ce78ba2f63ab75bd599ea4b3d6747ba496aa38752344bccb83cee059b0642ae3b2ee6ae0aaa9126ce0c51a9275253931e9599d7c227882cc6bc2ab7ad06cf2735e9ea6b54d3c9d73c1cdaa5b3b47374bdd24d1f0635917b96e7d972541918c1ed5b94c959114b6f6bc2527b27584e1161e978fdef83573a3e10b48ae4994e8c63fa35d1641b2759d664cade59897c1ea5a2686ab136ce2e5aa8d242907320e6656b3e2b97b94d63f4d865c9aba134d9ed8a6305be535ae7aa11ea95e288d37484cb26463181deaa3d8a4ba8da3b107bad1a2ecc653e67a994c3d6a9c9f173411771af43d3254229ac9c89c9cb7c4737d273331ec945d271a916eaf5a3d6eb364d3436b4422c43e2d899d1aa23373990942d3cb9b35f52f7bd135de3893a2d84275cca8c74e493ddca69a168c1f27c969a2e9b434cb55dac6d1908b612e51d15286f6554d80bce8b627b46527320764e11a2f0e59ed17be3949e12a2a35ece4d7b1b06c9f05428e8bb0c641d25352ea294b849eb50e8d835cea3d4acc5b13b22b7422e829b7951d36414cc2a927da188b55ea416e731afbb5579399b9d9d29af29a19ae6524b7b5d277a519cdfabb64d5bd96a4997829ae5d109626b5bc14f4b1536d24e732d24b6ef9499575e6cddd86eca4a6d5d0b361e94af49d5e14e8ced41b205ed36a6554c9c9b3c738c92b92109d3d6eac23184f4c74231ab9efb51c98d2b39365193cec59d919c6398da29ad5f9a46144e62b552b98da039660649652646384c2f27daca732303a9d159eafa55738e5ce6c528642ea8d211acb0e6c5534cf1263352a41dd63f745a6b2839308b624a3dd1a466d49256aa23454f4d8bd8d6c68d8520cbc94a9c91095910361d382e094266b759d1949ed833128c2918aecfabdce7caed726529ae2d7d2b09b10cbe1cc8be9372ee49b5c96db5083ceb8d9ce535ed742487492c94e8b8da96352952c9ea7be35041d3acdf5495ed7d1905c5f18c8b4a9e2b6b70c6b6b8a50d0645cf6a2a76c5cb7d58e8b67a2bd93b310965f16a41eba42777fa4c8bce69b2ab74d6a94289644706c9eb8cdaf9536b5cd0d9b212521a97d1f4aaad082d54c428c7458b53a94855f06c2cf739894b9b0ade53742317df139bef48ce0fa3f728bd707ba32d5990545b08b5b05b1afab9f17b6cf62d434c1d16c1caac9da8b1eab1db9c31cdb4df1971d5736d5891169213172aef7c9f17d1ae699f25a9f37d5f27cd497d26a83217342937c28e4ba6c735cd656b1836334330fb530af49ecabd6f7cf89b269b44252ac6885b2f6bc6134ad917127195e978ca7389df18468e8c5f6ac553441897b18345278548f845e4bbf20b42f366bb0c9c60c5c6abe2e173c2af5b9947a98e941ec929ee835aea51748a7c78396d7dacca51b37ce19bb6898c1293bed29524e7b2737dad8732735068dad2187ba0ca4df87b6ae74d337b336861736cd9475ab97af90746b68523774e763512a7b12b6ceb38bdcf7c60d8b9a793dd48a554a39509320a638c7bc64e9cdf17e22f7a64ca21544ba328a0b08c5caab2396aa18b5da2b62337518f6ceb5b363079e2eb41cb65629a35b27da114b586dbaea3d932a4d2d91ab05b294d23329330ebc15190e13c416b5396d7b62f93ddb8be15a31b2c41eb72a4c8c22bac5913530e841ed5a1d464690334d5995ae9b2b25b94e7324c631b08ca2b6ca558a5ae7a1cd52e4abde8f77a34426169c1d29e215a60ada356a8b556bfcd14c2b6d46677d2b2c396dcc2303c4ce4cb579e21454acfb2ad07b0c67bccc66e3285a097ca6bc3a1472abba122a849b5aae359ca0853e32d698e6458ca51306a0cb7c60ead2306d5d5896b35599841d3662969b3231850f3d2aada56269d6106d5ca54e8a7a5ab6b27462a50bb270ab20ebc0cd6c2753c16f95a495c5caac9b2ad20f8c56e5a9cc8c6e76694c4c0ea7514e1c20fb30f393af07b5f18b6d27b9d4bd9918b46b762393616d436103ab139a174941ef7bdd772ecaad9d3db24e1edd27baf1bba8b8a0ead360cba66e739cd8c5f36cdb27462a652976beb072d109cdeca292912d8b9430fa4d89bc9f8b6371521af7b9e8be74e75a705317344eac950adc51f883dd18d1b075a139621b2f2b08b21bc3e11922958cdcf9cb3a8c27331dcd8099f83954a411134def8bc8d72df26b2e91a0d172eb285ecda29d6245ec9d5ce9c1f0b45ad7ae12ca5ae8ae6d621f4735d8c395395229a474b445f4aad75ac58c2d9c9675d3bce686dd9084d16cbf15acd1073d32c3667365119519692ed62e124539ce7becf6360e8a68ecc63a92a09b620d8312c545b1b469144dae6be8d7b9ef839d39ded2b53884d930b3a12841719a9cf54e4d6be439bab472a4eac1357d1f2822f4ab1ca92d2cac9e9961ab5aeb5acf30a462e634e9c1e109e1775ba4f5de2d935d04ad74559ef8b267abb4629a374be32963146d291a35537ae6661df48aa519ca302da3564da5b022c6de2c6d2a65b52b5ae8d7beae93aa865d8ea620d856077590b5c6f394f53a4d526464b82dd682eea3a98b63337bcb316a9107c9e982e4f6caaa6420d9c48cb462cad9af6e217ae2518665d65e748b5efba34fa36336bd6a8c629c3a08daa336b26f7c0cf7be0f3b6706d26c7cdf38c7af83ec83498c63a187c1cd49ed254e712ddd554b09bb17383dad93d8d94a52451503356e695e89ca15799d0621536ba32a3a5485a5381d37d5512524ae3a25242a16cca8fac993ab9af822ef9ee2b73e55c36edbba0c5ba137b952568f6854cd4d20a755d6826ca860d4a66355227023df48611242e345396c9eaf68d988cc21466a279464884ed2d16a5659587432a44d957b5cd49a568d2487ae778bcac6a6d58c22cba5d44220891ea984dca7ae13f3e88b3ec6726ee75e89566bd8bd90c51af6a6517a20a7aa3774fd38c627a2a935b5d483191cca224c5b263e878a1d3da1f18ded22c1707b1b29d5aeb20d34d24e922ea94a6c2c91284978eb5da5deb47add293df05656e8569483d8f9c2ae3226e7c311746889359266674732ab9324fdd5549bddb8512674194956ab6c213a4deb8c2f1ab31b7d992b3298dba37751f17b2f6ca8d24ba72db4e79d9165c5f69b4ce9c25973e0faa20b64dd75cb14632cb3e56a5aee9c966d6c5fa642b27418aa2b09acd2d7c2135c90b84e877b9f77ae1e2edce45093859ad7bab5a31b271a69b45509c12f9c5eda0a91abe53621118d12b3d735261ab45ecfbc597b4992a2e31bbed45b1aea4527d5b0cbc16f2cd91641524d7759c5b1531503b2969bab46b98e8c24fa2df684daa6b1b5a2774ab234b72b55cd907e1ee94a706a5bc3e74e7413b4bdaf936525364eb45d9a0e6c641b0756ed7c9d29bce8dc1b1745c243e6a74591746b35b6b5b65d2a41ac63db464a753210e9a6166c3118c5d4bc9d27460d531d2635b393a1883e2e7b5c99c5b08a2b144a8c63d467bee9b1d17f462d72d69bcb489b054a22536ca485492a7ae4f3d530b3eca757ada4e72 [1170,2224,2891,3489] [665,3360,3796])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked6 : words 6 = cells6 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells7 : ℕ × ℕ :=
  (decodeCompact 33 0xa5a64b50d3832098d12d4d2ac959ad325ab95211448b69b5eba594e5e1b0618afb3151949ae7df4a6b98b72d093b5d26b5d8ad5b1e3dd09bc632b4cb7be0a7a5f0825ada316c8320d851453ae8d438c95c18e6aed362cc784d0f6c60664988b21f62ca8998e4f5b1db626967b52e53d535620e622e87aa6fa24ed785cd9226642a138fce763a4d420ed73e466464d6394e338a59e3b046bae1414a9c105552af799ce538d195270649d7b9d906b615634caba9af24e4b852349c2ad83d4893a075315464e28b56289c48c9b9cbeb7531ba0f6d4b0c35ec8c4f11a24e54a466cdf46b62b4bd2f756915ca466466b5357553230651ce5b1287b0345ca2f53577745e64bd93338c85a565a25ca85150b51297390d4ccf8abacf7c5727b9797a9727c5e25352da3a4dad5cd7c8afc1a8885a6b6da6c8216f63d3671347bba8e6baecbb2ed182117a5433bdd33c26f69516636b249970896509c612a45aa6cb4e8a91a58eee8362c82da39adb16bd270b5339a6d69bab3844e589e4b8b916431cd355923d90a563cd9b510695af7c62c7c10f6c9126318e69eab835697e9556514a4c652e8db07ce354b26d809536ada853cc695189a2db08a9abb75ad53c67e510573e4e5412c71dcd645d0751f17a4cc559b0149a9aad6c1a107432fb652c659d19341d06e67329208565ac6c5ae35627924b2a3230ab9b2909b2a45d8546c681cef955ab541d23cdc7418ce651b7929d55b5b5a4b0e8ea116ca75b314a8bd6b7c4c82d1eb726ad13973339d0a29aea2d87941e76bd904c92fb9dae62575a574e1caec81d2d9298964cf0445ab3cccd8c1aea3da75a98a556737b1af2b5d631c7092d1434a8c72cf051e516323089d5189272636503c651a3ec5bb61129d6c5b9e95e18e5598db2d9343610aa9acf254f441d78b62874231959cfabf0b635ea5d246726956c28c796eba3292b41d2811ada1508742b7541f243a077596c5a88f394a98a49323e8e8b66e2ea088b9567bdb093cd0619d32aeb045d4f4b9d3639cc841328a249a524f79293a4d51855524b9d650a328b5f1542f213e559a330a0d89535d59c61d9a2ab6c96c9adef8b8e85ad91aa246435d535947431ee5b56a2c69d9c5d2622692510b8b64ba1dcc7c52a1b1b174d8b836548ca37659fb4a1e78d26f89ccc23949645ca856ab348b44422f8bd8c5be6ba202e4525e53a4e6b27564d4a635ea73d0d739b27b9ae53df09aa09ac176caa0b82e298b8d4422897a1edbb2359a94b6de0893d2a92e70651d69a2286e6108b2e643e7284aa97c88fac97173db87c1322add45b46e7322e2d1b889e656c9706488b7dd8772dad438125ce53525a7aca67b25146e16eb26cb6451193dc784e076768f74e998520c929c264170abecb4b2e63bd8d5a228446d27b2477dcf68d8b2b51ebd356d8bf0e9bd085a1ceab5f07c9718be0ea45339ba264aed33ade17420c8c1eb4e1bb819ca5b5f1ab1ac2c20c6b62f835adb32133a5f49a5ab62ec98a2b1638ec94e4e8b170a11d34ab65459a95d971a4d30245d46ae0772e4c925971ad6e6cd167562c79df13c10f460f1a4cbc9b5af1ce16aa9108ba336aa4e5c1b871ad85c1c50a249542545b1d34cd1062e739325353e66a4db39c652529eca5aaa63e526b5c75a509b2db58aded6d5c97bce862af1bb69229dc65aa49d4c8d839d12af328ba0b542ab84aced41cd4b9ab5b6959d5ab83ec9ac95095272898e9756269d9915c2ad5a32b8b2f56463581ea53b98c62a715097744df3ac18d6a9c68cd0c3552a43a7082e2a9bb0f8be5e53d4d52df05c1ca73e908b130652863c9cb349cd2364f5a959aafaab1dd58adaa9b1b261db1636309c25134117ca5cec36097ba1493d7169e66ca30f7b4eb1ce123c8f553a1a9b4ee94dca6120d945f1cb94b94911921515d66c83a4e84a6cc59e7a419151ab9632256a7a995598554cb4b5658cdac93ecc646f09c227928f1aae0a51d5792e134a98fa293363a0d8b90a8c5c4b0e908ae8d428e672a499be6b9360f7beaa81e588d4f055233395d8632726b9ce75d4e7b283924ee8358b8b63384a13ada4dc4534439b57c1503aa8c6dd8cb26f0831738adb6aa2095a08c8b6d1739aa5a5e9928b55daa4a4d6a95a10b2d499b24f545e742e126bd8d8c5f434d31848e94ce8f621b67b4903b5f64caec64dc9920d1a2aaa73ecb2d50851a974d4ef6d0c8742976b8f275a8ba268ca51f373cce4b9e9321319a5ee544ab9486a89daf7be0a8aa2d92575a3daf829d09ce6b6ea92aa1868b4b259dce32a4b851d17d144b559275a6c526d06ba2c2d1477c5337d24ba320d4a62f7d5d19bb6d4ad1081e296c9907d9777adce92a2c731cd559f68558993a4d5a5f09314b8558b7c20c7be2d6c98e95e089466f4e22d8a9c93a65281d6b745ac7d972a31f0541d1896a8a462f7aa077bcf251d6a426b1ac22744db09d931761eb640295d2306c1ee5c62f4a5129d1506ce91851528c54d5ad9591dd18d0a49adab926cea2d2e745f35a90b5b94a9be2a7425772a1184d367ad33a3db25e98c5426a78e537ad066b5aa8c0e64b1a6dc97289ccb5ce2d635cd3c17b7b90d736c862a6a93964ddd8e88cf26d9841def1a36174b94554595e5e6abb14a4d0f47266e8bd8f54dee8416944e2c739e953e0bab1ad73e0ebc9e7859a46b63354a08a25348aab4731e24ae16793329590e62db3950bcc39b293631499efa260e3aa6b858ed94bb38b8ae73a759d12962e103ae0b9496f53cd2a3e185ae289b52a7392e72a0f7a10fc49f49c5725a2926b649ab8295c150929ae59da18d9c4ab27034cf18a6156b4b263e2d925f67394a5a1ad4b98cc55cc41df57b9449264ca2e107d60cb352b9516eadd2d6296c85a8d7d90e8d98d4b5cc935f16a14e849ad6a14e8c0ee335917aa71632585b5768660d32135aab319352eac2adec9b15d10cab2f05bd536b2cfa4d71309807c309bae3772ed18e5336d35b58610752b4a45d3915547c5ccb2dd374da6b5a6d54a06445a57b28c6bcf15c5148523551e51bb24f5b647a364f1258c721af54612eb5d0b2a6fc39db7ce6b6c252c5eb06c990a226b6366d9410b8aeeb931f7530ce4bf2ea360f8166b7c52e93d737b9a99b20f7ca4f135c8559ce6a24fb366d5c96a8b9b071dad84dcc426456ae784b0b5825cd81d349b9b27bdb0d3d0d6a4ee8adcca416e7b5eb9528f536bf7dd926a90b73d89c269123deb71a049b970b2e5374709bc24b96610495ec9ad8b716ad4ade773d12a263183aef7d1ac741095370f546b45ddcba2ab251d4e82d88b5e853426d52c8db45e97d164c595143d1194551535ae7c888bb22c72d3a9ba4574caf74211c3a4e9a9236b98b64d8362e8c89a918b96d80e129c18b61eaf742f74ca318e26b751527420cb30e33529172e676c92f4a02d93e509d9ef5a6e58db276274d74e5b61a8983990944d3862d1324eb7b5afc3dbb8454c54106749cc4d22a4194c7ce528a9ae761aa945ae638d573de5929b58b18dab22c8d1b4466936b92f745b9bba6c649909e58bb456c7c5cc6e14c7418b7454c729319a12e9c1565b6327cc8c3bda53c45182da259e88 [712,905] [739,2526,2860,3051,3857], decodeCompact 33 0xb5094246d28aa946d1d6ab9cb7a9af9b96f9b9aeb224683e926392b9a5d281ab76d2637a1ad935ed5bd2c74656832558461589d746d1d6ac859c25c4551cc6c634945b044d5668de9539e66322f54566822ef6ed537e58669a829a931c32145accd729316cdebb48cf8bd6c5a54ea25b25a66e9ead7839073c9f653e126bd2e3e24d8398964273541759a9ed6dc899a3065656f62211bb5e462669869889c614aa5395ddc78a66d8b5b48c109b37146970d7b90a74ab46e56a6424692ecf41e3181cf1731aa5466f3b1ad4b630649d343a30b49cf8b66fa8e8c5615261df03b20a7428f82951ab90c7a8ec719b0531eda4d15bc592750f67c60a641ac601938c255736287b0ae8ba31bc4f28352c9412843a3361dc4a2a5263592658d38ce766b4e3a269133a1042a0f7462e4a9e592b068e1a9aaa108210aac16b729ed63126928ab836d16428d521737d1358c86fc39a76c9e9429c06b0a6646313c98b6ae2d3c9f95aa1235692c4224449f09bdf2554927594f5428eaaac685def4aa4d6c1d65a9ef3420d7d1a57356e7598c8454a635d44ba2f898d65ca0e8b2d19219283d1463a345d1c8aadd093d2b7df485b0f33ba50ad2aa439ea8550feb28fbdf699b2338a3136a9d23594e7d2a76b5cf8392f5b8c974550a3a11aba1662964bd2696a5af5cdeb9c5516b22e449eb8462f4ad13641cf7c92384ec68ca698baa7b9f0a5a26f4c9518216f941524c1a8856f26556f9c1a7392d17353065208935cc5b64e829913b6b0a358c946143cdce625b29a4f35a9e8b3daf322ec6ba46749a64bd868be87bb4f18d5716cb543da47722e8559abac1895314c8aa11354cd62abb64a308994f51eae9527573dcf9a66c825a9c4d4f94c934494b231ac63d686316e6a66d6a9aa7c19585a0f951905360eaca1151d736516d7c1cf5c891bc7cb72566a4d4d8b9ca9318ae3d8a8d0b05c18e91109826f7ade108c5925c2535ed16595d0959ef4a20c755d0995b55be12a1e7a6433351e75c4a107392f4324e5c98b4350a4e5b07b1708b990226b2bba477acec649926ae8d1c9d08ddcc2c949a39ef8a9b37411372cb952ca93d78a8e71954614ba12895a8aa3dec5cb741458c2496b5293154615aad75842cb24f525a6af9bdc6c2db53cc8d6a18f64b295c60b829ed4ba5454d92936686c1569c62f7be315c94f635177ce857b111cd4c5761d2cb20b74cea96d6c73db3621ce8c62b58cd294293339cd825b084eec145d7b96a9648a72d98a63d117ca0940d898ca29da2f3d3dd25220d7c19c929ea3b653838b0621d79168e516746c18b6b912cb9914e6582b5b38b6ac831cda3a0b727cf71dc99b98b8ce2d9d683639c4525b372e8849e734aaf34e2308c8ef5b98d5a0c95a6147c5ea554f693a2e8c4f7ad2099cde7799c76b5938466b918f57d5ef89a966a1124c1f07ce2a7c5b08a5ad2a54d3560a8b62a634af881f664565a52314b1b57b48d735d07552925af55c58e72dad5ea029482f74e057c2f37aad58363444daaeb10f73d739490d6456a9214d9b278b1ecc52dce430ac861158bd8e43db132ecbd422f643714b9716b6538368e5a98bba62b83d297adee43f5082a0f532d37b98e6b1b27a1cd7b9c9725c96c975541af4ae0aaa8cb83cc4856f2b5a3b8b1263c62a7b94c5b5ee94a279b1577d1f45bd4c6a1ef241ed44234bcd48656ad7b99282931bbe358c5917491373a0b5b64a4b608bc917731ae540d25d1d3ac6a8a5d2673ce9755ee821b3ab5b09d1717ddcf4b0e85adcf8da24b22af8be881a2ea645654422d219874c16ba35d06c9cc5ad938c9f6b4dc555208956d133e188c6529a66c6c1ce7a714624cd3462b9b5eb8c5d5429b563a74a218bcbd926368d5452dbbf0a7c9a84e92f939689b0cc421aa32e71a494a9266f6354f8b5e97b9cd8c92b56af333ab1bc0ae9456cbd62d846506b0d156969a35336d22db4945a45c6a0d477be2d93a2d59e2c6a1b2842c58c1b0732f18229191e14a45d1947f2531346ba50957ee3bdeb85535901ed5ba2d8d5aa639c4739cc5b1d191df04b92e5368e6c894549eb8c5531a2d282e0973677636a98198ca36344361280a4e4354f63c0aaea2a7c986945f225a2b519d05bde8ba8b362f35649924d6884b90ea1e4d742d14450f0d9ed5b46c9e1a59a8d379a0d9b913bb6ce43a4f3bd6582dce259cd6396a9bf54818da94db18b9ad7b66183a92812ed6ce2f63d6fdedf363d2d7962d93ed95d2523c6ad4d0f365d727b2aa9c6b0ac6eb42e518c4cf6cc4b842893a6d28568e5c5d46c10d336a76c9d1441eb92d51792ce7cdad4bf0a818f3835e58ae6f4a2697b62e5d60b826ea749512c6135b58d746ea549378dd9572a8b5bdec43d8fa3b506d228a4dce7d08a7256e5ca902d14753e198ba519beb26c5ada290e63d107bd92d4a4d6dceb79ed399e2c760ee8498c2c98ec866b33d6d3b1938d9139a9fe72d93b960e55b11bc1aa71592a024e7b6cf849d6945afa3cd484d90952747a1717c58d8d58a89c8c7516d646314adef9b1ee7be0a335f5863f28b96fb2e8543de7adeb073230641cfaa50bade0a7314b632f36f6ec7b1d763e515d1d58c6b01564e838cda3d6eaedad4b2713217352eab6260d62c915b4737d15593d6fc91cca149199ace529cd32e356bd99abe0f939716c94eacdc6819314496c9c2a793d2cb3d6e9aa2d2b9cc721edd4ac2a3a0c99d559cd2eb36267bdec9453a9ba2d5b9b07328c62a244196c8c93dc38f173e687398e74a0b84a6f832318bdaf531f26cdb06ed0cb25728cd897948d53a8cc498e7baec7ad1aa28ed55d74a5c556a92c5c552547127b1d8445f47b969815728be8a7d68da61e7da56d44dac7ca488e1ef65192b367582e0db3968825aaac650aa8ec6dd713324f85651761d9ac18c7c5ef7da0c74e11852f683d6e4ad7153cad81a53813101c2c8735ea9c19a71a3173a125adef849ae1a6e98b20e425a872cf25ba2c63a284c6ae7394f8420471273a4213429745556f8a8ee7c60c955728b16d62cd1a444c93e0872a46ac77073c8c97207bb14c7a6206a4d5a512ab48f1851d2829497b26b8c12c2c15481234a554a929ea6560fae1bb44d09642d4448b2821c973ef65370862b55c452fa34307316a8266b6ea8f8bdd989a39a4a4c834e87d68d3ba69a556e731a863a0b726d359d93745ae6c18cbd21b1a5c574e4e641c933296635d6a09cf7c2ea8b10e9aee97d4aaa9b0b6c2296a9d0645878d22b53f0c935249d1d0845b381a366665384237ac638446a86a9b19b0f47b64b851333c22c721ab445c58aded84195531f2534ee4c9ec741942ad936d2ce7b58e74305a98b191e4e9b992a6e0d54a337418889a4b8a2305c20c4be0ea4d714bb1a52994a4d0d88eb0449704c92763dea6ac5245110445f27498a8a1b69d635a0a1462e7c829755b99583e8f53da68ba4c6ab0aac98e52e1a92dcc83504425aa5cd720d2957ad4bb326dac9705ba4c8468fb1a5076689921106ad4a43ec78aed08454d7492b63970995eb942499b18f5b1337aa0d4bd8cb5588c9df6c42f46b517c56065362d7aecc6b63399d0f430f78d2f2459d5 [] [552,1189,1280,1789,1938,2355])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked7 : words 7 = cells7 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells8 : ℕ × ℕ :=
  (decodeCompact 31 0x9edabbbd8882e0a5ba5283a738bf866da53831309c5503ddc8641d38c235745719c94c87e907e27233595d66b0a26539cdb39a1f0aa2566c6714c22b7be99521685cf7633db35d18963cee6c2535c31782eb59e1f56b31b623a8738ad735e24d627b4a163a9ac6a13a6c26dcbaf76bdb27e301441e7b48cd920fa42f0c5e75453d51b22727beec1d55486ed149ab6d1d097c66d5ae5322e745568f3c0ef9c9f19adb26365096e4e7456944d23921da8b95193348dbe337d1aaabf4a65e6e93a6e7022fb2ea774a87a1a6aab87182a178a1d09d2b54d999855f45424f7d67174f4f345a796d339bd6e8598bb1314720af726ed652cc74e2a649b153d2e8be671530ea4e325cf1394689d51a861a8b9c66f9c634429568264b541b1653eb9b9cb4be1893152ab53a82ee7532545a98a7cdd77dd0b9c6c9841cceb62e5dab37366f4cd4c551ce9adf04dd4e86e495e66f83ecb8bdef2c68f9c58f534f0a4a30bb6979c2296e92bbba398d5b17c1f4e3950942319533195a36ccd933aa0341eb381aae92591bb5c74c179439d46bed44362b53d4e63159a1a2b72d2dbb972ccd33aaa6fbda927e5f1539b69d1eb9ca109de126495743d4b7b25574a52ca58c669aa5e596ac99056317836d17c1d58ad9232cd49674e538aac28e73d22e9e68e8af1572deeb59917c6c8831967b2937dda8b4615ac356a45526e22fc3dd3939ad4434e8be0d9bd8c6de4fab68b8d186742688be0cd215195a329a24c7d4d074d0ead670b360cbc630dc65940e0d3d537566304d1b46a4f2ca5304be306d513e59aea3d7443e99c45f149f25842f464e4f651f0b36148c6d67c94d9d9125de4a7be76b613194156b22b2b5617751d5baa7389d6da38e9a4a505cd12a29ce889d35caa59d669a31ef73e4facb8b8461d9b705931945c24f8322d6ca2e9a930bc24d7c5cfab6a99ea76761266c1cda16ccae5115c5125d18e5d6b46b492861aa9be0f8b26e4a255533287ad6e8a5af932897c92984a909424eab949f4e1085f34ad2497c2365da89848ad9ae0d949d382a2e7b8b07c392825389be526ca106d6ae9ad9232192bb14fbb2b593eb03ead095594242565bea45f1b57c2b2ace6f438efd2d8db2e2bc5d915b991b41329cded9ca2d7421077274a11afb5ef09aa71635186a170926aaa2d8dbc5b19429646e2f6418b756058bdf2a31557a9975ddf16b5ce6ca4e409f45aeab7d9b2ac25194e546e1d2859d4959f4c353694def8d6d83c66fb456f762177aa4d5ce34abeb96e1ce9617194a76922708c1f5858d0e2e8dcb5b1459cf395f19cd9c7b6108c8f28c1f46c569aded99d1ad8c6937bd547962c7be74b30966226c6bb522c5ef841b66cd2a6c73175212a36446adf0dcf069a96aaba4c8c5d0a3e545517564373b4a0f59d92b312f4ab0c6a690642617d2468cb725d62a63dcfd4e2f4aa596a9d25e2ccaedaa755d288969dd55b81e52731a6aa0e7aa5af6ba2aa3190a2a4bad5f55a6d18de74649d54b989a314e72932b2d4e8ae1384e548addc94a156b6547ae2e8320f94a736be8e4a1f593ecf65d1399eb06b1cf7396d3412c7b2cd9c1d283a70b6ccdad1e49bd098c0eea3e74861d1736539d6b675cf4532ecade8f7b1f162cd0bce9bab912af60874a118d987d42f2a9f4662e79ac32ab5dd0aadb82d5718ced05becea393953e739a2aec550f9322993d8f8a5d08de907f598a2e4f901b56d16d6297a82a897477a96218b516cd36d06d1d65b9afacdad8bebdd3a92460f5629956e2f592ed39129a9b1f6abe4b8b10d131ceb357683651c3e104c2e965ecf44a149454f6298ce26501456c85eb88cded89a317468f7da0e6ba306d6ef3bb2d735d49ba3075153956b58c1255447b6a2fc932739512b8514cacdf173911bb30a84590cd94a8c1ce7397273dcb972d4a31b02bef05d191bba8f9c551bc53085dec75d8b8b1b2839ac4ab108de14445317ba136b3349455354549731b5ccdb48e22f5cff4bfd94bc232635d35a12b4aa37735b2636316cd47449d754b6d962b75c2317ce746ca0e9a291bb28e8c668c11705ba339ba43925dc74986bb2b25221851e095b71f8ca0fab9146c2b09de2fa35af7b5f0721507d68c53aaad374ea5217a277194c8da4e946da34b560c53e29a36f055a0b5be54a5207866b2732332b22c8ce44a42788ca17445f59b1b1641c98ba6f6a9d13bad05c6ce53db65af2d7da6bb6d488bd4e74e946aa0c6caa6549f18be2b85ef2a31593d6314a9b17ca2a5ca72ca9b63dcb3532718cdf27bd9269512c3da9daafa545605da3264290649ec942308d32b7f95443a2dcd974b418b3464593872b53b38da0aa45b2459493c9adb4e4f4b24a779507c58aac62798d777ad8e958ef94d49ace54b4e6c845d054f4ca2dee4551374d95b31f3a4e30bb4d26d5b04f5eca41d6916927d6ebdcdb185aa5b1d939a2d86ca4e74d108db2d859737414d7418ccd540b1a0e921f67b653796cc8519283e10721ee759f58349074ad372311c36cd7951d8aeed4452d71e75af6da5ad527b58a35ecd53a0fcd24d85a6e8d26d7c62e8460c645ac669586c232a392c6d1f96be0f73eb87366c831bb626aebbda96162e8624e926c95c64eda5d295b49ba58e4be32a353855a56349fb82e7c7de0f9c62f851d625a85654edacdb35d12682e2c746b073a8ea0173baf365ae7285a4d8b974852eaa35f08cd73cbdd4942796366ea4cae691a19b544939b063a6fcb697746b1c51ef9b0399ad947c1eb74e11a3e6b94a8d85212745f03be8faa2cf7c6887aea5cb62a74f759dbfaabeafa413474ad46b56d7fe96b62707b59094d6d9bdb1d54737cd91ea9db42331745a69ce4c83e725428f739f22de0cbf1295962694d695cde69b5346b9ad1bd927264aeca6e74d6f83dd28122c73f0e23311841b1a45728c9f3b49536468caa1d29b22bc3edd5d96b7ba307967a546ce446505b9f1c514d8aad78cb8e7bdab8d5aa444d1a4553eb2c9bce713c26ca25706a59f4c2cf9b9cfa5b309e9f6ad2b363230ddf16941b152e8d962cc8d5d07c2f095570759ccb5b6fb414f859d763e517566d34ed1d2675739928b597935aac718f63393c42188a70fbb16d63747c417485a90a26ae8661164db13c84f9ae28a42d49266e52e4a85df48967a849ca8be136d3729d5d1635948a216e4e0cbb9e861ef1a45f07ca7195e4dd3d314af6bd50556ca5479ef273a0e9aa0741d6c5e0d26417b6d97666629a56b9649ccb46176c1f486129549aa7d1f694e1e949736b28a72d3b9aeb694a97a3dc8ab6b24d8ec560f585daeab593b41959b24e7e711bc24bc36d47c274bc54a9eaefbe74eb56507398f871ad7a33171f907366882d928b62b5562f635ac4aa6e84a377ba32564cea5ab381db3651ec93151bc32b8c372669536b7a86620eabecd6e9cd66e6d829d4c35e98ca4d62733b458b93670b5990ac2b3828aa6caefb623592dd7daa178ba8e551ec4a5adaea2d3366084d70bb0ae84932752909a665835f2ace759c5385be526d9f4852cdb218aabe0da42339c2ce441b68318d5e1f08a9ce63e199b693ad56e93e0e516339d9527edceac1777c129 [112,957,984,1034,1476,3786,3912] [882], decodeCompact 31 0xa9554c25149d5f0c59b39c1ebb519593dd1bbe6b5b6759586d941ec6b5ed91e778da2d8accf43dd885d527dd897254b746114db2b846b094a34826589aa30abd7a6410c3d34a91e74a327284566bc1f56b1374a5ef45551c62158ca376ce0db42ee6bf0d5d36b94e2f3b60d4462da4e70abca785933ba9b484a948b9e97310b9c6ac8ae8ae61eb7c5097c9f931b304c9f256238951eb72a4faa9ea852d08d5903396d9cbb1d495043950a39b86476e754f073271cc9735ad90ad94fa46b035cf792df955e0c5b1f6c5ab083a6ea95f07cd4e64a0e52e0c61dccadeb1a35cc7458f9a6ec855acac5edbb75111228ab6b38c62c9cdeab318f90da4c41f6b2d8d75acc75a0f7401135db2745b6b227155a0ea35859ea8f766aedd6497e8d2639eea52129ae6a642ac7d5744272788e2e7be0f6ca136c66c33693830758baf17d6d1649e80bdb7651ef8ce28a2290516f38b5ec6ba128ea2e7bd0c5d2907d64c75e8a82daeab551b489e8c5ac8f1ca526127c18e8b8ce6aaafaa5b4a270fa696a8d2316528f95637bb957aba68553566d571abecc946786aac5e3d8a641f1b4dce9ca2f94dd64365592e8ea63308b6695d20f7caad9bd768c9545426c839af4cb50931f3a55938ce577b5e99bea8a6e12a31efb2ed292d3873acf9beab7a5ad855ed65a11645d36a9746518bb3e129b28b84dcc8cdd89d9d28b6d3b419251a0ea2ed193e4c7c6b58d5a73bdedb51689ea2f7461cab1128ae3283a1079eaf8ba4872cad7b28f45e255bab98c00ead1e9b4deca49d493e2a3a9af92a08a46cb8c2d5631ae8d0c98d6f8dc5b38cf296d1a941e0c843157d607dca4d825c88b9109c129d4a4f832316d21934ee75c64f7c64f7c60abb71b521f82b5ae622b0663136ae6e8b6b69ca97646afa45cbdb5d592ef17b1a9965d06c9716313665689ac2338d26db3ad073e862ca0ca84d2b1f4cb52497adcd8b8f59365072ed59be2782aed3ca186574cdc9d1ad60c94ef3a32726c1ef8be8581e1683acf6b24c7ae579464b7ba936bd2f7bdab7aa6fdaf0c6c28e53e16bc9cb9ad7090e2e9311192d31bc1b7952737ca0c835b74b28f5a4ed63d6e940b6662919de10b3f0991d78ad60f861938de4d7c9476fdd16c22f9aeb0bc2916b65bb322f6b64e6b27654a8d82933586d58ca53d12b56d18b7560eb2d2a73a12a2dbc8628dab216639966e1eb25a3883a2f3ca708c2518427564a2e8e6718b131baf49432e9839326b2cd61d4a4ae2e6b94e8c1d484d6d8b2785422a7b60ab2d7294f2b522917b5d78b5517c6f932e8cb52109c6477b54da4ecd4564b932d06d1f53a610d43169b5f29adc83469183dac1d62d9be4993db3653068d9e75a64fab9edcbef29d5b0a55b66ba0a645b459af2dc98f642d8a3e2d76df18926a8ba4f73a48ad2afa2dd3c453182975834cbcba9a6d4ea3b5ca829ee94db4855ca5d2afc32b2b79cd7c54d7b5f8ba1f454574c3e597fe739120952998a32c7cc6c663233a32737bb9099a1699a49ac15324e948befa7aed09b5eab4a116ceef75570729183ce907a25753276abe69839e85ce127222d73db0b4ac98d9b25c538d3f102a6ad5cb0fb3e199de0b7b5898c2266518a653367b578919aca2b00836748b131555cdb4a388ca59ab711549b7a3a5153dadc3f295ca478356a7d596955edbbe777516b74d93bc5d30d3d3866324b1b1a2e0d7b957949ea839ed6b6b6fb616845cf92a0842e73a494f4bdb17415d742519d5716ae6ea4ccb72ed16b6aea49ab6b9548357857a6d55a967c8117cdf6855b34c5efa75d5c50f5ac6f374a0cb4d6f6f26c6d1ec92e54aca0f857025c98d659755e0e886147a3d6ed39518c62b4a9ee8d27ab3dad5260a7c5f39c97ac66197becd85968e2611943298baf0a593284f4d5b96a530ce8c67283df022df2756b26ce94362377bdd195db2ba6ae6b6936a6ab7c1b0b4613b4118b55b58c0d29be5962e541a1f59258d8be157bef4834e94c2ec82ca9845cfac5707d2d072b2bbc6b2ab1d37bef2dbdb483e8c6bdcd8a6f374d558cecf731b6453338c8f77c5b38d557cb2d0c21f4615ed9393189ac2a57747a24984eef522af7ba757264b64575b36949463b9414a6698b735cf49dadb2ad87c1759b12faca6f4cdf06c1925a59f78d93645767aa164b950bb92b9589abbed5511d3d3ab08263443652c420f6c17756b193318fb3a6fc3e0e6aa8b9512673734ba6178d4eca9a3135e2a84174b3a4d75289ac61074d98e2a2c6c61074e5484d2d5d2709c95079d4ca3995a51d39e50ec35ed6ae0f7dc8c959cf8c60a9aaccac5f072eb28454b45d946674e7ca1b7dfea9b5a95ba51621585d2548a9ce9e24a5bccd8c194a5a5084d527e2ed731d224e978498f661119d24b5c22e64db0a52304a1fa449cfcdad154f0cb2a12852566c6357c8f84a5d6932d25e30e9e2168ceb04bdb053a2dbc0cd94f98855ad9c22f83a3a74e6fb62596c1904ce5a551116d6d0921ad9be58a31ccacf3364c9553d165c24d7bae9eb1cf4ef0cb62197a6cf63d915cd70ac5f37ea14a49b27171c83a2ba32326d9abbb1d3b2a24938be64e2fa35ea545f1ad1d2546b2232b194d8880a32ba9917c62e70990b220e7ce844e1b1556327553a6c28d8518b7beec5f27134ad7531887c60b931a68dea9945326b15492ef2a2e4b6562f3b1af9ae0f6c216a1e6bb424f5d64ca1e787ba8c84ef38b608c4dcf1c8f47be739fa12ec1d7549aab4e14799cd856ac65e30936b3c5e5983a149462c652346ce6ad3277c472ba3a7142d718ba296ae978b64b93e125412d456289c7294c5909deb072e575ce5594e353bdca9d57581656ba5adad948abe8f2e5b354d6d7efeec422e91d58e560d83eb57c5b0759eecb976b45cf86611a31b143a06649d7742b37dd2f7d64f74d905cdee735b093ded33695ac5f684a6ea4def4cc2d4223673dede5d688d9ed53331a61ee831eaac2cc769948c591950e65b69293a2d3c1cec2e50bba0f9bb2a659c393ab0722199c22924271ad192671327b92e7418d4d2906526d7471571eac7b6598b290b31318c9f43c1d56be526dafb9be547b2abcb2b07528f4466c82d4c0a6b6821f28458b93a6da490cc3291d32937c9eaa4cf7dcd56d5992bbda8a41319bd52baa895ca9163910ae5cd83d4f6aa83456127e54e7b20e8514a622b1941cd9c97669e8b65e738964c7ca518cd5fc2db24bb788b54e774cfa24b49e290ce2937baab9c5d5b51a473f324e6a7750f8dcdcfcc9f0bca2b63d328424ec31f5ac6b26c1f56bdb574a2fac97054d92962d1995b54674c4deae75d1253e8bad16cc2968b3989529ef4b2113bdd75d9cd835aea39293d075bdecb662b02beaa6b9f495ab0629b87c252a2a2a7dd34b45776969344d8b7d671933146aa0f9870c6dab08b5519beb1a2a306ae2c6d9904be5086eaf862709b5b341d58ab2104d2f05bd6f7aaaf7c60cab20d6460d86634ad62b445b85a7d92ad9265ccc5567153653561d02b60a7766d955b26ca8eac38c6c2ad731ecc416d9566e54b76719895e24f7ca0a6bdd593e35ae5a8746c854ecb8ba149b0ea6d95572e8945ad469673c4a0c [1104,1135,3006,3209] [2131])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked8 : words 8 = cells8 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells9 : ℕ × ℕ :=
  (decodeCompact 32 0x8a94dbc1fd7562399ae99218e64dbb658c58d66f94d0c7a9b44fe4c6c2cc949be389eca51569250e53c6d8c2b26324c39a70b75f05b4f8b32b77158c63290629578aa50dbdf062e74595c9462a76b9b0b198d4120e62931c1a6f6bd2e8d99042a4f73dd0b550e865299d291fc3a48b56bbd66a241327317a2c9cd234d19c1ce83defa4f2ed4acb7362c331d1542f2cc9de8dd1191d8baae31a8d2a8bd923ae576aa94235ae5327854530626345b26b5522e23cf48b5eb0526f4ce546e1ae520a2d4d526218d59e0f446906c13459af17412f942315c1ae6c1d2bbd5091cb07dd6971947b534a7b572a4d4b8226dfc1ae8a1c65b9b17a26e61a0aa29ed6462f43d2b841eb89a6a539c9b3e6d7cae78223443c9162a2f4b4c5c414a725ae65dae81a8a43def8d6ec332f492a0e43e6d92aea9b8669ad11ab2d06bd4d9ce297ce4ba49ee9a82283aaf6bf4f45df993d6d929f1959cc53e5c399af6dd5064292544ad94daa6ba178a5959364d54e6764a8b8ca50ab6ae834b359e744cdb051ecb4bdd4235d3735cd935e7938ef949a84a06b8c13598df392964949b7831af7be0c859c88d7508b5d8aa90f725cc7366d731c7b45755c5d192e4d5c57659942395d77b24c559b6a266d2267a43958831f0118316624c6c92f64632a4e597160b6b98a9be4c4a5937d251729c15b64aa4a4c72e6bacd2a9c652cb58f8515054a8e5091791d759464bb52336d22a7aab084a3299a2a7b92e7c9b1835d0c4dac8add1859f8355eb8b92d5517543f559c1d75455083d0b955307a6657ba9063bae735d0b24d05b5b0a59f6931cf9346554570449f38ca4e73dec5ddcf62e30651d43a16e74b6f8d9327aa2ebd9875ddac851508422aab50d6d5b1a38ab33d307a25173c928aa221bdd551ece95214b465559a30a2d5893469721b284a0772c8e6c1e8756ea93d2d8bdd1451a95bace84ab06bdab736d58b549f39f05b8cf92590a312d9a1d15b6708d178436ad636cc64b515ca157a64c941b694e2fcd3239be684e24da05af4655273b6c6adac542385cd54a21b0aa16834db17b5c8a22089452e4560ba558a6bad83c1d452f0c54154a50f254f22ab66e8c9cbbba6b4baab7353150d0b6aa8cf55168d60f52a52442e77a092b35116c2279b9d08df0484dd3852107396b8a60a63290b214e73e774b96a7b9efbcdccaba4693d2a85acf8198ad29593370a8ba305b62a829f4baf536b18a5aa51935c7b25d98d1826b9f58a56cc2d4f8d62c6c6b78952e531c78da11695ab83a3144cba8a2c6cb3b2a51c655dad73e6d2218783e324bcef64a1363eb343e468c97354f567b12fb2def4cd35829321be0e5b228551529c5075d6515e2e7c46335362ca2a128cd48a2a0b6d5969b90e8f2501bed8945129213ba29723c5cc92d318ad8daae4b8464eb45cf3c0d17218b8aa5b9ca5353d344620b31989a653b7aecc84a3329a1a646f21f64a8d64973136ac64ca41f13c4cbcba2a659f08ca90a9a9814ec9b5ed37a1f15a29332e2e53a6a73df27b68bbc5724c50f53856931cd4120c8c552a49f07416d6cec98558884a7033e4e5b62eb3a8f2c1d061dcd549509aed05aa7b8a9545b9939b90aa322662dafa618f83de5a322f43d1a41e8e2b5ec7a6555da2ba1593b29ee7b6ac9ce4f2b25e5bd6643ef28adab8497d9c9d83b6498211161e743bab14a92579f408db90739b1968ca6b6f27a5758368b9b4cfa2f096c8f18497a829287206a2615674a07b2db76bcf35262eb9bd46c6155c1d28c2cbb3a1a3c50e4b291836abc564f652d5a4aae830d24b1ee64d546d26a4c8eb63c91649704e635856117c131b36564396f8c6714b1335b590b9ce3a3aed65670829d26b5ca8b4eca3cd04bb6c744cd9b68b55db57152979e6c6aeaf7bb136314c4a1f46c4a85aa48d3a4f53e75ba6539bd2e866075ba897266e6aa8c69c683bdcdab5502beb583b68445ae5cd9174a2ebb2115b9af515cfc3e39a2d707ba107bf6eb31ae8b10f45e7090df0919ce9214c9b6939350a2ce2b7c16a8bdca949909db2c7310f695936a992dbdac849af7426c5b3556364e7390fc41d393e4a419045c1ccf1a50caa27ad5b68b18f9ed6a84a7041a4c4ce754d6cf712488b5ec4a50a8c7f86d2a86c9e67a5104ba51ac2707198e9a9b1535316354b54d4d93187946087ca69a314f6b2ee72b5043636cb8ac9e177a994e930ce4bd767b9cd6452ea25889c16d7ad663be4e4c2329d55084e6e739ec3c9704451084288621f09ea932a4ec6ab2b8e52d945b470d508563a7c4d56d1ad4bd0a8b5aea2a54742126bcef666137aa2d7d6cf9ce4854a6e75d2b946ac4a575725ef346919a6698c9707399b5363199d93a25888b6c76ca737add1b528eb59edb51f7a412a8a26fa39eb53d9492de7591546d6096cd5483975abeb271ef6469315516fbb5e78c988321b163e073a9726b1b4849b74c5baabd8f8c5ec5b1107d6f472fa96b6aea2d50bb5f52f152628a865aeb6c21565d343bef14b6d7635ad6bdce539b42a9c97598f8aa4594db1611f05b10f545936bdd0a2d4e91e888c5af6dd4393588bc1519c58f4d16e4ba29a224b8adf4939d2a35b0833268554e6a9f1641a094a91745cf6c530a9a337d6514e26bd520e8f2d17e1716ba2a7e22c651ef542aa74e6d95a0d9bd28755f2a46790ea0d22a487aea898d0b82e9064ab03e094796117c9905e9896b6cd9d594845144aa313c56c631919b5f37b54fbb5e64d11365d26bcdb3dc54e72a6d6a0b693e17631c783a37bce3a741b57354e5bda61ae2e89a326be6685a6b84e2d8bdb27b30e3ce6a839908ceab6b5fb9426e6a9cb6b9cd805496bd0bb6dec9564e946176d9aa64e2b6b9f6a4523e9e27529d28b1538ddd05a9c6898d23d2eb6cdcb7b58e9598d83a1542dcaa49cd6a98ebba4d6b6ed83e707b6f15e24b3ae35a55726acd67658f9b5cf546518ad37669b47a98e725706b9d26346662daa646515be72546508b50ba358e249707458f65dd17d18ecb297acaef9aa0c8c970d5f526b12c2b63094aca4c58aa56518cce87ad8b6dd2e79ef18b60fa1d140926483d3195df07b1b963da84b5d082e0c9a5906aab19e52da43126314d7cead7be516a170a498c5ba498be72aaa4b73caf62a0db9d32ad672529ea639889c5926c5b694ad7838b29c6d2752ae6d98c732cb49a31645a795e499394c8a93665e899aa70915e88310dbb1cbbd4f17caef4c9f06b5f06d6298b97024b0e58ed3725347be358b60ea9d72556745c1afa41e84b5adcbd477add86baaf7b6ae3c2532accf9d590ab1ae64db35ad51c32cd53a0b6c028631f56ae756320c6b3b1e052c6326d73a4bba14cb918c4462b84e920c9348d1172ad917ba41bc20f6c5d12adcf829f0ab665769d253a51946f3626b77aa248c65084a4d8b8eb7513874d7c7618d939b0890cd749336222ccc28d8d587c40eab44b28b5948add95b9706be0ce264f529ee935db738e78ca6d5c5af62c184b0d03d1d79b6ad2d9ab89df16d32c561efc165473ab19cb2f8117055a0c8ca0e7c6318dc2f1c5b1740ca9d1538c6509ace2246ca5b6725bdd962a894bdca3922983e4d [] [1661,2200,3923], decodeCompact 32 0x7526da3e6c3c1d1350eb7d4f54a0a85120444272a3e29835e9624ce9c5706ce0bac17748d249c15083e6b9ae0e6b91064768856268ae50624f78b0aca4e0c7ad0833a745494e7f14f9caaf5128c9564d62e5d5c190c440d93dee8392f645f07ae165b9176b1d03430fab1537c4cc6467630e321b54a82dee9556ebbd2893250729cc35da260aadda5d9a420d6cdac73d278c2cf88d0e99dca53990aa2cc7bd6b468bb9ba4eb1f2f83a59931a2a51ae5cd865aa0f6c1b74dd4e7616b5a52e94df89b16bbc1c6aae4e8228d24b5184609919cbe359119da8b2e926a5d42c2f5459d1a3e95a91cc9b5cd34677951e2829e7a42cb977343d46e349d75ba176a1ec756ce722375b5b07422a5c1ca8597064af37526c73e8ea3c6464e73cba327cdf54a46d53ed894968816728c53473d27ba9ef542d6838f44c937529558290c926098c9ac6b5d2829138ca408b932a45a594915a358c5ba2b74191b424fa4c378d218454e99c9166d5ac899aa4ae8f439b47be534a954b4cf064e8a72a2a9bdf3441f4a3a347964e94d6f4b6f54da2eba9651c73073e4c63a4c6b92cac314735cd754d85316e7ad54932546d591835abb460b5348bb2e148364fc3d8e85acde4d4d5e293b4d2489de861925a4d378c50f641a7b46766468f8cc4c9d20e7d1764d1708324b7b5d22e288cb9e9846d58960c81d6d9ce0d5a9b02c5cb6422983e0ce2d779a6cb74891bbe10539144be191b58e7620c5d1289b68c952921ba64ace8c79d927a62f81d57731517416f44e8a18d306294bace309c594a9d67946cfdc26f56dab9312f8a293ace8f6b29c8324b7354c9c77174d721cd108be4f824b27b52b4dd2f947385396c5311093a3574994e1db41d6317d151aa94bb41098318e83f34991ef5352f8626b7bdf25ad687ddac6a62d4c2d69a24e646135a9959659a835b5455af51988761ad83dd06b0ed7cccc5387543680931567c6946c12c52ed544daa55da87c14b7416f73f2d4b96f8ad4d4a0ab4910949db5629ac745cf7c56f8d3938c5d350ef885e27c318c354eb624b083650ad56da1a286d5d33ca6c7d18f531aedb527a51ef5c4992460a625727516e7a1cc8390f808ca7bdaf94a156c654936488b5b76be2d8b9a85478e856b66ce677c4f27ba2d7a9aa621ce5a56e73b32ac1b79eab26dd2e8d94a6baca6b2c96b0eaa2d92452276b48c9ce07986d37be4c731cb92a2dac71b52a6b645344ca0f5c60f63db66be827454daba2a422184c52b93a8b5264ba3e8d23a12645cc93a0965650be68e532e84c9543ba51851b34ca8fba9e69cf0bbb8ed9c24944a0cc699bae5375c273831c774596936edaae1062587826aa6260ccc29189650739699d04e7568f451b08b071b3a2c94dd4828d3532e7bd1be842af8b62ab1cc78b94caa26a43aa97398e8a6874bdb9ad9126a9b44beaa3b1f5831743c25174a8a4c5d59c22e9460c73a375a1888bd81b595e8322e84a575b995745d5a2e2fab1c59af2e63d4f54cf2691538688b8b16a8e29483cb4ba9ae7d55287252925ebada0d595522ddad8d5ca53daf950f57430d6514f721d99360d2b58cfbad65d677a3e532aa4782aab731932b5ac936369a87345590539eb94213945cb6d64b7bae67a1918be9055aeb9b9d0596908be8e8be4a7be6ba2d71c30af8d0e73b116840f384c69a52905aa188bacc925d24b29342e8921e303c6869455372264ac54a7330e3d18c8a0f76a8f44ba958af0e811f095153742089b24cbd66c736d66deb47d08b5c20c7ada8b4a4d8c66eeadee4b5fc6beb77ace69b26a4b167b42496ba705a808a2ef02c208739ee824f86ae90735a67462d4ad51d4191a3e325bacfb41ed669f454cd68765563d73641cf4a92743a724d6af3ddfba5e699618a344ed8b56f3caafb2af063eaaab2047c54a83e0b6ba717216b71e47779b68574e5c4f1b3a2bca72d53e2a5ca29d9d887b646c2231255945b1f482d2d3a1d781e67b469565ead45153437352c23493550939ce8aecf532917bf158ae8d2cb935a98c8b2319b56f6b9a77d5d35cd30aa8cd9b60a74ef48d1c9b51e98d0f88b8a9a35088cd6d4c5314c64fa9ad134e4b8c5496b9f05c16b925ac731ae6d748bc14f439d07526d2d1107cecf555e8bad936c541725aa5d0d1cbeac9c18a5de6f6760b6c972cc66f6b17594d935b9b78dec443d708e9476a92a992348c16e30e537b28e71e15539ae99e6ba368a73df279d729a14383d6c6cd696cd53629b56c9f59ad945c6b25c1ada2db69520e71ec96b9c7735f242507aa9c9822f0addcc9a6c942a3f4858bb1df08bdc584df46ce0f715cf8ad57b31879e4b0aceec839ad6b18d5c22a94a106c5b19b98f44dee529b46b48b941ce7416b6d291c2d8e7394e92987d39d9a39915b6499be6d43f0581d0e8bd8b8518e4b56f8c1ed7ea2a6ae1c74dcb6252c83d4f739d37e6a84daf18adf36c12e6b977685ec76d417d1f6722af744ee6ce6f535b0879ce5beba7d0ad7998e64a4e8adb2348d27be4793d53bd51142e324620fab98c91d8e8b8f6aae157e1d0749b1ab2459498d912137556d6c6b9cad164bd776e9d06c9724c54eac6f356e0894a547adb27a1f04a9ef95d5184eaebc9e3a2e0c431ef535374baafc9c57739a99e20e196ce83e2b659ed8ce47838d26daaf3b2537ce4b918ce9556a7bd0eb2e2b8d94f92528b41eb9e210965ea5458d6ccd1ba98c92d2d4c67493b43a3d4f63a6a4b5529e9868c6ee8354d83cd63c9917bdd354e0e93e50ab1ad3c2f464a136b255828eb5358d538efad22d9bdd16c9307b4597960fd45c76b62f641d054db37c3157a60aab96e84e4ba031b5d349a45b18a57a4b5337496f565538ae87957427a332a26d0745c7721f37c0d141d4bab66e1e65193d4d5bdb39beb66a68c32dd1765509bece644ecb3def9410d5228a63dd1a0f0ab8e6b946d153a70549a9a3ac86c1acb4d4e8c5f07e6a9546714c9d1bcdb09aa11c156a5becd51a327af0c9acf70d1da5d14d2b95336a758450c7def05276b0b0ca33192542336b22a8b66e75cf04b2f578e7478992761af7b16e3e68ea3a928c2697b92fbf1ab3b9abdc9d26b1515c692b3d0edd1cf7b64e635f34414d5d99259514a49b854d4e6cccd94d4535e76641ebc24f1a462c7616c1b9f47e1137be2f6298b65176741f389a6f8956d742d8b1d91a31e9b2e7673cf2b5451db98c8b15586accab6106ae1172a111c6ec69ade445a47395264a0d9bdea5b644a35d54a4e7dd0f173b73c21962b5cb6ca2eaae6d4a495714c9a162c9a20a4a5509a5f08b5965c23063e5473db3845cd839709edad735d58554c6299273e8849b585aece7466b74e4aa5e2b9a9d85bf1156151bbdee7b5143bcef5e6c94b4eb69db65d651b9a2b639f87cb15615b162e4c55612b462e8c235a514d652caa0dcf4454f65de8bda895da2933b12028f41d1e466d7975249c2a31225a58356c59e1ab3d8f9357372d6a345d86a2ac72d878d1ca2445484ec9ac6ea8c9da44aee62a936aaac54a689a63189d6d9cd5492674a3aca9a131d35cb6b9d02aa1154ecbbcdb12cab663df473313745538c6967be6e821f2b3e2e [105,2993] [645,1886,2408])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked9 : words 9 = cells9 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells10 : ℕ × ℕ :=
  (decodeCompact 32 0x4ad4d5b8f69cd2d7b08ea4578c4d8ea2646680ec6a574ba8926c5f343af37498b4a6754da0c65570a31b0941aa64e126b4c169a8c5d56773192645305152fbd7253ca6f4b4d42b9eeb34f34bded83a14848f4a4233739a7c35725508f9b9b14c9ca9a5cbabd73595d353df3b227564a4b875a26b5ac5ae0fa2e6b8bd09c5990ac5c65163383998619ad93e515d1a7b3b057c22e6b1eaa44ad62dd0bc62f92d6d7c56b735e554d8e54e8fa35cf8a9b485df0729856c6b354574c5da343257942d1449745d9d493ded6bde3f4cef7b8d150f323ad4ec4a8f5458e7910f85cc8c21ac745d355e2d65a294560ba3a8f7c1af74e0e4a9b1bb8d664d6da4950a490db48d29b1716a1ab5bd90334888d5ad9324c72e92dce12538c08ce724dd6f5328a52f3052d73aad8d656359aa307b9c88c5b23cd96746b8ad1f98b24a5adda6256859ee37461f21d2f2b695829b19b56b8bded4608a8baaf4262943b13631b27ba0da32316b4f1e45ecbe978b320d334ed8258c541cc9c1ce93dc93b54e5ad0c9b5af6b40d7b9ee49d2e73eac79e11b36713d26c8b17745953434ad4ad296c213642f743db893e5479d7983cd33c6c77d9f158d4e4b9366c19029eb37368f625ed3ae515d1af6260f939b543aac6bdcb2b61563e4d5d44f82a539d12b435ee6c9f77252f81df4b09a86a233499b27b5ee8c2d0799b0b46488be199c1ad729ed82a4b4d62b54f0b345efb9eb253615721507590f91eb534c729c6324b20c72db18a1898ba0c73a184a6094229282f086a5d09a50aa4310935f6b35327c10c63f50659ee56e6621e0c3be2b9520f38d8b662947becf6192b5526663262aae8a7c95279da97b7447e1344254c4b1b0541478d98453a6e93708745cb4a1753ba314122a9458f7ad858ae8daaeb39124862cc7f31ec55f69655ed4bd504b60982e4b82dc9561d563230635b49c54e5e51552a8d4c5d34324d849ee846f0629e5839e572d0e9bc4c732b33424aa2b0c9424e7adaa946348c5d0944b5549883d17193df45aa75839b7a1d495c247361366b58e72cd94ca4c93a6d754d09bd747a28c6d6172c28e8beb03594e651598450c8bdb73d11369d4d5ae0a63af27c20d8b1f44c129759ef9554fab2977d24d6c5ac6d53065a9954df36c16a9add1861d14cdc96ca099d9a88a5f06b9b54c18daad25cc1b1bbd365b1ce635ef49ad283d8d834a89456db6dc852591d35d96bd935a9307ed948ba0c8a26963a3675a25bb209c9e724d2ca72e6d7e5cfb4a902c68f7c09169e24349745d5f4832b25122c3d23573e6f826cf9c910ac590a3884845b14220a652d064d09851f26a20b439afcb4b249b557be2983e155a14d836495650e9356c5bad09c607ab16aacdab70e64935e95a9ee9a06ea4112964d774d979466c535eacc1314cdf6538b25ce2a8b6ad940f07d22ba29ee9412b841cf8c66f645b57218b942a6955ce4caea7bad7642e8acd8c93d8f8aa1194993a45f14ac895c64e856ad32d91831ec89daea40f46d1937d61584dae941f15a1a98c5c68d591531ac2b989135ad5c21013e4d145f073e0e929e8ad2cb8ae7d33d698c1fba4a0d72ab27c4497c1a9545088323162330ba5337adb06d50d9b4ce80a5774a584416f52a2f851547a21e3518b518ac96659860a88a2a9bce36d464bbc9ae7c1d07ba4779252ac5a6bbd35839f3851a75b8b8a3a066bdce83d07532c77bb6c859eb70d485da11a35b09bd4f4c20e64e066464e7bdf07a4ea9260f83a2b849ce7d2123b5d742669399a76d1cd2baeb915b2bd5d183ab04498d3367571aaf44306b322e83d4b73de8a2a4e42e30532f65b2cf44748932b1a4dcb6bd4e4dd8b466508a63254563ab8efb690d73a2c2b5936b61791a5c836557b1ccbb4d02a1cdb36aa7c5f1895f17d291635c9831939b1abb3a4c2e210a22257ba4d639f19adf0625ddb310f73e276b28f7b5b683287335477c1ef5c19632d0ba358e8bf4e9b34772dce6d50a93595542667ca2f7b8b394252d1d558a8cf9360d96dc96b60e6d6a7469ad73d525b60d9ca12966428b52c5b954b46106a22c35a32842651a76d5b5f3ad16c570f0829d03a7aa821918c16c6d189d9e0b8a6ce8b5d07c2706c68e6d2b05b4efb32565b5eb536eb595f06b96e7556f6c593625d6a4a11ab255aba13422cf312d1739738c31281efd4ad343b5af931772a56cbba13760a85cc934348baaded9b9f2433074b5cd7ba31b296c54df5a354182711431b17b24c819f2a667651d8b31a6e5da6e8b5908560a9490c731ce83ef073a325b109939317a6c68c2c8839ee6d151435b45e929799ef5e211bba9335d053c64da310da2ed0ad62a639cf3c1ca749aa9ca4e85688d21d091ab3a3d406a4b89b2ed73dce4adee45dadc31cf823168c2f1bbe4b4a40c7a64b8397079d9867275dc587dbd59b29a8ae1316bd914b62a14aea82def73da96b70d94e75aa233041354356eace10638f465148bb5f373d2c426ad83f304baf0a3e2c726c879e0e821b36d0904297b72cae8c9465ca0e431af7ba2b828ad5c59253cb57c1166e10e937497b08b652ce831ee6a9713a971635b0a30888b2c7394af9c2946b9d0a2d2c319d1c3a748de118414d962117b52d89cd44352f72a387d23a8c8ed5a58d7b215746106b08b4ba064c5498becf5aa8c6a19464f1166971621f6bcdd2a4a147c24c5b34b63ddb7b1f15c6ee7e47013a50b7d73c29af12e6f3295295b2e8db0b5ad727be0ab36bb64d6b435f48a1949a4ef8a6b43c5d68ca28821746324c645ac741099398d9ba756c02b9928da266d9c9ec439916b52dbaccfa2e133cc976260a64d6873ab20ce6f8c66c439e93acd974db17170b639e95e5576a1f563db3cc605e4acc239686a4ee6b20c961537c68952e10c2e0f63675531f25c1544b2549c7073c24f62207802332ce3442dca9ca11c3e0e6d15024196529c8729cf6b8ee7bc9542af96a65262a4a7356b7d252a3e7729ae96c24f99d547cdce332aa6da0d9590c7ad77234eba2b557c971909944ca747386783349a4aee241c8136f17460f52a2c4e50b79a4e91604945ee74a849dacd6edd27ae305d26c6a1d58224b69e329ba326ae347a12f8cdf12ad4c81e369d5eb5bd8da297563dd174195860cd8392baa9d18bdb68ddae55210a3cef8a693a4530bc257a32e9ad152646ec78e2e85210bb5337c5942b0af931717a0898be886aad2947129362d5d2153bde9b1e50742ae6c5d164d0f7458a451d2736515c5306d60e7894e9c0b5452d54b592aae2b9463a3c6517cdcd9c58a7be2c749ad5b62f55e4c622968da53b3d8aa4a70655ef5527663a34725ec69638a2ef19d9ed545926cdf44c518446d24cdac52e5285ecd821d29a5a63262aac2116a84c6cdf361def3c905cba6c5528d7696b8643652987bb1b650e8c64150aad54741c6640b44c9cb7424c73a91b3ed65baaabbe4f4bec883df224a324b2136b95484acd325fa7b6d34334973a87ba2145866d7146b4c70c4d255ab5d7794b1bc92b721d1841a16ae50651b272a4cab5cd7a60d534a94329343a966e4ee74184745d28cd92822ecab5b15452c6b231652705c22e931a7 [76,1540,3477] [998,3523], decodeCompact 32 0x9aa73839524be145be7644d914195293dd1aba343b990936ecca9a4941ed6520e7cd6b756529a60764a53711ec958cb2a92ebd23946928bc6d74a5af8aa2c454cfb4e448c5d5620d021a0a632f47a5b1626456b64ed35b272a8c7318e6bdf161dcd54ef07b1179b1aa4b6727ad6d6c5f583a0e5b62b93dec56e4f7c237bb511a21f19354b5c24889ed69c14e4c8d15216e8ad6f8be727a2b063a4b8420e8b62e7b6aca46562a58e8511542debb414b740ef5ca727a5ec9aa27495caa4652845d47b5706418d54a0fc26095b9f1939709bacec4e2d6c5af7ceaa3c4da9a08cba12f799da7c96453aecab4889d64583ace73ab0b26336cac161e956c5a4e452589d2fa2fa8729ae33d8d731aa7a5169ce4f5404f5c96b242b16223363df348daa8d1f43a1cd5b21154d4d43e37738f82c94a5ae457e6aa64e9753094a21b74dd5191f0e6190a4e24d49e0a8156f4c3cd84d2e9451283931971ef73092451d59d1151c64a451728e2d75c507c21e88d4af7ba54c25d66aa2c8ee1182a4d861f56426d99ccb942d07ae69335cb3b2c962cee8e24e6412e934ac64e2c8264f63dad7c1124d676725ef9c231855499c1f474d8f6390a4450866e2d4bdf779d98e9d6894dc9449997a1f373f4a9b5ea51d075322e7314d9d9ab43d954c04e92674d4e9073e517b5923ba8f5aef5235a7ac9a8bd16b9be113b507831f38456e9c1cd8bdd1949c67c1b264d6a82d0d7cdbd635d2521ef54a105a12a8419222aac7e20f9cdab735119a54d541724b2908414682d506cdaba3610a35c9a4a305a56bc45887ad8563f1b4a18b639f28ad933d60f629b85cde8929ac7aa4db4a30bd25493a4cabdaeb05ad83885451ab539c864dec73a85816509ae07b124c64d8abca2a74e922be09839705c9d69c1a94ae4b3dd3153169ae196a49eca31708b48573e7183d8d9d1eea356ba21ab8c24b8b2b2bc0d26620853dd2358e99c973d394eab9327264e7c5b2ec6ca63d6f740cc422b561cce8bea8322166a2ed6368c615f253e3178dcc63d8a24d8d642e75bdb27562e3ce128ba115c297a1548831ef741af7beac4e90b74dee6b26a69d15ca1947ce0e8268e41a4965a6b928ca5c10c742967d6a95415a8bd4d6a22f6ce2aabd6c6c209839cd32f364b66c5b225bf8ea6a1cfa1d2facce88be5833dceb42126ad105090ab160aabe711da10bc1659290d6cd8a6a56e3a9524b1cf2d271a252b8c24c9a5f16314944a4bb220f536eb2da0b6390e729b482e8e4adcc8420a53693622175417862d779d9a84b50d6e7716352c3a9a89c1ec531f15a59153733a2d715c5d17cd8f652674c9114a9c96b1894b2eaa9e0962af1331eb4ea366c43243da474175845923b12d5e0ee6ad70c37159b62a835cb7aab763d6f731727baea8ade252b73940ef6ad468456dcd6306c0d18c14dae8b159dcf74293829626bd117c1ef7b6b282aaa5486fa1a0b935513a972b39884a1f0a4eb16a12c415b674477851d053db4cc2118be299456e63f0a7cdef6b6ce84158a9e6e63a7171a0b7ca2d9b50c79512531f65f22abd233545b031d33a2a477b6357bdd833171a20d2a49d332e5234cf68456caf1129a92e841ef41e293b9136b98e9cecb8620c160eb648037da423a1ea6b9ee4a2d1635316ab5aac52d54e85430d34ca564ba4c5b9e6d45ac43b4b4b4af5921145d30735c9635f64466fa290a4b8d7c3b4e33a2881a0e9d18c4b17a4998acc1aba46ef4516b84cd83471053d8b8a18ca48093ad686adcd8b96d75e4f9bd1c9cb1493d23a3d8e7327164a29c3e126ea096cdac5dea5b351152abc3426854d267d1aaba2325c1d36ce726b99983e8b52b149524c73e14c21566ce458b9cd5464c8ceb244d4b9c50e9c94a7bd279318c7ce0a9423b569f099dd96220f3c34d6610562e957c20ddaf116a666b4af4219ed546729ad4aa51cb2b689705918b56944912a568f5bdcd9b1eb7beee82a29145933e1cf811786d1cf64d928baf532db359def9b97133e71735f04b5157b59354117a5ad0609447adf77bb6f932d23b08b64a175ae50b460c325a749808629035161244511dd22e7a59599dcabbe34531cc6548343e2924605639ce8ca2ab3ea96a9264bd3059253726cb9b9e9d218d69dad63df1bb9d154e32745b4369b3459ac7bde4732266d16c7d58f65a2573a48ab16a4120d8c5adbc6a781f9485551959ad73dae6350da3276a36296a9999b9f134a2f747749ba507862b5d1b5a2e4dac3317b34983a0f8b1d06d6877b18e82d33559349412e35971ad48f63aaf839e85b0957c0b36cd506d5ca8226ea3a889a8f24bd969aa08556078aad4ab58f821e7830c86c9c9a52ef6ee3275510b18ea89a67a26547d9c889a098b92c6b6855b54d440d4639d0abdafc49145b16e74573549cdad0d48365483e077a92f152336a16c7ad6eb1dadb514fb362d4a6415a9cb81a366c16d940f07c9af745d043d375414f4ba2e2e60c8c4d2942d35c9ae7998c7656974e507bd763511bb48aeaa6076c672a4170c35cd3b2148428f7299c94353647309b18e325cd6cea64b9cf6bb0f62e6f2c9147ca097ca715cd9173950635c984cc87ac8b5d713b211982e8e44975741136aa575258aa41137d1af7b16d93d677ad519a5b39a632552917b56f5c94a631b33a98f415a4636aa5ba0f6ce543e6e76b16e2a0f04264db32cc71d6a4aded741eecd09664148aba1884571541e44a32ac31573ad6e7c61285ecf24e298ea0e99cac6b59233ced5c3335b634ab93424571c5b0882615b59f2bb9539d28b833e6836b083652795544c5b5d34f8a320e4a2b16b9c68624b1c1d485e37631947fd2bdb1725f68b9217542da9b3d967c53464ad4871ad6160f9aa4e6bdd44327222a7141e1242e7059ab07b232656b1bc1ec74aa952992544cdab0d024aefa2e0e3d61b7392e5ab8f5261274a0c6c3afa12856b7cc132d54b98fb4d5093aa852eb45a58cab9d853d09b60b22b22a8ae167d98c51f88520ef8ad89415d3284486b20d9ce6684d49931b4945694b67194955625f2531d28b14f9294e755aa6626cb462d2c4b05b4d274670325724c90fada3789d6f51da86ca2e729ca5ba6b42e9184513919cd7e26fab9b6cc6697ca8c9a5c969ecd622e87c90c84471aaaf394a4e31d2b4c5fa7492b7b22d6c746920c89ad4b9bd8e7b9b63368985d23935ab5966cbc70f5b0d4538ef756536c686795b48ce488da87c3266b1592c25e8bca2991678735aa9ae6aa3a339a16a9b2ad90db793685761166b96893a6a63e099d20cb4e51581333b4eb73299635cfb4a2e94676931e681a6f7b0eb4b51799a0f6bdbb951f063628741eb7494c835f09a1cc4c98be39e47364ea49720d2af646528a08cc494b8c98e74d2c9c8555b50a59e937c92d3aa52545326c5565d5b36412b919f357d598b5528b0b57b5ce431a872d2db64d1a32038420782e526898357a8d5a5ad7ca2734e3559215a2d8c62d6b84a8e841af7bdae8418d69e4e8a52f6dd4fb2d6e8cb778be52537329a987ac630416a94d5d163dd36ca582c987b455194e0439592abd708306464db94222b9ce70646508b7676ca145c5923be0f [662,727,2089] [729,913])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked10 : words 10 = cells10 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells11 : ℕ × ℕ :=
  (decodeCompact 31 0x64dc5ac2afab2848e6d281e1263e6dcd9b37c0cbdb2b183d9a6be8f5caae5c12e64d526ef529b632b1e286b5ee7368c9559abd5748413863d2c492147c93c8c5ed6c6095c16da36716d98d6d12facd0c6b19143a2f551d06adcb6be28aa628945b7949dc435b063e9179eca85e9055e083b5f19d92c6b62b9b9b7720ef8c2b47cd55939308c24482d4b7c99592ab1c34966a68d9a20e8bcf0a108e529e94be4e53171a35f73b6277b8f0781866ab4bad14ebaa165ca4da31724bd314b5b25c5c9aae4da62164264ccd22a851f7a22a45376d8da705a62b759716c9cfcb1c78ca0f362136b5d55c54e83e35532d23b5cdb22368593074db784e1274e74c569253a878521062db153513646359c6919c2844c4d253a118bde74b239841d0a5a05552cc933358b0f24ad3a732d48a612936316b1f48364e6d970350ef5a174a32d78dd73bbe319ae36b16ab4c9ee4a632cbaf3629e863a2ba4e0b8bf336b56f8cd4fb66b3b9952630ac979ef7da2f9aa7352a34acab08a5e962590a2b1e4cb0f741cc8ae955c5cf651cb7428ea220a4b8af6c0aa73e357bd3075d716ad0d340d38d5496c1d16d2864ae32735947edd06a5b19b9f24cef2538d6ad58a5d2ab6d38dae2ec8be6c6ba71ac21484a4f955cdaca60365735cda4bba8c4628b5c5387aeb27c18f83d2e4ad8f5b5ead38b09b1b183dcd7b1b35a2729ee6c6d65585a325556b9a98d7a64bbcd0a96152551d4931d484d4844b8a740cf9a5d1bc1928ae327524e93a4d95192cb251648cc64a0fb4e6a7ba6a6b6eea426a94d937420ea3b357c2ab84a8e635505464382dabfa3586462e86633941ee73a89c221165ceb8c2db6bd6fa3e076d22c9314ea329382d8a751515822f448f4646333b8cdad5d55c6746a22f9b1625566d4b6337565163a4fd75ad55a4b49d917bf7663d903b9d3641264c93d4b3d3a295b9462a5b9d63354ab35317c5eb53def9c56eb4e256ba32d198464cd272c51ce5aa8e9ca4ba307bd7753d724bcb3cd5f28b5f85ba347cd927474992a49c2ad07b5106e9c68262dbc2497b6475f2959dd4e439108cb2c8b22c5a8d36a9247b48d65e4b5a255a2d5624a8fbc6899d6535b9ce9322d6b5d075dc97ddf67c588ab1c7915b15ca458a5d7349df921906d9d1739ec7450e9de2c9c1a8894ed7b0ca54d72cadcd9520e6c1b76c6d28842f7c5ef9c2abb36b1a32ef8cdac9454aac5e99796395932a3a3c9aad385e8f6c230841a87ce7179d2e335cba5a8e31de95c214a3a2c6e9328bd723da736460b9d64f4dad153652a3d0dbda342c18f83ae973a74739f4a32356e2365b99159a176b5cc33e2e7ce51961ac63e8c3c06d7c2887a2ce61a455c1d591d6a8a52e541547bcf084a4c8b1ebb4a2a69cedb51cfebe8d6bd8e5c993232473c5ae6d9b45ad169c5506364576e6b55251cd66e5c1ab7b9724ce6b751925b5a8aad8673a2f7958f75e1672592c5ded4ce8d84ad47414f327223c227b4d698a2d0b29f36b5514bdcba20d39c9aac2d43911959bd99522b2822ac331911d30cab60b5ce309cab7aaa14aaa5493a0cb460b645636ae0c838b13bd3953694770f64d54b54e2b74dab7b9f5ab150649353c54b5a5757b2f5ac2268225473a0f89b37275258d311939eb5456f6c32e219f369e3083ff4645d089d9064b289a228da9f28529485958bb1aee2deb5c31443e8c6491254a0e6aeb073e226a1d38bd914cd34b49cb640ec5b2137366e7b9a8ba5718ca2a1b54e7be125d1d16bdaeb42085beaf2c26e84e0e5b1cf852275232e7c12595a5474b4e7286b8aaafab6b4c4974ab1669d9b32d1f0529acc4e1d7688c7e67284e6f6c7164ca4f7b9cb9419182e4d61292a35cc442db4edc9596cd92de87dd8ba394a82e3183eec439ee931ad5070b8c1184c70e645d07214a64532c21b05c7cf8e1b4820b273a2acae357b99376e0f64533ad0f1829ae445555d571b526c339558d1a969632b96ad3bdae8b56fd361082df3b5e6d3ca56bb5dbb352a7de939c331651d18ca3093e306e591b4e913bdd28a9e9832d2ac8cd73db89b6cf719d36d66f8b64d6ba4e75e104b9ae4564eb3652942493b66f941927ad2e89def562ae70e8e8418e6d28dac63282db1aca14b51ac9ab0a83255463076e1749a4519190d5bded53635944ce7a1ecc95af72672846117314f432346b5e74396993aad9966ba60f02cacf8b9cb945ed9b18f432ac5626f746515c571725b0621cc81ef191e3363e926b9d3631b6948856d8c964293939f092ea4832323460b665f1a45d465610bdd689d6726e14c732903b22b942364be27852317c670b394ea92ee83dd0240eb95694bb7751c68ea3a3a73ecd6d9ed7c14aa4612d29557ae726ad2ba51748c9f7a94ea75e92cb62dbb12e5c64f5e27372d8a9b5d14a13153d347466f6a1eb93dcc9564e54df49a56f32b11d55b173189aba5fa5ef1569587a9385b1d2aa26b9be348593189b2e7b9edb9e89916525c1cd995306c8e73e2cd93b13735f07c1a662e279e1716328cc3a45be584a1d4f464ea64e4cb396c8b69a7cb33b55d4631ca435ae61daf7ad6faa9a9a2d8cbb1875cdf12554a5a9e5b30f266a305b78542e7162675a32705214b717b38b9c97e30b9bd52636ec732698c66d84e8c5d5ca93e0b9be8cab5a87cb0ba260a771b05c917b45ec84648bbd706cdf5829ec8d5a892e764cab33c6cd456337d1ef8af1c5959679eadc49cda19c874a3163de5b262f746389a5ef7b7506ce4b74daa5ae4a930f383a48752b4631afa4e0e9c9724d2f77ca64264b0b3a4bbc5ab93b3874a0a824ef5529153a173e9ee7b99639199839f06061094651a3ed46d51963615669728bd4daa6b96c5f3549f2a31b260db14b5f6445b38b5d1819d16ae6b631ea44a285d1d17bd58534966a98c7909593eb773e6ebd718bb63b8bab282e30a3d9195674ac225e4ea7437118ccf3849516c18e9c0b0756ac852d2322506d910ab9d164e9483ce8536553cb4f7aa4eb214a7d96c9c1cf846107edd4c1e326be3362a8fc218c740ad6cd0c736d562b354b1b28c0ab7c50f5adf13ad66795ec92f14432afab55083b12821f0abe7563fb443ed2745ab338cb249d69cecf639704ae11831b3a326f64f31692cd9c59380d34a450d90a0b4456aac5127de329a95a845ea9464f8b1f25d9ef2ad70972b1ad60f8b1506b135b2a66939f2b120c42e2c8aa2e919b2a51eca126e6be4c6c5e75c607949f5a22ce840af4360c5b66e7a693c3ded8b9fa545315d66885e4c7c5b0abd2f74a4e7a70364189932e944730a8e128396b642765a226930f28cbaf7a12d9a60d822955a4b17a9c53b5d85ae3152b09a51b183de76423823e913c9f78bda77356e7b3b059a13651f2a31969520e7b9858aa5393d8da4e4eac13089d8c740f994ecd54a139b9ce8b1b48b9d064653639b26993362d9214a6a7adb175a2d94e2a5ae718bae3a39f992ead5caee9cf5295d2b7ce2f1c5ec92d35ba939545f06d9cbaa2387b2774b0d066deaad5cd9bea782eb34320f6c6509d5519e69471dd38c585c32b594e1589deda3af4aab2c6ce533bb28821b1d268f4df3abae6e6d0f0825ec [2734,3352] [1300,3013], decodeCompact 31 0x8b268624ee95a287b03875a4f83d1294d6f9ad8c64a888c90e4dcecb674a6c5ac3c1ed9d0d4325eeab96c4bee35bca521b5182df7669afb154f642f15a25e62df67c1f293e506524c836cf2a64c7d26e552b1b654c5b2517ca73b192c645f483d718b14e7c6d07ae347c2315c0f5745997b58f9520e8b52fab2865c98c751954a54e7114cbb2ad7cd8353d189e632999337c1a68aec973653695287fa938cdfc94d88a3a356c1486266d8caab94acbbbdb395997a412d7b9476b1d7c4dd26126b52e5492ab97ef0d82c696d9ac4ca2f69ea7940f24cf355c1868de109466dcc60a649b2bf24f836ac5da498ce0d45cb74650b74a325a16f5ad6d34a9341d936d60b62d708bdab84e9963d6eaca697b119aaf0c73aac8222d995557459376d6dcb25153e2f13d59942b5948d0b91b7598c87d0ac7b9985e18c43b14bba10fb18a62532ae4f254cad948c8832487a26e1ea4c831709167073e707da8cd46504b1aa88d6b9522a43daf312487d20f83a9a5468a74a49439755da0982cf09ce4c64d17955b0740894c1988b2eb646d4836189ba156c08d7a5ea839d74b0eeb4d73b3972641fc7c5f0ab2738aaae71d7938a0e3bdefdd8f254b2873975755acec4f58158a5c14972d867ca4ea9ed571de82431262d2d6aa0a72652b51ceaae6a7a98f9c1d46416d651b2b2a8d7a11055210729e783d1ca39ca829f24b913bb48a5b5eb751f67be0c5acd74ad949add1826b351e2fa366f6acef69eb86beab8c1af7329383929939cd62a8e54a9f95cee74570854f2952765a0ed7c1d2b5a717b12d8b9ab8d2af6ce137be287a5b48c22c729d35ca7cca6d493e21936728d5cf6c5bd25e6c521767d26f94a2e7afed3ae3456a3154174a6e8d2d230bd1f05c1475e48b6ca544ddb285e51ad968b5e186cdb28d55262d305aa6ba464bab5b26384f6b2706cf8f6e24d63673749336c64f4ddd2852b7b56d44da327c9f58c22b92e535b654841aea4a2d6ba957b1edade0a631866be349c16e9a8f173e31534d384a916b54b846b13c54e445cf5b5f45516ea1db66a9c96c24b7d64d835cc8c26a9aeaf759e983e16855848c7127520d232b4b3def63e89749ecc968d3c27493db15b56a7ce18ac6368bb346c1f063d8b2b6b8b354c6d6b18bf307d5998230b7b7f282e2e93a50850caedecc149896c58c93e0889db1734ed4dd4f9b92f6b913cb16c8adb774e53ab6af7a68c94a07642703da88aa31893913836b35ad926a9d1bc269cd154aa9955be285c4d142d70d3ced72d297d26f4396e5aa316aea3436248ce5a6e1705366c9aa0f9b5f384e50846524de159b1aeb3ceb74e37439d05e1d76396f65298995d97bdb1619f049db2aa9e74add95c250939ac4d6316a32f956f38eae98ce513106a5e66c9cd17936d78362b7110f6cdfe7ce13949ab82ecc64db5f6611bad89549f1682335b9d38bcbb83a2c935f7a45ad6bb515bdc633a968aaea632e59be71350ea44e6c3b7117c5681cf4f76f556e706cbab1c22167be7282d163218f4432f5dde5ac0949c5d29b6689e5d04b62d9b2f59aa0d7ae667cef1ccdef33df0856714b66db3251c44ec8132e8bd50935aec35d19334b6c5b3741d15bd8e7d28a8dd6ebc9f27292d5ba485d890aba4b7dd93922f3661aa6d17442a6f64d91b4deb9c6938c3138ce104d303721cf739d08c2087a98ed41f3651af526cd551b25ea0e5d1d12c5929ced543e32a31c15c1b18c999739283432e73db7c2d8d64171955cf7d169d3256a2aa482e77735eb8b6728d0eea46546e64f5b179aae102ce146397162df33c1eb52708a3e927c8ae2ce0c6394b5d5f39347b92da8793175c22a5bab57d14e7b5d40325352e538bd5464a2da4a8c55ed06ceaf7ae0f4adc96aa8f632f08c2132aaecb5a16936d595695b1da79cf12535936b5658d2512a5ee4bab38be473da318ba116b2537a99395d2a8260852d6693631549b173d8f7c5f28c5eb4a532841db6d5d27a3b34cb534c10d69cea52d746bd278d5909c1ed5babf645eb6a511ae130799a96cb0c646300e20f62cee7b1d5c35a4a469369ad28f10e839cb541cc735935a9f46c8d19ba2c4992c8e2194c5b3759cee6ec7ac233835f3625f17ae2f846b365cec7a9ec7468982e127bb708bdaf83599a2e387b21e4c9707344eac6759d8b56a6329a550ab6737b28c628349dcf47be2e3a9af9aa11dbe4b8422da3a4f4d5af8e5d2cb9f27220f9aab06cf453b96f9d18d441e9749f7851136dd8b8b22b7c955919d68a209629c9b4aac6d5052be07948ce8a30f821eea552a451ca732315d1506ad4f6da35ac6f0849335c6324fe49a5a4c84a6f7b90962df55dd307c20e861b499d917197764e077518b6be0c4a9f67c9b061610bced763d747aa87a2ccaa9dfb6b62ccc531a4e4d56a4c92ed044d556664d3a25763cf7c4dad5be3245070246919b62cac212669ac9bd538c6d274ab532acabcca5739976bad592796945cf619399d9156364e6de5272a2c92a273ded38b6119ca35555cc9a94cd16c98b9ef6a673b4e6b92d2f8338fba6ef9452fb392c7bdd1bbdd09628a3d1fbada6e6c1ed4def4c41cb7a4f39b1f39c23373a71325d62ced24c205858f38b205956d3a42ae765045ba0f6ca1b449923e92b6b1ebabdaf552ed75571841f86394c5caefa29b01c66dda5cf62e0e9baee54aa4520c5a3ed13c6ab7131093d5363dd57a5ab3916c9bd2d9af4f7ca6ab31ede2e8a1a6ad962687c50e91f758da3833652948d17fa30a320c70212cd9cb841ce454eb41d8c9c66bbb633729d35bcaa53cc99a64c3b24fbcb10456c69a21374b156191187def8c9708ecc9931ee82b0d82a73a39d27b1688b68d9458e6e24c79e707b576632d27b95cab26b84a6ca4a91832558beaf6be697b1f595e357312e83631bb24f65d6a7b1ad6b28f716ef43a70aae933a5c8d3548a1cef5b9b76d6b27d9b365ad1649cfa8eb339d34b44aa64d6e9522e736117bdd2b3e547e155445ca650f0ab30f65e0efbe8b6a250aa8edeb68ab62cb56d8883daea5a2875578cc6947e12e7bee64c7b19322b641d9c5d8d9b9339d9e86ad105c0f27d96e73a8a636707ad95999a662dd06498d8716982a08d420aab52d7cdfb7ca18641a4aa50f73250a460adba29bad4d7a98f6a5b894130a41eb84a0d9c99a549dca59299ce976b5c67c609545e81b51352f1773969525cf96696835527a92b8d1eb644cfb3253955d483338649ef9b9b184d2a8e1746b53224ece9b68fac74e7b9d98467282d2ea4177925525bcc982a148c6ab838315adf15c5f28bd4da31ad54a2e9bd0f4465584da9e49f9b2954746e28b5ebc928e8468fa3df46316b77cf77b134cd0ae39d93b41f7c49547d1309398e85e2c73556616ce7ddad8ce69bceb239206555366caf17ae109a171744c96ce543b9abc3d957d16962a935b2e97d293d658e6e1f463a0a939d3c3def8c74c7b1d6851ef88e58bae9241a2cda5926bdc92b2cb54a54a96ed7562ca256c942a9a51546b20b761d29856f5cea67c9c96d92c6e2f09a248a470904d152b6aaaa7316bd6c99d40939593a9adbd2ee4ad8e9950e942929d9b362e3571e08 [36,82,345,1979,2446,3025,3281,3406] [663,1442,2459,3587])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked11 : words 11 = cells11 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells12 : ℕ × ℕ :=
  (decodeCompact 31 0x6a9d4a4174b35336cc515ddf16c22aa94cd3a670c1e927278f6b1936d9558322a7b26c35174151b54d2a99c58a7d1f282e3a7bd087c98e2d2b534f4d8d3138990d7522c3b20c89f0b5c5fbac6b16cd056cdca739ca9b18d7cd9393214a1a4d8417382b0e54aaf7d632457278d32d6a5b9a434a4ce8a53a2c571d06bab4bb12b529ec9adcb929909d1eb92a4fb62917b5f084e4e8ab0a4c9dc61deec39ec73271928e775e4a74e0bf33306c5adbaf6b5a65082c49cbd695d57958df3dd5d47aa367366cb95cd8293291e8e9deef538f6627b274e4ca2ad49c5ac839eebc22b5adccb5aada32299518f7d933b55f67b1c96cb4c99c949359275237c25ccbd5ac629f3bd55365d506d52f9374c591b492b3182a6a7d9ed3418c7be2e5b9f955db182e52a2d322cdc48917349db57466ab39eb2a20f81db3608d683dcdab2924c213a6deb651322c52fb45f65ce946be305b1913b210531307c1ef7461383dca5be6983d75938d08354e7366e8be6e2a8af94e4da116f9450383ecc9a1ab84df16c11189eeb8d1e744e18a450c8c6919b1725c9ca5bfee7ad8b53e509c20a621871458c53709a326a4bab153e0d7a28ba44f450e516313353ea76b2505257e9ed8d99a8b89aac6aaed5b15375a515a60f6ce8b749d0c42f375e15b412f73e2b64da0952f2bc97133d106aa2e8aeb87cb167319683da8835787394f53a8d4aa32bb6c74d54b8c28b52e187c9d59520c52d537462f835737bacf8be6d6a16883628bb5d1a42115170b435adc414f634b89ec146b295c506ea4dc94362868df85ad54b29e9a31b09bdf3a31cb795906966b8292a9a65b755d46993774272741694b9b87ba548b18dc5b316b1fa9ee0a5b9ca74cdc73da683de4a54aeb4e6f3c28e84ead9252c6a9ac82dcc73a2e950707360fa2dd1a450a8cd91737948e60f519515d23a9310a7ba6394df263dad9a5313bd3284d06742098c99364daf9c696826756420d7d877920efc22368a687d220f62db891e2b84a4a63a736b92e7220d8299644ab04beac9fdd29152d7c92b6a5d07c1506e28c8465457564629b671aacc25909c5efa41c46cd2d634e94355571b42de907921ccb3eec9d1a872612561cc7be467ae126da6c6460fb24d092ed852deb61a9366cf1ad9f28b9d2a39b96424f8355053546cdad3ab16a991ae8d1968b90b9dd68d4a539ced771e6e72d8fd3d6cad6308a98c858b68a1d09c5757b0d07262d81a0d5a6c85b5c771e8f735b3939f03ba3394ed09d1506c1b37d9f26ddcc8c9916adb07a6b1551ae7c60dbbe965cd6b915943c653669706dab16a22db29afc2954831296ba6b95a0b955b92c1ef924cb7bd8c936528ce48855e9a3654d30b0bd9d27a9d353f774aa093ae16bb9f07c92e845cd526d27a690ac96a9d10a9c22eb422d74172836d4b46241c9317c6cb79e967b5b07add67616e6b5938ea108b110a516ec2647531f37c9ab6d132a313209a268422e4aab2aba3385a548522e6c133834d17323b5bec7d35789a92a6ba0a8c52b5e16b6bccb731ec7d1886c22e9ab088b5f2d36905cecf835f06a2369f5eba420b8ad3993597936958221259a74bb49435ad0a634fb29ef5496c934739d54a3ceef9b3d24b1ef4d9ce89b3054a911e1edc4e719218b45daf852306dacc5b51b6f5ce9c18c43df7b3591cc98b7b4ef59da74d5187c5ce97d734c5b35950e5cd886a60d44df47292f4a5edadad17d572592676d1b075256454d3432114ca4f9c9cf44e117bdb4acd6cb1ecf439486c945abe11b5defb68d79b66a939c9715a76dd189d9b47a91152e956360d7da946a534ab9ec7ca4a3564a6362d53d4f9360d99e757c1c97c0f56ccb38b8ce4cdb08d2546196ac45cb825c85d6937b18bcad8ec32089350e5be349d6ef22dea75232739487c551795ccfa1cdaab0e739b0a490d3996b83b55361d07b5b46c4d46bac8739ab7c6b072553c41d08396d558a7555312ba524a1e4b4ec072e2d7521072a747bb4fa41b84a2513b18f3bf535d5569d20fa4db14e54a721908465185a108c1279214e738ca7c9889e1d0b3e61765744c547a2d9f6523a658efe29b36c34c5d20c6adab63bb342f32a2e2b509eea3d498b637bb644632d28bdea642138c5aeccd8d3464ca49b0932d182131abd72955a651197a2de67b96bd516d5b1908d2d75bd13b3e4d7696ca51ae8be0f7fa147a2066298b84274a3e0f93db5848eb845ab7be0d621d26398d72e727d547a4093745ea7350c432899c5cfaaa56f41ec54ddb949f07be30741d2a30897b1899b16f65168759ed2d2cdb3e8a6a1ee75d947ceb1a44ec63e103d2557cd68826ce539a963def93d25abe91932b874ea77b1d14be4f83d12bd54db34f48412d5aa2963ec65ca505a1d37de124b9796c9c5634937b292a388f645b23c2b22c9add56ad8aa11614ac9a50e8c229a21ab7492babd9242697551f16c2d09b9cf6a2ac6b9758becd93e0e9d5718b60c5d5ce796556c96572db18c63a6a1d88426f8364ca2db5a5da46aa7063229a21c883a2c63e0e9ad36544c863d88b39096ef32535687b68962d6e55a55939f38d1b39c54d2b590538f87360b955e932d713a595428a79460e4e2cb8b234b66103a158a394b5c229bc9f494a12622988526ab4917816288ca53a2dd24cea78b553b067693dcb82cd453db78968f331af6356fac578bbd4e4c154b2f8a65111b2e33729cbabe4e5638a4b99893a6a62dad9ce4fac5ef63ece8c64a75e4f7258b8c1edb4549691ca8be526be0b645e889e73735cd496946b1940ba31764f56b64eac130739efab7185b174a65a97a4ea42d8e545a9b2a2261d4c909963aecf9b72d53d317b6d076208727339250b5c6cd48a1093299ac5f64ba4b6c5934ae0d9919274238646b674da99512f9ba9056692a5e104e3d38bda75c6f42419294e126ae10a4ec65e21672e2da3d3aa2156a4731b2e12732104be89caf4cbda6b0c6a35b62e7b1a5661cb5de4f4366d9d97167b528c54f5c63173e15add306be11915a873a276c2b213e665464aaaa468a27272e72c28f212de9728cb9358c63a28851d0431705cdefdadad8c99432aef6b57264893a414c7c5306cdc78c5b8851107318e595ce9bd52637308be564c1d16aaeabd1efa452e4a98a5c18c7adca9c5f8ab2318b4d1a39cf7c1c6c4a51a9ad63e2548aa54b2a0d4c20f82c69a4de9dd0b172ab23458ca288d51d826ddac635f7a458f535ab825af442cc9ba1b939b14456d4a66f8d1c64bc52cadf27355332dade3d906324a5b10b9c1b362e654a54f7c4ce1be13359f123b75565e99d5ad525b67490f9c5195aa67c1d4964e71621ee4555e5c1e96b6362b9325a1cb8aa117b14f3364d24a2d4caef945ebc4e2d846ad6272c9c4b5ac1948b217b325363a0a83633699552ba50a31b17d92e7b5adcc20893e320220f6370a5ca846416f6d1b2741cf3b5338ce917e66a99ad38da3672ad1632ca4b66d832149f583941ec3b9d09454e85ab28522d7c690c3c8b64ce69bd206ce0c7958e5214e955ca6c267a3e4f6bdca8ba8c7a9b18222b9af71b4a11b4111632afb29d0650cd8ca7233949836cb431efa35ca5aa0b [3201,3328,3624] [1590,1907], decodeCompact 31 0x52d8a83e4f5bd6884a46735dc6ae337c569639f72c2b0c3d60661903b211d1b53a39ed7ce0f529f38b5ec53dab4a585639900c64873ad18b86e9224c83e4e6d4b3629879dd5259ecea45af63d4c6ca2e7999b8c6955cd6e9a2af9c20f5be51a366faa268844334b9f9544cc45d7152d4cc9a4f4cde664a1793dcd8438e5c6b38de53559358292f7196f3ba44d3154865888b9aa9b58a635cc9d5fb7bd7444a478baae3d96352af1da0db728d49b0ca339cc9325214dec7d2313424f7b5c54492964dd95b573b9ded838ce761a9a3d6a6c6b4fb18c7c1ec8bd838494db4d32ac58d83eb39b54a43a2d4b5a84ab6d7d292731d07c1769494ce29867ce2e945508460b92ad04b96f8b9cf845514c62f726536baaf3c5b03bed0830f235d11a3a595c5f1ac0d4c3d692b9376290465572b49ed85a298c20fa58ef7d5f1541728a9d6cb9b1549f89bdd49457364a354398e539a66d39a948b082ddb72d8f6c54341dd45c96c722a7731ee82d95599d06ae0d6d5ae73dcc9adeaabae99412b4c9716a18f7c1ee521f0a3a229460b53e2c9363ecbeb0ac98a91651869ac82db6445acd26757ccefc4d8a8aeb07d1908253084d9073defe5a327bd4c5be6b9ca2a4c5f55d26e75e4c89d949a5a69c231bae1585eec42635b526f82e88a460d5d2d14a2a76b96b535aa4d29668de94e2333a9d9761b1a9eb17b40552f0b9c1f12b90b5b10fb55aee2513ba1a27aa7384512442107c6f0b5a3c8c66a6b6124da2c75ad943af18526f62172936ae8bdb5819e55aa2a76a6d9bdd02362e8ceceeb5754d896739d07d1b25460d736347a9dd8515792e118ae30745358a9ef84754c35b0ac548631386aaa5535d5345485b95391a509b62f73e55a318e72a348be2673d904522db495564a8e45eac449965620d7ae2d84a2673d482a99082e0e429eba45b19da088ad707c1ea541d663c6f7d6b8a45f06d99381e309b44cac6737ad144d22e5d1726e1aa7960e5370a5deae6b1abb45c582e146c9946a2b5632006654c9361c84a527b0b3cc96d236377adeb73a57757125bdc85c16aaad9484e2f4ce907c629845acb232663d303b9af845ce5356f2ca32b3cb0b85e93cdeb63a8bb464ea2cf9539ce399ed6d6cf65b2c62a0f2c36a841848be124aaf7645c939d0c6b2175e6ae59d56a31c77412e856cdbd2085aaac42eb16e6543be6b34a3073887b31306da325ad9883e19732375355294a8b6cdeeb19eb9b12eb398f4c1c9dc50d555a7ac28a595b1baa983b1ef7ce4a2c1914b9366ba298b57384b748c9329b931635f27ce718b20a5a9784c99283aada05cc43e73816539b46eaa6735c0e379e387ae71243115c28d9b20c72aa8756560a733a31337c9969c1ac90d52a49b25a4ed4b5b152c2d629ce935569b98f3be1651e58a5709829a92b9af755b297cb78cd0d5c1ad62e3273e6e49e545b6344362b621ab9ce356ad89926b09e209aa9ce839b262e2e7358f835ede4d518c6306d2aad44ae63de89c6103a24c422c65b6525b67082d10a721b74d8f6f1905ad4cb3e2c46e4e5deaf8ce777496f7912aa45c98a18d7adf55b5ef8b54f62ab07c5d09b99285ecc7ae6c4b27732dc98b20d8ae14549cea38ccbbe49b31eb5c1785dd8ebc14b7ba2a3e9ea61cccbb5747218a7998a63a1975d925956f8e1f0632eca3211956cd6524c651e983ab26b66b945a544f0aa41706aa13ac5776619b7dca972d18aac94b422d4acf68adb0bd0136c8668464b9a9aa734cc921917322fd36899a98c739cbb4dd75e16f95ae99a1b143535cb254a2a9484e2b44638a31d192e6d5c98a5aa28554ce41a78b2593baef47464a4b22d9de1b4ce4a52a71644b655def9226e99de97b6357d5948d6ac6d1ecab90e7d7156dd6baca15541c72aa4d859b28ae18565e97731273230d52649acf28ce396bf70add583a8ee82dcdb3dc986611c39288c6aba3a6d8ea71a21ceba65882d3153d68cd5ea62a727c26e94d8d8b5e96b934b1e8e539306e34f6516b7f1e8832366adcc3c9ed6a9d53ae2e9ba6e5a1ac546d099913d397821a8e6adf752dee632ea6ceafb49d17c61384470b2a13a2d4f531493c234b3e2d81e2ca9653c960f6aab47b63484e188b9eba52d52421353a53751b7a352d83b4992d54a4ea5aa6e9c18228e52b6c694bb9359df4da3e8c96672625f19b18e8362e62573a25efb9e092ddd3946aa546916be7a83a54242b35b23e5a56553e57db97371d3052f1e84db28cd09646128cc9195e8a81591624e95c9f543d4d8d66d7ca548a1d3451155c1ce529b49d79673ecb7aa9152a6e9be13b4e0553dee9a652309f68c9636494872e247c5ef6c590926524cd58331ae83dcb519f67ca78a412784a716c596be356686335d88985256890b543d7382ef4905d4458ec4b5f34be2d749ce9bd5383d2d93ad56b6ae762956e2aabaa095adda7194d522927317964630ba972b4a245b19273d11baa72734739b573bb6cca3a509b64b5c5919be348566c3356da218a6cd736c9af89250b418e94e327be4f6529762d6f8d1c78b54e7ba66a59aeab21694d6c551684ca0b79e92aaeb149d548bdee5c9d3342b32b6918ea0ca31a6e3a0f9b24d652b38cdeb7ca0fac3528c12d7c22f946edc4170ac14fa310a6b1909b8f583e307394f5a96e9bde24324a8c2385bd397d61454e57a52517258b4c95244df1355919c8b583a2e761d385dd042cca95e0c8c26a6c8cc7a50dacd5835176931ecb996c432f5b31904a65073232825af94eea8a5348ae327a20f8c5eeabe2c81df03d2575bcec4c14f8ca118d7332921344aee7c60565b0b6bdf5aa6b14ae2d4d62d8352d8ce2d74d9054129515708a1d29da4d8ce0c65116559b882d69536b36b16d9b62e6e9669bb7976a2943e0e7dff2945b654f283c1ec934ce8ba4e6361044dcd8c1ee841b09c6507b90e4b96f5359683dad5d930646b082a3074dce95d2b6528fa4dce839837e1325d14e845d55d9128c150a2d8c4d60e6a18da7151ad1966b9efebdf67398d9c64c93d1579dfb5ceaf56927e4612ba4eb7d215a32c663d6981a135c5174d9b465eb86d1107392b7d27795d918826f9dd706ca87741f3bceee8494b736d25b24e7c132ac98e8c5e922e70541d07be91b3ab3322f752af8851ae8c5545c9c97bee95a99394213519d4542a7a31ec6c9557356e5cd088c95b9d571a39ad83d6e739f69b4a9abe8db4d1ac3b32b5dca5ba2d63a745a5699bef553e0d951507ce8a85a94752508ae737c32f5bde86bf4d9be0b4be2d8dfad339f4831d96c1887bf32bc54aa25d371e4d69e51745c7343736d60d3cc74965cf8322d749d763ea95c5b15b5aa5c62fa54f47bd715dab396daab24b45c1f0719cc2354f55612dd211745c87ce458b56f739eb9bdca65657aa5a35b1d5cb24e9a2cd8b9f47c56d74a2fbb24ca5e0e82daf7be6bdaa92a296b7c53453a2accd8f4211296232891ae85d71a3a4a63270b41919ba35a4d957b20b8d14e86174d1f10a51b3939aea326f94a76927c89bdb19394984aa5b992bc12716bef0c3daa736f0c6aaa7523474d8984cf27b1754be70cc1cc5bdf1ebdb7846d1bba918c10f840f0 [2505,2928] [])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked12 : words 12 = cells12 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells13 : ℕ × ℕ :=
  (decodeCompact 30 0x945d364107a29cc835716c192831d084e518c5cb9decc8258ca58cd839f066a07c3dce5e5cf751928d5ed74e2f7cad3a21e97ba0e9dcf45c24d4ccce5c1cd9ad2a8c16f92dae89a578ee4f636cbd4e13e566f9564bb3d6b8be2a626ac8c6922c94d639ef79d1063eb39b2ce83e707a5c6755098c59a63e925a5eea35ecc21da8b5549b9513c4eb93dbb8b96b636b773df29b5ac942118f207b3d75c1a515aaebbc5688320f832755b62d635cc9323a4ddb0bcdfa99a735d94463d917da52b55506e9133d6135db303caee649b19615497d3179db2535f26cdd46d6aebdda852a2b946ef5d1b4652898ba477c67174a573b174c324875a4f3b236655298b197d4911961b3b34a87b5329356f81e4b9bdd1c466c4c914d4dcd88db66c669ad9722b9896b9c87560d6c9ae62cf0511551f5147c6ccab073a4e1395de9bd5ae949ef1c69c8ba736452e72d6a53e4ba5a7ab3d819b270951907c1558c9ae84ad48464eb56c764db54cdaa71e6ead9d0b5e919bda7a4e319c62f33d6f0a53393170c8e8c5cd4dacd2f3a599b5a6d7322d4c58c5be0c746098c22f6e9514226c9c6278aece7362f9cdcd9340c5d516ad6179b2adace105bab3b42777c34983b3379310a1ecd7c1cecba6daae34bc9965e62cad61193e6d5b2738e6297b52d9c14ab64ee6d16a7a553c365483cd05520d9ca99754493a5906bd736e052451cdc25cd6b22dcb2717399931109899fb626487d194c45337be13a8a75b526e829728bb92b3e5134a10745f4961c69a608a3e44e468e7c630b2dd2549cd84153d329195d519c1ad9ba7d8c9cd8c68b83e5499e2a49e2b84a3314a0e7f5f2732115b2eedb67a93a921d1f57d66faba0abb9ec6a5328d9b265ad763273646308c5677ae928564563dd56bd9763a0e8ca2d7b9f4651cf6dd6b7be3ab69ce85f285adefdb94f3bd275d249a1d6a64e7672ea88b5d16d16c4416f844cf9c6f57c26a8b6906b9689e1126c8edb3f458c56a93251539ed74e5383e504372d951ea851f283a857d5f1239cda41b2765b26c1dc24e8f73b318c1af899d264ab24b4ab8e0a8694b1cb9b8a9b0634eec65a8c7ca47a5258845747316da4a138cdab64594bcee97d26e735e67a5716b9d6b6608a4577a5eb55c14b4a6299ddd27c956a9ef391a2e523ad729a989e8c6560573dee5be168c66e6c670ac70e82954659716ca9364a33ad1f98bad364dd273ab58422babaf59c368b462daceb2aad0f8b52f8ad8dc29a98cd8f5d98f851eb4c188c1235639f0b2dd29b508b52cd73a4f6c632ca973a4e2783dcd4d116832664c69563d986a9ea5d2ce7c2eab49933beb86af3b9ddd38c0ec4598e9cb122c1eb51a6e5566eaaa787cd328bdb173dcf6c5acb4a673aa197c8f272e4d6bd0d82ef264e34ba2457b3114b1e783f907ba358bcb07ca45a9313835d1743108cdae2ca0fac1b0a2dd66ce6e7aa6c54e4ec9e8db26b0645f3d4b2e3cced659457de2e83690be91a86dc5c1ee95b4e88b71693d156c6b0752ca7c28bb3f6b946b14c9cc540ca8ce1185b348be8e3d16d8c9516ded166e086b2568becab5228c459053a7985ead6e8ee645cf8c0698426b7b95189e7a7c9eb9b695625d89c5cf73e9472a55acd4ba350d77871539f84ba148e2856398e7b4b87b63372a735ce30ab9f47de715c5909622e8c5f66d1d75c955531b58a50f91a316d22f8197586150a4aee622ec63c9464cf9799f8ab5305b5acba6b55d16f8adef82de96def094963a39e99c9cd721e5822ca8da4dbb9746c9d46b5ac83967fb1b182dd38b2516c2475d2d194f4b6420e941d09cf142b273942109259193dcd6d5cb6ad6bb4a916b1947c26c7ae3375f498d1f4736fa7524f4ee8d94110716957416fbc9c9539d175d11b628f5b643ae60d542338ce5093e8d9aa648b98f4e1b7856ce7cdf56be1722650bc0f0941cd7ca10abaf895a8f348f3bc2d86ba536b5ec94b1173dc84b2489318e3b9b3aa6919b58d7c251aa0efbd1766ba0cabcf85c5a9a9750bcd14d9ab454e8c52255615cd946ec74a2c95a39852545b60c63a0ec42726ce50545aa4be4894a348d59a64eb3a59f3941e6be62d8b9089518d3423449a386a92d7dcce5c65492a4f5995ea3deebd18f7ad29e3dcf4c84d9d213652e523aae83a719d4c85562da020ebcd12a48cba2ed223230fd974da9cb832afa598d830ef5c916842e88456743e48b01acbc5947c65aa5536b3dcf419e9c25ad9cf527a20e9d3368ea707a9d2ba54bc41385a5cdad2d1a55cd8ad4c8a23175629b3a4d651c88d8ed1cd6e83dd075e1394dee8c872a3bcea514f92a26932af4a54b9c33082e54ad6498be34ab22d74615abeb7c6d0ca3e0fb26ecc51b68bdec63daeab146829cd5a1ebb5dc89568b45d4482a317be88831734aa6d8ca397cd6e94ecf6ae09695ed5560e4bafc6ca935b6915c2694d1ad6de3572eaf6ae2c6418d1b5fb542528c6b4320ac949f092e2cc33c9aa2afdce90aa65674eb18461383a8b4b2b59994e8d5ef6b2c86b6ad952548456c84ab1a44efb3d36c1e67935b86c2b47bdad86d7c5c64abc6937aa03c4a16945d592596a1e95721115c29482e6ea2f188ce716b9c9ac9d46522b726f69be0bac6879a94a8b2354c153c21a7529318d0f68420fcbd4f8ca3294312841c7ada948a610839c9b61d3b41ba45193ece6d735dc64df184e4d7754d9d1f366207b39739d1d07d72ea5b298be6a845937264c8374b8c2388b251aa9f3995524254bbbdb133dad8c9f98c21094dce5c9d25c4f2d41ca640ccb35545cab28c274b4a717a9a8bd64c839af726e9735526b0b342df0628c976a17bf1787a76c8eea9955dbacec896a79a4a458553173a2f7ea78bc1f1b32889b970ad737840e88322d7616a7be6e5a9b3956745514d556707c29182e8d6b1ac7358fcae4b7a651925d37c9d27dad16291542554330d55b9d6762ab85e0c6a9cd4c2538e450732b58ceb4836768b7e6bba1044232851b3ac9b689dafbb9f86ee9294e097472d84a506ddd05b65143d8d8aa53b5652b524e925ec7d1732b62595aef7d4f0641b65dd7a9a9078a63173633839ce95a944d532655eb9599c759b22e6a4a7188aa1cda29a69e14e8d4b9e65f0b15976d2ada19c8839eabc60c65a6a9b6b74bd3093dd3f317293937641a9c39d18a2705d9ed55dd795a0b8b5908420f5c8a7742d15c1b06bb525cdb0645f07414f521d1bd66c7c96bab63193587745b874f31cd2334523052e0f7ba0ba49b466230b2e8f7cf507221b8ee8e7ceab7ceae7a5ecfdf455b1f3ad3daa31fa8b8fa741906e24b8a648541736b26c9db088c30e9474d94c538b6717c9ec9272e8ca6fa31b65d52d95e71845ac7566973d7183dac7c3309c1f19ba177c651a56ca7b264329d384a08ba5747bab8c2a2ecd1914b2926c32eb362b5b609ba28889ad5656888326e535b272a329c12e8524f2d20da4e6caba4a5ad36725326d9f97e9716ce968d2305b27a7d1b9339886564f84a67635b4daa947515463259829ea833d52b6b65563764bd17cd92350ec9b6aacb9f62a5524c11d89e738cdd054fb474217935ef7bdcdc55b03b28aa390dab5f1a2a92 [713,1630,3266] [33,697], decodeCompact 30 0x65a4b940f69c6309d1ee84d90ad6d40c1ae9be2f8af48a41d372eb182a175c18b7d26f63a5483931ac15974a53645b4831b1b921594a94a99aa1c0d684552bcd863c5af948e68be517a991741f0d429772555b28ab6c22e95588a422e835ea74fb0acaeffe22f8ae51aa5ea951d73c5cfaddefb2a0e525534c64c73d92842b09cdee5ae4fb2d516456d9a65353e6e95ecb7f0e57d1f2be236b26ebb62a79426a7c515b536a4a209b4a5364e4c94ef09ade53be37945f2cb2327b274846355d96f83575b3daaea2ce5d2755b52bacdb2d3e0d47129b52726c96c839aea427864df0731608b25c8be4bb498a3b6328baa46de07989f372a175396b75979641596cd6f546ae64e2f7d21266653ac1b0945b17a5b18ba505ae306c212625ef63e8dbd1aed39d15cb10d35ee7bef064e10dab2c9ceaf6c2cf5b56c7ae336b6b09ced4359507da2c432144625a8c230b52136dd94ac695639d65c26a1428d75acf4beec7328cbde37b3e118c5ee949cf8acf37c6118df128d5708a90c9cd91dcb30936917920b4c6d58322b5c1b3baaacd55f4b4e4ae92f393a8dbb70c9daae71e5352d5382daa9ce16655378e7133a5ce9c5767364e8522839672917937cdcb8ba906b96bd44b179d97ab6ae5b5ec8b9284292a5bee97d5f4636d66c956a92b34b95284598653525498b95a876b6b594a0baa64cc348d9c608846b0ae1799ae2fa412da51ed8cd168a1f57f21492e3084e1a8cd695ed4a6367574a1986332821eb7a1efbd2737cdec2d2b47e2905c30845a897bbb6545ced45ec86d6e4b274a4d70d725763d916ce1384db5ac911a472c83e7673d9aa464f93a4a6b9544c9ae75e687cdad8f58c8c6897b0eeaa0e99c60f939f1759eb9b1b1a55ae835909cd71bb1cc642f35d2af6422a7721253e6cb28ceaaad09e22d736735c6109c63a09eee852af731cd7d9f89b4d273a1793a588516e9596a9419ea5650a5ac954974865f18d12c956196d4b2c52bcc31e77bd717d60e6c2ea8aecc4c9f5734edb5a3173ae98522f8224ccd18ad5d6e34d91722307b6d09d2c8a51d07a98993317941f68af766dd8b5a17075e7095e8c7520a8aa783adab592b1c9a6f7550dbbe2e719918cb18c62ca63b0c7b2158e0cf542495490e72f08ab53061e935e2319da9b6b9b5abe9152651a412f52da8861f44a2ba94dc95c19db3518655f292a7163a16c35ec938cc92e2c5c5f074331b82cc6c9325a56c73e518b1f1ac636ab66f935cd841ac9c2d28d72baadd2531aea516f936ab85ab473d57abe2e7756e961d075ace94e32bca12ab6b4b56288299c2e5b08be0e7ad1283e2ec2d4c8532e8baea44efd741694b5345d5f08ae285c99a6c58d75dd185132cc6166be346d598866798bd4c83aec5d5e77410b92ea78b9ef95931ae1d34c1d0b0d69b6ded951b79b8b29c5486d2f474db2ad26e5ba6e5a58974994525bd6c5cfa45678522c6c1d26d4eb546336d52f72dd1a4ec45a5b2ac274aaeac9f3805a9ef43a6fb4611659537673698eb14caf739d777c1785a5766ba0e6b633645b03c2175c9883c4b1c1993a3af23baf084a75976cc7a9ed63dd8542b8a6a3096aafcb9c59b61195accad24c24130724ce4ce0c9be66a4572cde629c2f1734efcd2526aa11640b78468d939d1735b1ab60e7def2b2f2c7c17761a357b8f69b1af94ff2b354a649ce6163db3671a46c79d1517cdd18d19b92f1b34db36326743b6ebc1f3cce3051a95445ac5de6d6cccbab52f7bdf87c20c9e18f7d929791914a5b042e3b4566f9dded35db2a2e6a341cf64e2d7319b6c9546d9905522d7cb1251f5674a4d9f0f75472368d4e83db5bbdf48de6d6b1d76b5cdbd52c9ea95ab625a1d108418f645d1b52d77bd6d73e0f749cd945147c9d38d24d6d5cf55a70622b1a25a9a55b1ed18db5e33a9298a1e72a2e508b9b09a970db4686d2d55366dcae0164b508cdcd8ce3464a52a455823e869ad93d29b17428d7b6917de4f8463b9d230bc6898c96b7a9e9aa38e5312ecc4f14cdd29b64ea51d19c2597ba4d62a935bdd361610756fbca9709c64f741d59b66d454b4bae26442714ba716425173e551be2dbd70d8adb2bd0d06654b94cbd8399c452a99c196535b19a1d24d14c8d23694a1a69e559c18d93debb58255ce6e4d6af6c4a983ce7929b3451d1aceaf845ac94a333c2b56d5ec8c217745f09c4a7556ca946cc9ae99ac3966baadab42dca74d7ba2b9e10c6ca198c26a8c55a650d0840cd9e5d25ba0c6b6f581dfdcbd978b58b92a2a9d8d1836b33b950a66563c98b7e23b7d2485e2aea4e0f85e2ebedf4be6337c9cc951ef9a1b0640aa8ce2eb4a0d2bd4a5e5759b1b04ad279aa8b3ae34735b39a5354bdd196d835ae6cfadecbaa0c55a29a3a8c742d3bb1568b30c5c5dbb2d51855554be10441c99d0eec4b2aac2da7b9f8dbcf263df473a359cb35916387d731c5ab673ed85b8b6ac1daa4d919c5af5b26cdce9033dac855ef4c2f39c1afbc4ee3616f91e707c20c3cbb39ce16b392b5d2ea6c6b1a5215b362b6a2b2ec6087360f7e1fc5c6f1842af73cf16c4efa3c947ba1d5b9e793e1674981a64689430ba3a1059e6f7220a7a20d8522d6e1ce7b88d79e12a3e18a5ab36c2afc3d167332d93dd2645cf7b9f62aecb9daafcb69581aa184d75bd2517caf79b951b28ea3e5ee6da8c7322c8d5366594f74155a39725edf18cb0c842197b26bbc6459b1298c2511d21a4bf6a6ba288d9f4655957364c4c796cb9d37c2b3841c85ce329c5931c20bcb6737bdd163553632936f271b4aaa63290631b77b92b9c75371970d4d7252d6fb55e9a5a93ad10b6b24f791d15e132cd96da3df35d5f27d1d5b29cc736308b9b59a12c6b9ef6458e952ad72d725b2f771d8753971acf10b4d3673e6eb4a1672e0d7b1538ce115cc0fab2145c60eb4ab2a568e55a67ada969cdf67b68e6aad364a4f6be2e5c1d974bb26d2cf8358c6ddc3cb151741909152b93b1554e2e59e2e695ad8cdac93e1ccbe703193643dec9b9104c5d45d5d3ac5cc6b5c65edada3e177ba335b0d46a9b29b12b749cc9cd90bca9965d568524a8d21a6c5ea9d1ad6467773a348e555753327b632724b186a069496fbc9d3720928deab836cd43d804c1345c0afab9dd829b273aca95e337ba4d9c3115524ead974c56d324a576a251b5a7c53a536caa974a95dd9557adf0954555c2abb52f5d5150746d09c60a3ab06ab5485d1d38c6b29c5f56c9ea732329c3535468fa427a951ec6dd3461172746b1999f6ac58c539e479ee96c1b8d3a07c1de6956466ae34d49b3932954a50e4beb6bb5ba5f1f5a36b27d94f449d0636b45d6548416f9da32456715254e9ce8b639947515461eaf88e8c72115a4a6c5ba566428b51a549bad25c57d7d6098da2f72652845ce9d5924befe5c6f272d37e615679aa98367183ef26a5efc458fac9ed9b87170deaaf18ea3ded719cfa3a8dbbe0c72eaf855b073d6a9a5646c9c872a514a1cd5ce8aa5216ec62e92e2e5a1059b1b1216ab73f2b345d05464ebbe32689b36438d8c6346c96ea3934e4251649f06cee8fc9e95a4f55d9b52c1f35339084994ec62b93a106baf35c2c8 [532,773,1645,2698] [1203,1233])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked13 : words 13 = cells13 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells14 : ℕ × ℕ :=
  (decodeCompact 30 0x64f137a114555737420e555f48d5905914e6be74a52364da157b68d5a53094ded6cace66724951b291eec52a93656d234b696ae715276c6a616aa995959cc73510ac1958517b7d68fbc9eb9d289a25aea2f0babd5391fb4999954d5d154a919466d342a74e1ef3518bbc54b9458b1b60dc114bba56b9618ea76107460c64e6973dce6ca6e64f6a8b8c3e3e8baba2f93f0f8450e755e85c2d59d66c7c9f47c8b0a1a8d3cd499dd957dd0b8420e7b9d48c912cadd27924f72fabcdaef936078316d5b5ee541b5abe6b62133c669044b304ba535e5aca40d15456f4e13263e68a4e769b56e53e6e83daf4ba141aeb57bcccdd2ccf564f84233636087be375bdd2d3256646f4a44e863590966d094779635abb56554ca709450c8fdacac26fcb2b14a62a63894b4f4e3a9796c5c79b24c9526c8422e4d936ad631b3926349a664c516c212dd5c92322782b2a7d96484a51ab54c9aad34c242ca5db9b6f15add3c46acb272b845b47d3289ca558c24a7b736dbd0e93e334d673d4d0acb1115ca02835335c1979a96c7b2d88938e7d5f2a52ab2da14929cb4e9d354e4f8f9d5a2cd19ca6e3b0f1845b54b60d74ec86b1ea835ea5acb09ce8d8c14a721f1ac9469ba749bdf9a36339465182a2d8e14a83e266488eb3269545cf7add54aaef6bd953b21662a2c4c6ef6d61284658a419283eecabaaea3db1a5e2ad37127e18c9bd8f4bed1aece75d22eaddd49b23063e0b5a6ae7aa31859eb82d966d56e7b634a2e3012a136460934a8bad78f9b6556aa039ba19bc1957a61283ad483da86da709ca1cb2ee37cb127b66c6b9ad9b2b574a2c5b9936bd938a6f43394e942b46cdce9476ea36932e5d56ceae3bea87cded4391483ecd725d49c176cae596aed26d2ea740ed942558a6678be2f9baef7de6e84decb35967ba92b2a8c6e1ac5b6b48b88f5324daca5793de771630b5aafc55906aa4dbc62f831cd8d2b88b96a24d93649f17432b2ca2c9d9557c95093596730efbaf51b36cb64567b41ed626264ad5084253bd1b7bb5917364ca3a52bcd713cb705ce583c5b5b3456652385b72b73ed02bded7bdb1641c93cdcabc4a74da302b2b3839b65ae947eb2b7298f84a2d74576419f38c67193d305aa537ad52955cc6b67593e30962088beb2bb20e9a631a432f5468f645328be578cdd86b92e4d5b6a1d6b9cd729b27792e777be877ad6e5d1f081df28474cd75af6da0e8e2cca51f1845d95dd928ddd7356907460f6d2559c9d05bdee4350cbc14a6c96df36afbc0d55c5c96296696ded9b295d2dee51eeb9988f939d5af1d0d466e8e24b556529beaa83d8d7c47282e9264617ab75463def4b84b936119b6513b5eca996c456f199273622347c1938ad028d5f46be102b1ec4b90d6517645dd9b55a56bcf19358aadac96360c8ad2dc2ced44df38e96e53e35345748ae8dba64b65a14b31ea5b52fada568be30456916b5cd8619474e095ad6e4ba8e845ea8b1316b15094ab19c60c92dec7a5f3a310d635b35429c78a8e4516f9420e955b081d4c6c16fbc10e736e96318b6416f6b25141e6b3a56c8c2167c1b1745ca64d947c132a1dd26c22c549135e1ec6571b4bdcc6265d62aa84ba0b4d3197ad23bad12a4d7e7aa8d8ba6d645b084ef53d58eac269845ab9c9717ca9274dec8cd199a1ee6c570a4e9e9dde993f27ac1758166893d4fc6a7142a6f7368f83a85732f04d1d09eecda2b7485e717ae2c8cdd294d8c84d717da2da598de412d3d18a4d1925badba3a9088dafa53b66be2b52d2d5bd946b615c35ae8564f721afc3690bc2724ce696358f8c671baa706312e5421a5598f42e69246064493b7ea527da5699a166a58f322155156d7baae5ce109bdee9dd3391a0a53e2c6520bb2a17732468a1767cef1b46bbccd928ceef872b6639827be11a4538c51d2746ae75ceed522e649cd4c52b8ca529499272e305c213a5eb07460a465934cead867d9958e77bdcf93ecc8216d5ba0f55197735b434acfc560bb15d07c20a591c87bc126c19872d8c55d72b44b25aa2f83db0cb58d641b1ebe5079fef93d8d63594645f09beb17b28a71dce6d5f95bec47c26e53dee7adee7d2697cf332a293716cb6bcc981a356b9529c1947bdf19668faa61369a5573b34a3a537de759d22a8424f69ead97d8ea3e97c4d678baf604d4fac20f731b57beced471574675a9a3184655bde6e996d68a63464656665ab5b713ab9c6b3ecd8aad74426b7c0ee71b2c59674aa12d62ad170dcb5ae714c9eecb4c86b6ae6c7f57c0cfdadcf9e9ef5468f5a9f4c3254bba697b9107c98da32ab9620e542599a1706373b722ea732aea1e8c72d686a59103a2c72e03685d5a61f1696717a2505c6e43e6318ca4d5d68879ef37558e84dac6c5d7326916bdac93db17aad0b35ce746178b16642dc995a147de937c1f08a6af66e6c4ca72932136b9ab6de3089e32ab2ab74a0a8564ecb9b87d692a4ad97c9d565a71a9a72451b2545878c6729aed88414e651099c673cd9fa7bd727492c8325a4c6ca536b08452b4b5ca7c2d55494a92d31bdf7663731b31f1755d1722466b610646af73239844af8a48caaf173b73123e38685afdb5cd751a95ce309334a53632868ec7da306d23095dce54eee919cc3466c9d613926b5845d25c60ec40f3549d3725d36c1968aa70a462793a529921391cf8aa6af7da295acf05cdb49b28ea3e478c10f9ba2b9f6349ad8b641b612e85a4a2b5496984112a5190845ed2b63871dd67ca0f7b16c8c252646efc46905c28f7522ba3259a41546624aa520c94ef3946b6ab56d739af8c1ae6bdce86114ac5cc6ae408b5c97c20dbba11b356f6a8fa7624ca9e30a3a918495763f929ce33542465e58d9a4f07496e732b084211cb26f742945b62db41d3ce9ad438ef9c9aebda706c1a9f2a969432a45c53cc6b56d26e858ea3b64fde94d8a1b09d9fa5d9947c5b81b5db945d06bdf5646127bad39be151ce2f8c2cc8e5ea7b912632cd64af46365883b4b9ced54b626856cd7d2955366daeab5a6df7a32ae62a0b6cd6f551f65bd37b5652e420275afc89a4c9c11264e0c8258dae22f9ab0c7a89369e919b70e825cd8d892b59109c2948be4d941d17ca4f6d0f383a1574990935ab6526eab9f184df18431685a9383acf522e8cadeb9128e750f44b16db9d8a9eb1661634627b45271292271b31529ca7459e136bf556262a5c216a1df081d92ac493bde0d938ef9b62dcccec53e115de349c2159cd695ddae4ced043913be5c674dc8aca16d38f16c22c3cdb1dd179851883c9aec770d44d742e2e27be507a68d54571b4536969b87b99141ef23d4d094b0c6b6b08bd92dcace9b1ef5b92a12554a464f55a0a979537ab93bd510891d78dad0c5d895bea18ca928bce994273a37706c9af5b9450c9b24464aab6af9be4aa3ad2abf757d6118c29c955f45a60caba6ebba8b7a9f76e1098bf0c4be664664d9c216badc8bbd0e3ad89c52f47b5f184db38233aabd08749557ad8c9597153d6d61ecfb39e96aea9631b162d1394e727528c6498f815f1531f19ca8e842ca5acf565cef627cc3b4f09b597445324510c356947bdd18d654bb2cdecd09 [1138,1793,2082,3227] [775,1505,1634,1753,2184], decodeCompact 30 0x5c2c88c12e2ba2f6c10d825d88c93092e386b1b7321107322844e108697c9a2297b6274c2358a2959360b9b6085b1cf7bd8a72af2731ab52d8c445f83e393a2a7664df58be0f5296f892ce7c64e8c97875145dc9cf64d72a2a6c6c2729a9b593de8432d4cadea7bdb146552aa778c4a28625d164f366dd8f4acaa6370b82dd86ca12836508c18e765d47becd6c26d5bacc9468c529107334da99d88c9ebc3b3a5bdaead2b499ce8a3e93a59098e56a7be517a1ea5c501b128dca2956a5954c2f58df37571ef8c5f3849f3026cf70eb21c9d19321b7ba36835ae6d590649ed4d6e9922637adb0ace0c6d62e9450763f90a2feb5bdcaa462f2c60d4d7346b6496c68b32dcab3d5274e8c49a535562a4b64b6ba4854dcc8399492e4c8c60c8c5dcc5176541ea5d1278db0e6ba917d5b26c28a8522593d11ab0fa8bea3bc1f374ace6ba9155691db3107c96d6b656a4d8d7c9f0469d4ada4f4c6f393a89a45ea6498e9518c8a7125b2d5549ec9c1327d193645ee934acbbe6f956ed9c24a9364e6c20cb19d353e34d5558834515c64d8aab094575959977b9d7c2f516d9906264bb420b8b1978c4eea4daa4de3181a9192eb1bce908c9f85cdd493a51b2e6e9c9d144e6b9bdcc8cd31bb166d32cfa4eac73ef7746b8a412e4c56f9e2364c2ce7ee328bdb1db21283e6b9314e84213bc1ae569ac629ee92ef193f2f6364d7ba567314f4c5ed856477e2f55d5e65458f6c6079a9f2239d78c1b39b5f6a39686d5bd8aa2e8ba505c5533a5a152730bd155ad990b4ac71c1c9ab90f652ad799c77bdf102aaf4390d6b295d41f46c21173cca869496b16e6e1336c1e73cf588e22c691b583631a35aa9b3a675d6f89a1852deab49663b24c1c9d05bcf4752318d675ac62f6b5ed6ca449b57192daf718ed956b05b2cca65f591514a36c99c626c5e8dac68d85d1154b074b94e8592b7928ab6312255c183a4c631ca932d17c6d0ac26a446087ba8d4c3999b971771b673f0f935949d10e5b26fc31d2929bacb9ce83e70628cd33e0aa455bbc2527629b54dc962d912d23b485b47d14edd1943424f9d2989b6a75b69692dce7b1ccb3e9084dce65a909aef09226e4c64b6da31da5749c9ed7be2eab9516a72f8d6595a9f095acb5b5ba7ae0ed3e506521174cb55e1cb6be6a7d9ef54a4e542d48c1a67b570c45f463bd33ca1294a8583a0bbb6edeb5aca45d083e293b9f9655774b9965366a442569bcb264a5159e9263051c491443e707d559aaa9e4524eab96f9a22f4ed355c0909ad91c28ac2aa2a8bdb09c2507423762a0b8d1978fe9651d6f7b1d08a63143a3092b0c649d0bd195ba5d1640f08b9ef63136661b7b65518b2b49a2bb8c5ac8c9248ca7535e9072aee82bac8d1d29bd4aa560f919ca8addc43d4973373c35cd9468e84fb4ab22f6368f7ce528bad3845d3ac1b1836654de35e9df264547930f86d65074e334c634ab0ae5af2d8c68f6aecd8414f94d8a9b92a5d312ab5936bdef9bace6ce8f71a526ad10b52ed53e6dc294e841ecc4a93925b084b1e52e32a3eb38c150c50736dc57bb2b569e2ca36128baef946f53c1b5559aaae215845f395e55a39478557aa2a31462b0d4e92653296164cbc9b06ba6c93adc6ca6c832b07c1b19ce335e55064d2e51ab39ad315a62e8c5b990a905aacaacef282975ad2956a18f645e67470d6bd707c671ba212942ab6baf26c593a3a078c1316ad518dd8d551f373e784b9ac64a4772631fb90d8c9b28c6989c58cc1da6839327bd0c7bef18c18da5692aca6c6b1353518b81eb8839924af52748cf3b26753e8eb464fac5b59c328166899d5cd8ae118a6497b58b5b1ef9ea348559195eea5b2cdad1394c58f7adeb36e29639976b2956b22bb420e8b911bbdb4abdffab1ca5722fad6319c1ce71ed27ce708c18bcada794210a4f48c9c77922f64d1d66aa67829b371658825117b5a97c5509bdeeb4e4e92aadab1b5c522e9370fcd4efb512c4bd4f35da9cc60b3397452a6c3ce0dbe22e8662685b8f9ba85431b1c27184cf13a49909a3bbbce299aa31d6250b4d6d62a4e6556e940f465b05731b1989959a9ca7be8e445ccbb5917c28fa44f7bd9f473d566d5cbcbccdb3e84939cc5ad297be9483a456510c941664c5898d10d93fcdd4d6c94d5133a36329ae6c5b1a911471a0f753364a6e694d792dd675296d9b511ab67685d53945938412ecde6a95690ac5d39b5eface1162d0f543717e5d082e8a93e275bd9345b11639b3bd1e9a3ac89aa6e652eb555906c5b26aa8ebc1099c56e5c64fb448b539cf7b9cd96a36a4653c29d35d1f65a5f18c607b9deda4657643518bd717d192649344260e752cecb64c9b5f1832b1a3970bb96d9ce666419562a4e5adeeae18f72167a3d4cab68ead6c534b31a65f44b1e98a29975dd8ebe08835f26a9a39ce6c321ee8c21985d926cd758b6725c5168552f9268c75a739220b945ae7460c732899cf106628c5c5687436f4a608899ab7aa31ccdb4629b3c168dc524fbaa708c2906ba92ab6ac73113749937e54f73b905c68db35eb6b7076ca5243216945f544317842589320b741cebaeb76ad507aa515450d6be4c65a748c9cca3d6ebb673bd245ad1264d68a79d107568db3af2ad6cd9463073a4685aae79e0f69b769ad98abd0f44aaa335af7d5ecacd32440b59566f4e22a59dd5842897a9575d2a943ad97c0917c2907b9b1b362e8d595ba5317a51756273dc61371de77ad716320d6c1c7942b2a21728a9d7a26e96a1ca6c9b48366a805c86aa30dbb4b86211cc22cb1eeaa6ad2829e7a2a0fca1e884e32731f1bc5ad829546554cc49ed731d3b4a37656f7a512fd52754a8ee825117a67692e90d25cdb3ac99b249b5265aadf57cd735bab33ce9495d8995170495f36622d6aa2d9ba783cd69545937b9b7ac9b48b212749af7a5d192dc9539d08cf4e6b2105ae74831a4d28ad739f7bd1f36c9d08c1f6465f0546128c2d395aad746f0a4dd54c5ea8aa2f93994f432d83d6c74192c55f373e16a35f04a59b989f3845ef9cd928d12883acf699f252ecbac183651b68e65a74d346c1f573df18c5b23e1f24e1af9c1c97c20eb452d8a5cd9be8a6c5ec7bdf16a6948514993a38529739c272b419153eede41d3bd22c4aa2f841706b9ceaa676728cf636eb938ee7a9ce52a4c8cea95a244860728c2b08ad91649896c54d83d508396c9a175be5d0b420ab1f4c7a0dc840f9759d15a549bc9b473a146c190849fc631f0ab149dbdefa350864b4ecce757ac29b4d2ea210ab5a7174d9494a519abae8c5e6bd611c3e19838ca83ed17bb2e6acc9755d4116309358faba099cecf33a506de0c70f697b6336c9cf36179ab5ec9b115941af4419b9ba92636cc49d99c3e4d9b9aba9e326c2b465eb1b2e0f7416aaca347424caa58772e34842544912c6aa55d49a8626efa21ed9dd2f9d60e841339ba8e4c618566abe4df36ceb3a2dd2cdaedb5cf1bb6ea92269a462875cd2845f7743148ca6f7df30a331a5ba948ba0a44e2b745c974e0d92a67bd2147c1727e8e8cba0885170b4d742da626b192bc994b46583c68db4bedb5276ae8d3a9212921b27c2c86ced2 [369,2321] [2602])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked14 : words 14 = cells14 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells15 : ℕ × ℕ :=
  (decodeCompact 30 0x6be8a2b58e51e148ca4ea2e5484e9274df96326d9df1d6d62b568d77b18eb9a4ad262c5ae0ea9d97d4a2e8add335a726c6cd53e8e7a8afb4613ab24c941279e168d424893670c35e664a916c2ef82bafbcaac94a2b73e727ca8cdbdb27c9b59b9b1949d08d0af6460faca1859973aca718c5ac6ba13c41cc5cce8631e4632ce45df175a0f7450fbd20864a6eeb2d664a2eaae28844b44b90c8e751448f06bd714ce7284dd0739558cbd06ceca3a9873a17274e54959336ca565d6908419333b2cc54af7bd2abad6d831cb7ad4b7b5b26ba16a52f15aa438ae3395db39caabd35afc4231941ed8d8c8b3f8e8cd6a74d988a9df844cb61df72c632b66367d6ad7da2d7c0d89624bcda0a6de538d58b7b26f43e55bbbee8a9ca93a76c266432eee6c8d3656b154cb1ac56a6d5ab64b12495ab7b1b4b31b18b6ce6415582169a5b1460293639ecad1b13b5afcba395c5e9c2ac863e2ea2a1773a4981dae84dd1639b0630aeb6a6993aaa949e7524f1742947d590532349c2529bd8a55af24bd5142a549a0ca22a2f9e56aac65555af3c8d4f841b094e8d91e0ea64d37a269434ed65710496e1bddb3a45529b28e62d90945c98a9d053deabe62e44e289d24c8514e5d2ef9be4f9d14c6c7087de65791a9f9d2a8d5f49b1f24cda74d15163db32af128438ca32b17cef0641ca5c2087c5bc9cdf6aa1af8a671aad8f843a9758866d5767da0c4396dacd557ba7689d49b3cf19b54d541637ca36a398a4c274929e5a3294a39ea84cb093cae9d988bc22eb390c826cae49a884e2d936705b1725b593dcd67639d5b162f855ad7466e939f489f89a32b2330f454e0894dbab4db4abd57a518f92ece6b6ce936567c5cb82e5ab392cab2729427c1a3ac4d2d361a281da11ac9caacacc6223394d5072e8d6bad1749d1c41749c5319a32f9f5d093a308e47052a31c35b2635358bdb462dd37c5ef8d1ef8c951cbd48abd4f741cfbe614ac2347bdf1a466542e4dbb2156b1ca9368d9169479aec33e5187d2f57ed29624a5b18b8ae2f3652bb38d884d6a732357c98e721f3629d82c19233d8c54266ec58f6a709b5ead61e13b5e28d3e107beaf5c0f795a93c2673431e7a39cb9c2ad8a48f73976d2f125c58f3c9ab8a60d82eb78498e7ca4f3ba4d7260f8b5b28613283dd474d48a4990ab2d0cc54b6d1d55c2148520c941ee6cd8c8b6297cacf745b0741919cdf254218741d393dcf8bd8a736938c5887b12a9a9aa6d6068b615ab1f58aa2a932cc83286aacca7a65594d127cdff9c18e9b5ab549b27a66f7c1b9ab9e05356a5da4fbd604ac5bad3e3170e3abca499626f642099d6d37320f63549826b25c5b1ac5d01b36e9d68fb59ee7aa4e6d9ad5bdb259e70965556e278926313cb4b54a4693972927e7c2dc19313083e33cd1927c2268424774676946162ce2e898ef6b1b594a378a1c8349f3733276320d82e2f87dcdab1687de338c26d2994f6cdf654b0a546a9842a79295293333729913354ca6aaf7d1f863a6d562716e2978359242dd88da988d24d756d851a0b84723a32374266f8a98f8a9ec849308bb1381d90c40b2a45ee6d63b681f6a2a937a5e99b5724369192dd649a3555a346a2108bd3173a4a9cdf185d70a9e72abd52848d35b4ea4c5c88de92a65ea63df9ae10bac5f6996cd5caf023c122da635b98e8aeb2a29b49d2d38a5356ba735367573a2db0cd36b9f57458a6d5d37cdce8a9ec662297d5787412183ed7529b76b5ce819916d9ed566f322d7094d3a63d8ebbd72656357ca31aa1ef3c1d5b5e8d6c1edbb9712b69a4aa947332e6ca0f9624d7ceca93dcea25b0829ceac9dc7b6348c1d0a424b8c12fa42d0b2a317326bd334ed31ee345943c4cc7be809cdb2e4186652339d2af535f885213931532d6cec4ad2949516ad7b4b62c7c6707c114ac5571aacec4e49735ee75d326b953759b290f569c6ec541ce35aac6e2b66cd2ba35ee6b12c821333622acaa6c84e0f649f57d6788ceccd30d44d56e642719a9eb7bdb47390b446ee436af75e056c8b1721cb64a0f92657aa1afa422cad2ad7457263ece8bd4b3ca939c52d7d9ec4ae4e9b8af723ab7d6abac50c6be303c1fc422566a6469c652849d7b3e335c253a29f2a419a8460f7c58e72f893ddcc90d547418f846276b62ec69f02310ed4691b4d666b28f4cdf392e2e876349c5112b527a3154345b2a688cbf61494a2ac4a12731376662fbccafbce0c7d56fa254d9c5cb9b17395e2f8c594cb232559739c92bb4a4a8ed4fc21aa64a2b6ce11736545b16f921a8a4ecec1d2f6c8ed6358e6d1ae9c9f2d41ec6399164d906318c73eea7b66b9968d8aa746325183def7ab2f4c9b235dac8356c9609023f549bd2d73ab272a29a327063e8f557697366f8596d5c4676d20f8d96f651336beef132ea7c92c4c92973a0a8e28f65a745257284616bc59264a4833b365c21879a2a5d1f8a326c7ae71541d3945d2a2d6e5568e24a0f9c2068429272dac88a65c46d6a4573cd1d45a9b359dafcd92c8c4f03ca974b24583a4d7b24d629d3acd33a366e73109be6018a5ce64de692cf06b35256cf19ca908a9b9b564c930f5442ebc35b38c64e961097be748b115bbe11b35fa73a7d6468c1b9f24c1ea74e3c62a079394a5b5b174a728cd587cdf6850f19b9b4ac6344962a742947beab5d19556709832a885590ae212a5a2f24a2d746705454d6da52bba0f7314c7c5c85b50ba498b4ba12ca0d641cd27520d725d39b8f6839506de8c2cdd19429b91d5d9bf126c1c87a62fa3e488ba0e3de8c7c290536318c4e8ad1739c529a3d2f8a96c96191566095ba6e5acb47270b5d67bdda896c24b145cd6c2317c1a94ad8e2a9e87be517b1b18b6ae8d1d58ba537c63c832486bd94b45125af0e83f0a9df118c18c52d8da9df57c9ec54a56d52957b96a6b9e6c3e1c2cdb275630526145bf6cbbe904eaa6666684d4ae84a464432c8cd8c7e4d48d590bea4283612534d194dd55c58f7bdda82db433d90b47098d18ca42b4c48ed532516c1909331731da6dc18974e69d21747b9713ca0c6baee6b3314ca17a322e7b5f1ad68c8bdf19c53a9c0f47b11276b1594ad58dad45d206a460983de96aced832a58cd867d1f6722ee3254eac3305de5f9ca546dde77dd2883e934ae6c53951a20ef9bd8ddaa6d85e2b9e88ea42a46aa6b7bef49462fa461983a5673934134d48464da5e4e4392d64b0b44a50856358d130855ee936349e632ace0d9a58e6d691cea288ea313c211a36106a6376d9b27b257b51cccc6385c52d4bdce6c9718cc8b4c1d473e4c345cecbe68a4e2e85a745ca1793e5493528861b74bdb05dd7162e54741f0cbe765598bdd030449776bdcf4524d9cab14c5f45522bc46569a1d3498d27b25a3c991442eabb7d092e6b862d4ab1eb5ba507a6306a9ac7428a6b59464a2e75269cb28c9428b741d2655f0631e999e6e8ad07caa33949b094e0dabacb4aa16b5a346a26d62d6e74b18aa2ab44275846cc9aa6f5bdf575e32729b68aa2e8ae4e631f5825198be487520f5b6566b9ae6450796e158a54b5d5696c606a26315bdd16e1ceab5ae94a56eca708bb6aace2c731f2 [1263,1809,2328,2612] [1578], decodeCompact 30 0x5cdf385a15637297122e4c1cc7adf14423beba10db51a89d07cc6eb7c56d83a8b4be91ebbd15be6fa3d375409a531725ca76cb9a884a8f9bd2f72ab35bb71926f63b1ef64e2f5bd728429073d50acd2e759d25a673549e5555538b5ac7ad4cad1e6752eabb94b4b30762a10dc17293eec5be2e956ac8bdc85c6908c53a74e2f6c212bde0fc61ea6e1703cd96aad9165eb05be63a39d0b310da44ca9c9cf942b5860ce7b22ca23a071d2582a122ddf88b6d89c149a518ebbaee9c5577a6336aaa95ad4fe59ee8560a8c2557a52f8b28bb52188c60e64df244a335a8d3629303c5f2945ee9b16d93931ad5937aceaab70d5e5338d5d4ab490595f1411e7942d67a4cd9d2ae84591631d183d787ce79b26c8ab1d199d4f2d1f9e5288ad14cb626e6bd6e6b96fcba365fe2d79a6e7b18d865af5b64f745297b653955665ee29b26108e111a3a656b24d6deb66ab51cc6905c9ee6d9505cd4d7da4a84df8ca629ad5f0949ef5e558d29865b6cf941bc7d24e9313756615ca235a3189c5d2d4bf2d2cdad946509d5acaa929ed0ceab20f63aaca458686e72759ec84575349d88b7166cfa55a5316b53295327549e8755535c1eeb5d6a8e930352cc355559c96d941d263527a46907ce7179d518a5918b61a75a6c6bd945bdc455137642116dd8c5b5ce815ad83ec8939d2bba4a9360bd4deb7cdcd5a9f7957b3561a8445766467b9a531935ee9d1bb84f15625f27ae16ddad04b56d79d778c20c735355d2ca444f78b5ed59a13ac5b96bdb9545ac7c9fa6c2ea4aa53842724ccebc5a096a62d9c1713b25760ad48c9d26b63363d1a8cdcc646724b64b662b96cb545472e6964b7d2f41ca566c64a1c76544d4e5c28a94d568cdefa55f45b870946ce142aeacdf663cd0ac2527bdb07c6f29ce38c3d197c1748adb3512307cde9aaa4b4fd8e665b36b9b46c2703ba117f251549b564e2a65dce94eeb7a7736e5299cecd8e1d8a351a7796883e326cc8e9add6da14d8418ea4a2f832bca356d8c24e2c96c59caa8566fa21d27adce83e5096a98b46c9cae509d1b2732cc7a6a98e5537b1eda490ddca7bab8b275192a5284d4d2f9493094a727be074c9d01b1cd62daa735b09d7084942e5d0b34b9ccabe2e91daf9b9b373969b2c8e82ad380a7933f8d9bdd2949926c94f75a4642d5053f8d73d575d2315e9eca22307c1d27b52a98e938369583dcf4b6338c1777be1554a4a52a6e63ef14c4f66b9f3bb27592591a52aea6646bc5925a94fa4ae974a71bcacf8c5d3432319c1cac42b48356aa4e6d7bdb68c1d04e1adb4ddb929d3ab9d1aad6f5a58c63a2f4b17262aeb8524eec9877a86d749d4b458f5ddf3b32c7ab602bb8a56c6097c9a89164e7ae7642e4bb15ac64e6e6cd9382d9473dcd40f31931d2729f69d637c25517576f2c77378d107bdd86a67e59eb1ad6349518e53faf21e165b61662e0dc9f0d9d3f79c0cb8370babacf44e30a2ab25ce0e64deca8634b50f3b6a066d9709c18e7a5f445acc6bd97a36cfc26135a1afa9eedb65ef5b9093d96f7c910b393564a534399384214a45c8bf1a3b457a5b34b744f04bfb57c973a30328c675be20c83e0c941709396d8620b6e9295d15082d0e612c7a3a915e2d18aa177cdcd84ed45aa94851d0a2672c3a0f846ef6bb0b7a9544becacd2cd2b1536d9ee44a73039326c251b32b5541524b9919b1f39b586ac1d093dce92a718cb347b5698cea79ceae769cfad9fa8e6106e1eb5c4ee6396e630cfc4e169d0f2ab9b2225ac7bb715cd30b31a77a6296c6d44ae04711b1918d795ab01be46745b4ab6f1919ceb4db4a2a137cd304c90a896197b50b73a2663da7a29792d28b7328d7ddafa26979a0d363b28d5670ca652432d17ea897be0873d9c5a9b47421375690526524b68f42db0441ccb46ef7ba307c59189def73e74945f3932e774b0e15254b2d8bb3ee9438ea7dd709c245852054ed49ad28c6558a555758b9ce9cc8d729f474ad4751e9ac4f16be366b1984adf994dd25aad291636730d19468364e49639e7ad19683d69a436e5aa8e7724d95d6cacdb63c1aa35e7aa64fa53d4ecb0ed8dd83c3d18651f5a36247c2b47b54acc630b48b123af1999296448fbcab0791ef859d08c1f3a56914b20f9e113544ea559d072d8f8da70aba70ab910a1a6c8c5a9858a693e35b46911c6d3839b2648f064dad7b20e5424a7b2907c62dacf1a6ce0f4b1912adeaa36509bd706be317aeca73dd26b1f0539ac7361764de87d1f193e27a44f38e6127cd8c7beae6e6ab61550ade8b97a259adeabd62e9d654956d082ef595175829704bdb0845dd7f20a549b29c62b2c6cd4be4e4ae2eaee4f829ab835ae746517578eb35f979e51631805d5a8ad59da4d94cb2b96c6687450b6b68e4c9e94b9935dad05ba2d93275d26ec63ab07b9b08d5f7c41ee5adc873d35ece087b22d541ac8c5068c1cc64ad1841ebbb5dc356f08e62983d6e6b5e4636129da4f1a257635b58c2ee652d482e0f84e6cb9d6543ea973f904bdac75df96bd8ea4a776bf099993c835515b1ca944d3a456c9b9696c19554ea99d634ccd364e23853ad09acd584e6f8c5d48512b93dada26156bd7453493bc68b6320aab653c2a8c5ba9191dcec2ed28acf9bc9f13c63169ab592aaf7ca2b3b2914bdee2d6936edec8b62c9cd6f6b62c7c9324461063d6d848af54dede394b9459275a156bd63b4e2a9d5b04d9d662a753b2158136cdc273756789ae13bce506c5e78450c9c9b274f09a3154835329360e6520a9460d1a293a56b38c2d05c6ce551b2586d09a97a54e124bcec44899c3a5285daf8d9d59432d63e48892125d52b6b60dabe2b72230952937b67163a49aa2b195e109aa6b931d1fc9cba3d729c5d26a1d08bd51765afbb24ee3e0e4d4b4438ce94635ac2916a6ce7352b936392ccb84ae8c62aeca42ae64d7093cf2941ea8cd4f7a56ec24f372b52ad15185d53931415b1ad5d192746ae84a95739946362d9b78783c954614b3ce34b3ed3540af8d5cf6ddf092592621b26c5f193dd26d1f16a1b16c52c8c956ac1542dcd282676b2e4db228e6d591636147b5d8c1710b41c855e74bde0e59acca4d72ac4ef5b9b284e3262e7262f2a9b27075bd79263ab3188439b0446d18bd5983d18a3db3a4d1976e8d8a5ed7a6115cf8c4de1225d68c29b0852ac7e736948d483ef48b56f9de6c245cd7cdceb2af2aba36fca306d917b613272eebd492d9b68d72d4a9c66d5b4948ad2c3a1938c5b253a0eb52904c48a72a8e6ce0f72acd74a0a5ded2c352cb31af54a14b22cf749f16ddae4c0d7441874cdf3442135aa5571b6a7ba5171a8f7c996631ce7b8e69bed35c5ab7c4f4a52717950e7ce196de707b673745d5ad95455ded2beb2b59c85490e8408bc5a697b5116090aad1c8ad1308d62f8d1d1732c791c8d8aeecc2d8a6328e8c9548a6d5ac18c6b1ecace6b9b59281309736d7896556e114351d1b54f54b10e8c9356328d5c1abbc26f3ba1ca6a07655556524e4b7123d293c413361e0ead663835737ceb873e8ae461993287ba6ec334349c6d2cba727217264233bcac87c4efc1a72d4e2e541eb7a9907568f931909d96e [53,712,935,2817] [827,2777,3622])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked15 : words 15 = cells15 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells16 : ℕ × ℕ :=
  (decodeCompact 30 0x625f5bbe15649f385aae8b18b739ce6d2b5c364f819498b90eac2578a673a5a99441ec6266e5a5ebb4d8b7c530726cb846f19bf0d51a0d739517ae2f74154745a69395074a8793a895c26cac9cc8e136a1db56b5cb621cfbb91454e3662995b169851a0c5aa0da1dca63a2abc12dab19353674a31f4842c891d7374e127cdef8ba8c73d737de8f73232ad28d54e315c213635ccabc6b856737bb50446788e2cd7ae0f75193f618e6cec95aa0bb2e5b341b28d98f93d8db3e8e631129621d43e2c7b8ef65d396a990ead9194ded8b2079cad083fc78310fa418d7b61874111b4192829a45b6f462d939d93323a318da29699e9b46ae3b2c8750af775f475a0e7c5f099ec6bad2d5224e7b987675b39a12a935b5645f2c3a2e12e587a58e5c1ac7354a739c785d6e54a14a692b551ee65735ab24b7c22c53ec98a66f7aa5872e6b9b4f35e19896630a2670b3d727a97073a92934ca752126b59175a2e9adc94d271992f37c98f6dad76122aa396493df0c2eb563db38a6b181aae9460fcb16b8d1d38e9578672572d942b951a56529c5f2b660e3caee8d2157c2cf9b914a71d773daf7b97693a11ac6521c097cb5864d1ca7ddabb95adbbed61c230b4d2c5c5906620a82d32e2e6d74a6c429f4a49d08b19a7c11abc1543c5338dd906dcf0a4dcf55e118c1d464d8ddbe8f7620eac6703bd704347154b8b63a0f3b18b7b207459507ba93a3e8f94191839285275393b2f3bd6c8c18f5e5f86cd50cc9a65610e7ad5193f2b749ae84a6b85df033e339ba6ba3a6f61d758ba12b82189c9f67cab58bdd1b3e117290f5bb159ba8d7cd3163a4a5b54d6210d7adf5bd2ad5118e846336d611634ea4ba5662f554c54e92eac838b56a6ad838f27ed86d22725bcb5946ea6a66d53d13939a59bf2d745695284b4d973831b083a0eb416e4ca0bb1f0fa3e8e92ab3532f1665cb6374b80e125414c7be107b28b93350b44b5be20ba71b069c917e5ab919ada1aa751e2e72e158416e6c216bd9cdd372c82e9bb522c9330e7a1924d64e9c1f5640f05492f845a67ca6b45af9bc2f03da0d8ae0c946329ba5494deab4269745365422ad1dc87c62fadaa88ae4da41887a631a3cd49a1b75d6f09e14f52f2e552609b9f192ec8a4dcc745e99c9a87ca383ae8c8d237b496e8a99833550661eac9ad19d9cb54e095b9937a492743119c7307c20e5c6337526aa2aec73dcf5b9f1542176556c2b5eea18eaab5b46bef5a519ace656654cd64594547f1b2d903554e7d66c8a64a6d24e72e71a4e739d98e4a5535f65083c8e5328e74db2739ed759f459193cc6cd54dad812f25b9d19d54c8a4ee6bd4563dbb2d4f0431767c10b8ba487b214646ca951875c9747a9ef5394ea45a7839b2a65ee9a198922ad566d37da2c3c58fb5dea93ab67b21284a29e4669b24d3a41d5b44b04ba72b30ca7bdf18a6936a1d18cd517bdb6442aa9b2b258aceb3d8faca0e7b4a89e238662ca551f23c62faba309e1ac998f793ef2451cb641b0856153c0ce7727562e13ace171c1325b9cbdd22badd2c9456ebb9316458e6c997747156b6369957033a6e7bd8c8359163e2b6bf329c0ce83df65496c7be8e3a276acdbc5c6c77c1913b650949484d1927521773a4f8cd52622747b6153e26c9a68f669335a8ef4b676b19ee7d1f19322e76aaf4c1af644886bd51bb94783948841a56360273ec662d0fec268b52d4a39486c5d76e64eb160a32e6d6ee2a5af309ca58ad8c77ad6e91db3317938d8eb935ba8b18f6b1e78c98a7ba30826e3a31c794a6b8cd6a7a5737c2e98cf0a95d895c18e8ca4e6aeaf3d1347d92c6be2f59e51622f274212b3dcf8bd2bd3d0e7520ccd1cdb46a98c9b3651cf646117d5ea625b3736125392f9c2b003591821f07098bb0a2e741ed2ba1051ef4a4a3869acb6ce4d8bdd25aad18ce0ab39f0949116260b8aaaeb394b8a2305da72822c9c216f831aec3a10a3030aba1664ee9ad1cb4c632f31ef4264e3da6f341879c6ecb62e4ab6b02b5f76dde3ac573446f69ce10a360d8be4d6aebf949f2bc56c8dde43266cca62caba5563c8acdd2b9b54f8c9cfa3a91749a49d510bcab26ba0c8ba80746295c1f274a525c64883dedbc5cc536f4991539d1d8c1888d4a0bbbe4d1b1a78d510839d48b571a45d27b60f9a96fb3d767c1d06b5ce6b131c3e6d83a398dd65c39307e506532313c1517ba08835d563a2e6da2c5b6315d23bfae13836338ce1e6e5942cd6ba41f054eefa664c6a9d77613145e2a925909366f53dab5d5d1a2dca5deaf1bdd345ead6c770b15959562f92da8725965092e7c96f42e97648ed2e2d2cb8c884a16c41505c9f27c60a4460b834ef869f06e68d93e71b966685dda79a7279e577250b5568dba76d7be6f6c58e52dfc6adc87d19585527aa514841c16c9908364c96196abab6346568b20752dd0a3dd7c46af72aaaa2ead9bed18492d835ad6fb0f860cf7ba6cab1cb921cd355f25b2144ad8aa45d78364e849cad1e57b2a28ad39993198a51d94b9937e2868f9d78b279a36b292b346c5118ae547369d99e748294b5c1d36bdda5cd158d28c132d69ba6f7684f841b36ade95bd8f5bc8c6af145c631551528564f8ba2e9cd325bad15c589a4e30639696d5cba4d8da2b349d2184be0fc31d08b1d05914a92de23ab595b7354a1d07d650a65b8aca56c31a36b2ce8422f735ae82a0795ef56adb7a1e1494212a49f78c12c645908c2fd7aa51b5cf3a2c97511d49d650742477caa48c22d635b5b553194af15ae378cd1b7bdaf7b9119c9d16b9cd7ccba5ba11c36ce71eb16ba128256e9320ed570f541ce7b32d65a549394d84672819487ab5373d261becb9221398aab614c86328f73609546ac9b2ecbc6cab3a102ba0d942929536c83f0a451b2a45b03a1ae83190611d47a8c93494f6a44fd4d30a55c58d611d5cec611aec2d1c93e309d0d7c9a75c65c55b214736896c9d393e519c6ac74a3793a31b3cea4492c832387b1c888d6c5c96ed49cf61ad05dc0e6a54e8ba749b9f19ca31b514c7550c7bd0d8558b2e20ca39ce2aa93931cb6325c6430eda20a5d609c5290740f293b38a95137898dacaca8bdd0d49cf6bb759a14fc39cd705b85b190b566fbb557396b66b98864e6dbc6ab845a772e55cdad37be90a45f6ae6af9bf1184a4a545b183e763428f6160fb520a9bb377be76541d46e15e7326d63f119c1f6936726c1af9b6337b599445158dacbbb9d27ba92555925a8559c5e895a26736569310f42e12a1b0943e10549ac6dea78c20c8ae2e9ba1acccc53bd8c849cd35d2e5e5d28a06a3d598cb54f9ae745d3318cd710c24da1a348429373dd794cd0abe4c9414753f52c5d548aa0b6bead752879444b3ae5072d4a739ab93f0b9261182ab08b952449466a4cc849cea3ec673a5344acca3a148a8f554a6ac3a057c2b5ace12742e9b51347426a7d62f5b9b37594d7bf0aabd4c749b68b6fd8426a9352e92d7834de793e876b2ad7396a51a708c2168c9ad4ad72c35907d5adad8ed7c2ef3d994950f7c5e6a5d28b536539b46a631ee641855c6b31e9686c2f164ef5aaaa98b5565a08e549d680a3183e57990ecad194 [3186] [1827,2661], decodeCompact 30 0x7cdf08b967bcdcd83ccdd323093a563825385793a4dee4ce4c8317972e665e1b03b0f40be946c6ae72ab3d55ef84f189494c4cccea462ea35857aa8e8bad1925ee3523073251a2d356b6724e54fa9e89625f2341d28c1cc2d2ca6c1af9122f8318b5beb2c3974b35ed8c66dbb9c8d462e73e6e756d239ce6aa5c6442c9934ea5e34c4d96fb65b0bb99073d1749db43a99055e754cd7686dca65dedcc5d15358d82636535044a92f8bde57b16da467162dda925fabde9f76a546b8e76ca6a82e6c63112ad5cc535709be332406c90d4e92d0aacacd93133742b2cc67073aae8ba0c5ca0eb564a839d4b518a8d9b1836359d6ab9b1ccc3d3073adfa3cce44a8a6f6b97224b72612b3a746a9ef61df13c1b38c13a847353ba8d9c68c9b0f07a6ba8ce5153b0d8260d7da144b52caa9cd435f66a8eb4c2ae8cdd35ca296ddb48b90c53f08ab9cdaad1388ed54b710942acad9cb72a52924f0956ce96472b3d4eea955a4d483c770974f13b5efcc34c89d8e74a359420d7c1d28bcd4d45721228884cd39cef37ba917c14954a4c7b2155222d3272eb3dd094272a39f153297840f763e2e8c5ee72dd224273b25ec8494bb457374a106bc99c352f8420c358ecc4dae6a18ab351264643839e6525ab7bdae9bed573e5263250b351534a527ba1561a8842e2bcb1cb5d2ad65229bc4f0422797d54c8394d6bdb3946d6a45b04ca98a3a7094288521d45cb0c82d33ac64d6c9ce65b31b4e51ab1ae8e20e8b5538c4f35bd72541ab5c5725224e4b69193e4a9cd914a998a458884677f41a889a8d7418c82a097c5ae4cad67c56b6cacf754e99aa359c54b622318ce0d7d20bac267e35b185d4b24250366147ad7392a376ad357b1afa40a963b4a925b22c23b8c1527ae3a9c1edbf2977260e736ab8ce0ea2dafa3b13835309255594d5469e1c8ae2e4b6f65b994945742d9ac8caefab1f69396a722525b9935b61391df05c2b2a29aa8c26faa4fa63c50b570c5b2494cd2b3b98f8454d5b6f38358d93a43632959c66b64e52a332f741cd632d68c9b45ca2071965aaa8b7366bb31064cdae659ed83d8962a4c9a8d0931cf4eb145d692659f143976555ce8bded90cd3ab50e6d67193d4ab39eb91c538de7774a8b445d43c6d3941adb360d540ea7deacbb26a619cc4b2ef94e0fbc96e53e595c877ac12e4590f34ace836287328eaad0b8aa7250946a7208333105c56cbab088175591df264629866d372292aa20ebea2cecdb0c3ab19c5b35da314b9b295a88aae9362d8e427495bd6a538c8ea1d0945afa1d2c8be54a5cab9ce09599ab86600622d48a23264d8b831b6936317c5ae1c1ae8c63299d8b7af4e635d173cf58de117597472a8f7bcf144f32a39687ae519a30d44c2dc4b338cd8c5c9cc545349b67483531bc169abef28354d835cd4bd728e5f7b51c69be1095eb9a298bb1b6b6c8d38d14c41e137bd9453a4f7d98e5ccd76c56b7cdd77d635a51c94be367b1f36294abbdd1ba1d3a4d6b6524e3ce3365a58645a28b9f56b2865d52f5ccf17c5d263df06b91462db0529b2ad5735cdef824b3835f24f56caae139998caae2523e109ab078da7365615545d34dad34bf166bd8cd98d16410a95717badc9725577c0c853292642c3aaaa22ccad7bdaa65632da192839d18b5b32ba71a465394571679cec39c99a32d86a3991e317428a8ae8a8cd51a4a2f5d6725adad7b98c6bd976e1304e58f48959bbef25c5fab29ae84ef0536252b5165a996be5086b195ab9948be67ba599ca2b46656b649eb94de84c5aa34590409cf83a57ac2e8706288b65286137ab88ed3d535c256935531e5ee94a314cb6b5c9f09423973991549b98b6088456c835ec7aa945c4b158e311d2cf7b9d1b2558aba153eb0bb49d96427533d38786948becf82654c38e7c4d71bc1868b6d33c6ad65971d41e97be6acd306541ee65dcc73a758398f5c5eb3bcb69bf1859e117da4cac2066ad564a56d5bdeebda30b30d55554e92754ab5a862269740ab9c9f0c66b7b3a3263df1332987d99463ea863a715ca2884df47d6307d62b641f16aef7bdead9ca90abe33695515d94d6a9f85b9cb4b1b363db09dd4d9c2138d930776d39aab2a6dd20a22942a4792e183c68a83a248be63bb1776d0cab2eae373094ee308c9c5a425b5d24c5313292a8d2c9cc3e216429d08321adb297a424e42a4d9b6f10a934abd589c9e4b5d775c2d19d5936ca0cca60f6ca708cd4a835467b8ed6d9f584167c258994169c41b182eca75e11b9daf636d5a369571e6f755b47370abea507c48edb9aa8b5915a5735de148bdd49b62972971c3615752edcbaac9a610ad9e9a326a14df184d6b62e30a2a3183e0e32a313aa127b1d62ce54645d37cd296b8ef645349ab358ca6f496f16a0f05dccd2b16b9c9cf95130bf57562d51abd2e738ac5b14d8b270542f48bdd77525593a0e1aaa964a298c51a5ae10749f9ac9f39be15a418b635a779af081dce6c25264d6ca348e7c1ab3b48f7c22e72d896b0cca5ad5846385aa525a114a462d3462e8d1691c22872dd254550b409194d1663eec72a519d131856752c994831f6ad316b6291cb9a95c21588a267520b7ab17b30ca7c1f17c6d95beacc209772ab27c1f96a5ca7527859a49accd1e2a2a7d57a6bcb23c651c5627899d05652a6a1d2729c39be0c93db0a91ce5c1b585daf6ba4c6bccf52e0cb4a8ec31aca562b6c609d464f751927dd0f9426d2c6e58ea15539ad45dae7c1744a9b5b52ad8b96e841ca7b955632aea36aabb1b05478c642709ba1173e1092d719cf265454a62b4c6320f6c9b09a66f9a66f7a96e442568594f5c29a9c1c982d917b60e232f68e0f25476e545947558bc2db89ddf163d256b9355c2ae91a138c5afb2971b25ee74d8ca492d53e777b56cc166b846ab6d60e745d0a40b4639cf4ba369a5d553aae7514f6a26bb413395dcbcb2a74c56f5ce3094ed44cdb13c610e4aaf73df09c9afab2129ae0a5bef044d51959e7629871d9939acf39a590a46517314db55ea5ccedc32abc35c84c1516c28e96614bda1099d19aa9d8e4dcda39e4429b08ca4f5b68f9a1ae9355064b5173586221f17c1ed93dd0a962d83e6c3cacb7cdd68a6176d4cc9d33198dab6b1f15de4b72dea3ab6f752114a9715ae2f7c14b846d0b35318516e6456a2bdd04bdd235971849cab356972e489c1d0da21288acba514c839946c5f4c3b0a3c12b5454f55e4c52953745d3bc6ae4e1e9949cb7bd718bd768c0d0645967be0b3aa58822cc655ee74ea81a2558d3345510493e33cda4ebca8e6256d8be915c3487da0c6b5545d81682cf299e2d635ae52ed06b2130369a7c9af7c658656356d38c5a1af7bb1194d8e721d56c98eac9718a19195930942b5aad0d7bd8ea36526ba64b420f84ed332e8fc30b66458f9ba2f63e4f641d294a14a195872a4c9b692e5210936595420d730097bdcb7460ca520b925f072c877b28f9a0ef815eb72eaa441966cdeb75211639cb73d473b1527c14ea29d59be4f93df15bc8e945f27326a69a3b631d38b9e94bdf6bb1567996a941adcdf1179d2d7a9549cd1742de79b1cc5c57422a1183e3791ed131e6f [161,317,363,1138,2896] [3187,3804])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked16 : words 16 = cells16 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells17 : ℕ × ℕ :=
  (decodeCompact 29 0x562ae2424a736769d95164b167c22aa494d9c2304a64e32956ac6d1ab2553b7116368b9b6ac3527134a708c66eab9478da6d85ed2ae9b965e187528e649cfa5dadaa26da558849e8b6370ba35f3b4730a3aabdc290c41327b1356b5cf7d2c052e2c611b66466ea529c64a1fbaeb18462f5c550ad5ef341911ceefcd5af7cdea9118ba52339c6ce84ed0cc256bca4c825f684d4bb31ac9de281be4e8b5b564ed985e2f9ca30a221e7c257431d56d1d2649909e14fa1e935add19b9d28334bbb6303ae306d6b48bd557660d93eab986317ceac549ed6c14a7650a95a579c1c7455927b20cb637595a36b397b8ca6f3e5f67db284b6efb3d4c7c23b8c1b27b256b224f7d5cf68d91b4a2f7ddb06ca954b991ad1e6722546c6e694d8955579a4676649708126baaea88ad5494ecf4c62fab9acb45f35d26e1ceec84a2bab68b82eb654dec3bdf69be6b95e0e4b1089b5316362c865b67c2f79bce96396ebb5916be2f6cb48844b0ab2ed92d5bc2ef554d527d9919e574ccd35bd26d7d5ae74b4c9b56bac3584cd1353572955d495f6d62e682c22d93e17b56d226a94cbe8fad2558c64b4b63db9110b366e8ba90656d7dc5a7acdf252a2e8421aa29ea6ea118c9d07cd687b6d28b59574e2862ac894b567522f6bad73b2af8e6f2455f693a1b9327a84e15acecb5520f8420e8adefb5e85339583a7589416d79e6c821c9eb393bdef1936554a2b38b115912318c9aeaa6c9ac60f89352741e77c6f059def6b9d55a5d1b3ecec5acc5ad48946905b4b774a55ac9b19460b5418a3ca4c94dd589e0c44a718c6298358b742ed4a1915b611859cdbae8d8494574e1075fa1939537c5d805351b3a4d4d1d2a6e1367ded5bdf2b56ed8d2938491ab4151a3eefbac96837f7ad1f0ec4cd7bad58ced2719ebbc9f2933317516f8c66f4b95853f0aa57308d5d2835ad63a527b24dcd1997a5d55a2746e4ac6d1e99cdf2cba9564e74d526c853357ce2b7660e53a9b8cf6e6b118a2dd3649ed7b64a8c99695956755909f2899b60d7baafacdcf4a2523d691759b1a3e14a3a6b92a3474f536cd4b8ae71645926b5873cd6e8dab79d1cd319ad8a0f17cdca735f1830f354638a3d28952338c2287add45a9fb79f306d2699b0f18d1f3a6b2c74d9243aa98468e7198a9d6d07a2cf3b60d825396c8f483e528cd7199634b2e0d3526e9aeee7ae2994994b45b68421594e31b59189b60e33e8d7330eabdb26c1ad461afbc0fba59cf9268f9b0c7461d98ba6e3e693c3171a494fabe136be738d64ec51717a9e692dd095e6e73aec824eb7423d74e73c41816b607737b94b8f6aa1c69d132cb47475a30a2a73addd1c3e4c6a54a53a6d5ce555d0f08cd363de909294d929b2d51111514d6bd727ba2fa462ec1db95b4f6b62737b715b31548485693690749939e130bd26a9da509b6677a50b8c98d9ca6c96a1fb38cf7c1ada566f7524e8ae729ce722b1ae6ca12a27d2a31ea34d53a226e651f4b56558d274ac5f4abe72932c994134a4ecb9e42984db0dd9d6486d56321b8b5158b5cc8aaaf8e28fbd9317c28f94fca8e4edacb15942b58ea38671cb82d71946786ddada498e62fd183a4aa8df533d6d85e31761298293595116552353d15b659b1a26b175eb252e5382a14a65ea4e26de362d434ac9e28d7d9f395dd3ac5ad9c671636ab5d1d68b236b254962a72e326a94176bd9ea651aeaba1084daf832926c1efa4989c392be4569938f1962118ad8ffcab9abe6aad8799458d63a0eab2cbbd5eb6f9d03a5cf55631bb5707bd9773a70bcdacbb1d8b3debdc9d08e70e99df47adaea4a345460dcb1028c4b1a415395152649905458cc2d9673dee5bd92755d0b46905a5d654e2c9b2343be3053573542bf6d1bb1b60c5316d9ceb2b3a66a4f558e1f16ca6ebc5ae7c6957272da4a4c6461573b11acdd9bb575642116d1f23cac69ca8f351556d17771a0cbbe1aac1ed5b63093a95655cab2a9aba6ec659eeaaeafdc655a39d25bdaf8ca4c9328a6bd98c3f4db35f82b959b2db4aba1c6cd567acf375e1531d30832798ae7599d0e9b9f436a749def5b624dc3d4d751e6736b094dd1c1ecf846918468f532367cb13d3e50b4dd6c726ece0ac82daba36ef4dd8c5c22c55208646cc4cd1085914825f65266f7373443ecc64d089be7a7a2118ae118f0ccaf5736e97044e2e86db29c5cfcb9d0a3f147229141a6c5eaf5ea1945ba9263df18f5181b24aa322bada4e73ad9b4633c1a72b3b0d7b56b93e106d2f2641526598e85610565eb4c1ebd558ac4a4fab612aee958c58c5d2b27ad934b6b76de2993ef28cdb46d92d92daa53e2daae9a9250f939d2752539d190841f3a36c68b22ea3e14741d59392f9b2106be7949d67676c77c21864214bca334424f8c2b68c74b9a16d7c25d9a2747be11f2a345c2136da8ea420a63e128ba357c5c87c691a221164e718e6d99d1ec23d3a5126f5a9078c61383a4e4de2d9358ad3990caa6b861179cf2ccb50c5ba73b3169641ce524f07d1f3836315b6728466e6630ba56527b31abaeb16da514ad4cac3167d5c6a514f5adb4ad68f9ba12925ba9524eac232425abd2e0e641cd441ae65e67939b599f2c7d4d57bc7bbb41283a4f8424fd45f67561343a555accf7ba7339df24b2b092eee64db4935f4a53d3641701c5ee6b9947490ba41d09b60e92a2fb3e8f5c1539ed326ba918e2524c5705d1127b712a3ab37d9b783d6fbca6d83e28a5a283d9ca5c2b685a286c98d4aa15749f9936523c5f63ce8f9369293d9392d8672e1189dce9c5336c1917ca4d85b888e1678d6b09499172615b52286c9f563ce86b545a49936556ec9df0b39f981e5393f108ba3373b355d53192f4eee28fad2ce14694b228c557188b31673aea4d20f836085adbabaeb662a31851503d2505c5b153eaf937ae9b951c427ebd17273caea366e565666b635700f3a3dcd546b6b360e7b9ec45574652314d1e7661ceb393034e6e82254a62af7c60c9c2333522b842e9c45aa3b63b6b6358aa2f5c24da2ad1c35b1aca2f5ce505df4f5ce987c5313364e93e8d69edc6ae4b84d6e6be4a74dd882d73649aac3f0a9dab43af0e99d36982edbbecb8a6d9c39f2b52535ee1293e31942d6e45d1cddd5ad16f7ddaf64ece9d18d835d3541cc84712729b68becc935586e3275e5f6bea779b9e68b62fcbdeda455c64ded8d8d965f48ebf0ba41698ba48b2a70b314aab60e8ca575c29173deb3596f9bccf8bd695d18b53a509d20f6bdacaa30fcb5b272d4b95a8c2ea6e3a6087def22318e4a314ad237bcfb475de55b9d694a938de27791eb5532f74db38ded19516c74db5766d5b35327466e631b3b39a88b2337c2ef8af0d64e8f73ad27be966e16be4691a3ecb7d5d048b299ca386bed18ce723ed9555151a2de88563091333798c98d4ef68e7783af08398e53deb6c2377b4b884e19ee293539cd7cd989c9b07c2738c6ef83d91ab58d5c0af5be0b9d6339bad1979ee9b1d57d9eb5be307e52c5cdd066d0e826ef62213521eb5ceab9de3164a10344d67c29384165a3ab0556a8bd609b4deb545929cd5bace8e3d12ea36961c2319d6adc4a6b9c2f1bba2e [336,2012,2357,2481,3132] [3073,3133], decodeCompact 29 0xad5d57e9c74e633acdadd2ef28a69065db584e0c87e1b51df1a35eb732d67ec6cabed31ba8cbceb26d66d8d2d0936b4a1e335ba27646152ce088396c73e787d6150d2f2ac2c8a070d9364f53a145362e75d30b2571c4951dde128364f9566fc3187941ac726efb41115322e8c714bddefb560e855cb936739c111935d0b2f5594daf8542e4c29174e118454c89a4c7c0f5b3e2d54dee8490d8e98884dca3c9b08b5d04aa817c297cc27274ab37d69352209bca8e93d90b4e6cbdb337c4d37bef5b3df394a0da36544ca8f8c1ae3caef83253b40ea4d4f0936b98ba3484a287ca8d5cdf3ca5ad6c8ec9e30e93d57b420d5368e649aead6ce94e8c61aa6432f3cde51546b423e53aea536c16a9bab4ac6768460a6c20c64555959d17d72e8d0eb9d3134be387d277969746da2e7d2b176a33849318bf748412e71e5164671aa64d445297b19aa4ed15d129a46ac9d76ba3a6e8b67b4af304c2527ca6f6e648729b2b3dd18bdd4850e70c9d87b96d23e8b6514f939ed72e14841ca9bdf05c23956a339aa198526e4421664e2c9bb717cd2fa72f253d8fa320e7ca2884db1c3268935cd63e6fbcb90240c764ebdac5b68c68f9b6cea3dee5cd736b2b0a4e2c8e28e9c9d294e4c5496693188ad9f68d5ee9c3809c62d83e107316d951719ba8d9352d94df7c39cf5c977d61d793a70552cf8c189769ab5c02d5d60fe2b28bad0a935686c5f69b6095e5d372d70845ae7b23145ac7b497124d4f4562cb3aada562ace9e95b24f83df775c928d9c833ef7ac1ea62eea6b54edcdf68d174c36515ce784ca8e6d9d59042f841cebca31949f8b59f24c775a3228621acf41b7445fa8c94ecc16c4c1b0c21ecd39d24c2af4cd52aadb2e38734b6da9bd759a9537c216441ca95ad2546b06b60873e14645ce6254854d547ba6f73db57ca0884db36cd944a972acc53931e89ba51aad6d8ab509c612dd65092dca5c2b76b9cec1d0f9614f7be6e71dd48c1b2b2f39825ab5d6b0cb2928c18a951ee8b5d48aaaf7b993ac5545d9b9c3dcd3b614a31f4968f19ae109c9b77ca316ca515322b4cdd9a51f5f4a2acbaca89b57a49a3ac69c9b97083f11739d0dc98e2aeb45564f8c98fe51ec8d1d6bbe13ab9b46c5d474192c66a0744f0952946e1378d9935be19abe7434dac739b2bca4e6e5d39aa07749288a48f64891c3a499d5b78b671945eca55d19b38e92ed998a2ea2eac7ca13a59b0b3de76318f6224db4dac936b55a9f4629aa4d6ae73253c49eb84a114d2ac84a0fac6b3c6656a3da7db9d092f5093a73ad296a8dae6c1ca83b1472551bae2bc2e4e6561489e4e8baab9c234835d7bbdd9cd1f9d36d29b6719398f8aa0a2a9317468ccc55592acba75e56ae12d427b436104d2cec75b34c1ca645366460c53ec87424cbca319552b62b124d1d24b4d383df28a5f465db07bab17c573a9d8a54a6d8c6f884e4dc49cd6520e8da4c9ddb28de6e83eab83658a1e71bc6715d2bcbc62d4d0f79cde78baea9ddd36a694b416d6cdf88c2173c1135558e4aeed7c254d0d9a741708c15052656bc2168c9337a9cf49dd2ac1ef5d1c96a9d43420ec5f2c82eee555f2b4e8f7d2d07adccaa0f7545f144e2c719aeac54ea3a984a9aac298d795ca8b9c9ccded8bdad5aa8cd364fcade77adcc82e0a3d9127af12931f46ca9163e4ed49c9a45f8613116cb3783a2e6c9ef9326c5c58ea55bb8cdd472e8d6b76cc3e337d190c3a6f7b5afbb90a79e29a32155a932cb52f6d9b8756d4642717ae15711c94d1d385a51bb9b10468ea2e524b227a4a1a9da6a735f9231f0a39d0d3993711d0455b1b5a2a9d74d941d674df1931f3ab1b16d1cfdb3552a0328be2e9c8eecb64eccd919998a45613411f65424b951b36c9d1736339ab2a6a6725cdd243e8a8aecc9cacfc3ceeede36abd2663658529eeb39d0ada09a4a156c1d96aed68b6b172dca62dcb93d89ab68c7b9d4656b06460e8121083d739ba0b545979ca32a3632769107c1f9a3720bf6c783f0e7461a5b1f044712c1e2db31d0d557198e6cac68dbc978b4ab594a516b52a4de0d63134a65506e9718c671ad60e8c175ec18b8ce303cd6b47af1b3d0783e2dad5d393eaa7ba913492e7da6dc4e995cd3085db0abb597c6727ddd37ecec456116469494d8d565ef8dacead6d08be96a3154b256db496a73210941b4ab232ad6105a9507520b34db4846c845e0a8b94d5de92849cb826287baaa73e54ac26f727376ad76539ae8d194766b1770cbab9b35c99984a479baf05ae4d7ae92a4732636489b95269e347d1f1dc3a654230b2da924dce8c9f493f4e9da9391d8ec3d8b85e12a61b34bdd78c94d7cead84693952536caf79ae4f54599cc231556cd9b46eab670bf712711517c52fa65705ba6c6b96faade6746cc7667284a767d1ecbcdf64230daea5973d286d12aabdf1b45d48b5d73c94f5e5934b1757ce2e6a43294ed3a3a4ca374f83e90cb72aaaef642e365b24c7d0cda59ef3aa1265a129118e5aed0835b6c3195951ab6c1ce83d51ae1a88b5cd4c16f830f0649ae7bdf473f0fd2e6b6c30eb2eb27d5b175971b960fbc93571e2e4b5cc42a32749ed86170a4a917b1929ce119ca4cbb0987ce6e9b5d1a423274e259be87a55e48cb11ad5924b9924d236b692f9d96dbadd08c9d88d574536139da29821f8512119bd908b5cd8ba5e629a88e213a2d8bb4ac7a328b92acaac706846d3645746de5194f8cb526fa4a2d831cb92ea89c9b1aef358a16f82e377d9cb5d253555968a14d7f29393d548f254ad9f58b75073fafa52213c2126bd686b654b41b58560d34db5a5112946f73bab4958d6c5e9a8360d6d1d38c2ec0ca78aafcf6c572ac9b793ec76454a54dd6cc633765468b908b3aacade297d2186c66ea5623c35ef49d346b98b9be0899d8b9d5afa320e9e6b053655d39ec44a5a436197c6309ba2d9bed8acecd8b9efab9ef952ae8d16b85cabb2e27d3e13d2acfa5e2d8c2138ceb303675e2f70839958be50c38f2b2ad7931f3b610d5e16e42d0b94e8c3d9d25a98d8a1f0bc6ebb1f128261365abb84a2b8526d66e95dae9b2b6719f26a8b24fa5d138c9cf5d58e358f38d94ba360f8515271e2f9aa51b3611521b09b955906339424e5c5d87a6ec552077818b6b65183da96360c851a993634c2a0a83ef1834ec76592a42787b2527eea6a3619a3dd6c5e998bed5abea82ca6b83e2a7558f635ee7ae57b51d29468c69650a198b6decc9dab3ba6ef75115a9e0dbbe367c1d885371842eeae593a197094a4fa220d9d5ad4aeb265b33655ae8456aaba0fa29fa6eb679bdac659d9761f56d592ab5ca649b49e90a6324c625917ce73aae0e5aa339b5968ad1473614a2632beed3829717d12f5c9af9524c942b14c62c329ca8b903c314c0c1935c9f0643925561baadd98b32e93e75793912b66fba970a57775b9336daf383297619e8726f5601cc9cdd35cecb7b9f163d3054e12cc73ca32533a28e86a286b214549769a775a4653a32678423592a53c59f4b45a4c5e36842ae9a693451b5649ee84e0ca41d0ba1e2a31b874234d9eb784e734c1f0a36321ae2d91ea974e716b9f64b16eba9135498b [27,158,223,518,687,1242,1808,2710,2796,3017,3165,3293,3982] [3135])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked17 : words 17 = cells17 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells18 : ℕ × ℕ :=
  (decodeCompact 29 0xc429397ee55ad4f9ba8cad6954ba31645d074eb17b24cd3a2f8f6b17569962618751ad9b6318aacdcb2d07b23163a726a69382a9b252f13c2357b8ccf2a528592d63d726567674a0f64d90aba4863e47f3db4c3e6e5d533aa5c5d3e31d31352bdadb3e92b26906cab25e1afabab6949868adada4a507a9325b4f08aeb066d694c5928bf0eed1336416f7c305c4b57338f15498e6de70c45ee43a91be5cabb6b7739d2ab2f3746abb15e7861c8b36a444a6c74231636917af8bbd112a4b2246198b2a519a22a9398f5a5718224582a6b3ba746ca97955b872dafaadd1cc5476c2d0a564dfa64ea224f8352973a2a831ec6c6116c191a61d383e709cd49bae53949923d4cf4c20e92d7492e0e9e9518ab51bb61473e8fab2139a5aa6b5f3a31d19414d4bd2aaed927be968d1944316b4aa784cdaa6b8ef8dcd3b62acb4ad263df163a0c84e9383e307bcf06268e7d6aed29728c25d84570855b55da3d2beb26c666e19efcaa34969135d55684a2b8b6713cf559cb4f8c12c8368b6574f6caf095eb695dd07460b729d384e90716aa5466cdce915659493e508b13373dca9ae308de2edce2a6c9b365e16f6327757b9bcd3162a73ba95353ab0a362f75dd7642efada8c6ddb76bd976ce9773eb1ac1cd7ceafcaa8a65130752106adf643a6f83a6f63296836155dddab466f9b58db15d5cb28a8367182e9075733cb62f72ace8adeca1e31756b0a498fce96ba52899d6479ddd392dcd7ce124658f945ed7b26f859d182df094aee93daabc5ed6e1f03c292a61eea4d2d639b46d9d26ca3662e4c5e61163ccf945eed51f35b0ee946509470d8b2f26364db3e0d3ca737a5b36ca312a8ea8b66e9522f7b614ab5ad949b26468ebca0a9352b4d18c846745dc727456873df37b97074a4d7bd89b314ca327b53e4d8b615b2e2e9519c7464d8d715645909b2736bed16bd6a9325352e1a9ad57849f4cc3758327772ed67c5f17beb39bd2d936709ae28bb21272d927f1d09bab0c5e4b6c1ef43aea741d4a4d319492e8494fb31af8d7af84a4f9be12b611375568e3f148424e5493986e0ec3271ac5cb51f46ae6d3945f2b26cc6c96f1ca3e6526d8b2eea3f6a8d95562e668bac985e529b62e63e34b2aa842e0e645d09a0945b1ad7322f8491183aaf94a917329192d4eb3e4f43994821ed85231a9aa956e3493a4f34eb08424f64ad22a2ad7aeb3ba659b394a8d1e57c5e76321073f11ac14d8451873615b2e3c89d776f190536544d2ee6370e7d5ac7de909b354636cc9364d946913c8f26c24ed2acc4ba87a28d74498f41deb4af30856aa6e0e95d1918368684e387a2595620d4429c5ba8d79e30643f35a6996a9c67b1ee73a53a19b7a39507352b5c191746b05c1d36c2d07322764a3194f0ebd170969d47c290945f0641af9af2e94a0c6b6ee55a54c2e307aa518a6f585513b32eda594e86a36b39b4dc4f4a49ead05f684d309493175151961f3651e6b45f07c175c3ded62dd876d6f985ef7413a8e64d6b698899d2bce55319f08cf0b9d8f74b5925bd8c5b6989a2d2a38f47ca71848cd9517654a556ba546252ea5db2a22358b9ef751ef663146558a7f2ee95f5183639be6b08c9958b2358b9d08359583e93c4a6cae1ae5b58aa9d0e63a4acba56a3e4d352a96b7314ae757d2347cdf04b98b43610b2a6f8b5b8539d26c20d8c10d9d991ad64e8ca6f95151a2b4a659ef7c20e73a536bd3085e968c53053d7194613b4d6f939a17cc2d8c1f8636369ceb74c55cb21ae5edf2aa5ad8a1d484af58396794aea5cdf5cceb97bd91720ee75a4b3b64846e35aaab02cdb0bbaacad6757d972dae4f9aa29831ca95dd79d62e55232cb60d8c90e65a8e9de157b557639d5ac5d45ad70941f84d531dce5739a4843e33746147c98b73d966ca277316fabaf09c26f744f083defd2578cbad18e57063e58859d053268951724ae34835cc8428d7c23346612829d28b5db8c680d4a145ba09a3a6cbba1094a116be55732118c3249fcf04c1ce6d14e39d7a6356f74e4f9c24f9c5ef8b9b964a08bae2d8e9d083a307c0efb427169925c51a89c6098c60a652287ca307d58e83a13976386c652abd317d2ee9d9f56469191e6e7d5727da108312e83e178de53b22b779e8ebc24b73b2d82a26824d082a0b9bed566676542684d2b67e0b07317963d316b2f34b92d85ecd9b66bb5a7663dae441b4d5e29ad1b15c273859a685e913b24ca57847a92e962318b22c8cc919d2a7a25ef4d55863e376ca3b5322f81d8773a30b56915369686a4ba3e4f4454ebd20cb457494a308be1464ee6934f4531d18468f8a5eec6eb36d2924d1ef7df185de918c96a8c2708d56f8e6938e9d48b8ed90a524be3ca48b4832385b28d6daeaa42b66ce31a41ae4ce517be6b8298e4ca2a9c9f16512fabb2982988756557a632535d8a42da7be70bc5e783e517b28cba9f3a4eaf71ab15c22e83273892aba4e2d33d9484df6cce8a82a0f74a6a956b86c9bb74ceb9c1f4937918c347ab914c421da422d8a63063618859f49b9ceb4a8d5d270aeaac851966d2495b1dea4a098367052d91a3e156368f465eccd58d642707c97135eafc37169d8ec94957979e584a0c74ab0a29b28c70e6c1b62c2779410d9d0e93b1369ca73cc2f1b518b662d274ad1c51f16c6e6432357bac6491efa6deb63992b51b17b24d3cdefc3652a2e91d26f4fc1f26764d71e4944a3462ab86aa578cf11a39525352a6358cb2951a553c7ba8f73ea874d3ab567062d8cba20ba5eb86c54d5b9f2ad1ada466c83e4f9c98ebaa739c61883acc651d18c1957c21492a553361553e4f745f55a22e531892b1e4652507b652cce10ace5e9beab76332839b169a8a659916ac91e3a538e2b259ad03d6928a597de837835a99d9ef55ab79cd3889e6d72e585c60fbc7722c24e975597b1cf5c96e6b7309c99366d6abbde7aaa138cad84dcf582ded8d2128320b94a099be92732f085250965d171e51a454cbbe2ac316a662d03d1cb845f454291969b282d70acdf79c6166c98b9318d7b2748ca70ae92dbcd329c20e93252c65a4356c863e377529a6d638a25efa25d06d670749f4cb98d9b1ee876ef8e2cfbb293a3630bc18965e347d9092b6f37c0ae4f2535d9f52b2117328fdd2515da8d8ca11739549d1e75a16b5b234749647dab4abdd12daab8cb288be53ad6686c20d8ce6d8a9c7ad631a35cd46e4c7de50ecb16839eeba1dea3df184258a9def539ab536136ca4d92ec0a399985dd04b5a9c32115dd68a41906c6d03b1e16bd95741aa53e759d1b089a4bb2a164d258ad6287b30ebd2756a5173aeaf84d70aa62f9b9d85c293b427164a4f7c9e162b4f859d07d9ee5460fa2d905d30f261933de0f83df59c2783e2907d9f4d4acd5358f6c92d6bb139c710a62d27cd637655872aeb626292deb1826aeb4d6ea65947ca308ce6eb65cc8c9743e62c935b85898e9360fd45ada36768b94b6a572cbf4e651e69c5ada49aa9d9306425e74ee4bad87a55ae6c817da6f1949d1625714d1935ba52929cd8c26ba59d75da71c35edadaee5aaefaee4fb0e2e42a46942f984e307620f72b2dc29d45d2105c6f294df4 [154,259,360,2422] [1015,3409,3531], decodeCompact 29 0x8d9b39b56f82e0c6ae686a1d38ce0b8ca4eac25255a779cb3052e719ca159452c3b17164a36845ae6e1d143277bd75444e0c1ae077ae2e94b0fbc6946a5c95634ec728b99deb946517c9a964ed6d6e4c8c5d2845929a147ca7d27194ea98aa9bd2c74a6b6b2746be349b7338c9889da516c28d34a578d96f4d6935b9ed7a59ac25778b9a9d1d1c95a2e8d60a5c251aca667ee336c1887cdb86c33364cd3ac5ea4c5b95aaec72e517d1f56299c446378f6127cd0c4426fa48b46b614ada6c82bb35a14ed4e176322b83e595ce347aacd8ca30d46acc2cec7aaf861a8c8358a6de543ba5182dd574292866ec9c6a9c5a508adb57adca62f0d7d56f95dae92e09ce10e6d2126a1ce82eb8841f042930b5247bae518c142dd34c5ed920becd709d4e36f395d8da5d95695cd93b75699f66c2b273da7ab20ba3af69c5559220c742298a5ea5c68885570a31ac831aab30cfbd2515ff099a9524a3474474b7458d34638f51ec9b6ae75b26c3a102b5ad0a1b63cd719be8c4b26fd35d26bded5bded96572a5e0dd464d7c1b5652b0a66a9b4ef663ef383b534bcf15c14c7c98d72d6b846721b1f583e6eb568b8ad3066cf75d5ca69610a21f4936cd9b5756bdf1544ef92633bba0b9ccef22a2d73ed0c362d6d14854e2d4c2727b9caa56ae9ba2d83973a42327322fa56b68d9b0739149c1f6541ac5b1f5ed14f936516aa30642d983a98825ae98650abaed8b54f53a51636158d273ad36a75572a25f35d20e73590bda4f542f3a3a2c5c6eb951b16a1b3bb1b055df2640d46dcefab2947b129ad1556d60d865b2a5e51636935c2d2a4693946e68423292a51a4e769524e741d18af754bbd4c7ab8939507db2755ee8738b16254e6387e5c0cacbb14638f9a3ecdd362ce5eaa7c18e93de7735b0c2b6b6b66fa2110a42657c9ab8e98bb36d08db0e6a18e8be2e9ee7777608741a68ce308d552c2d884d26f32dd49a18b7d5cd6d1c45bd319be6d6ca4f96e3144216b3252b52706aa357b97583a70b46ecb324b82d3b8ae39531f75cdf09be015c6386560f935eac4d56a1e30aa5895bd53bd9a8bd2378b958bd0ae7a3657a9d14d5709d5ee9560f84b7595249342929c20f5c2f37e5b073609ac5b07da4f9de6a74252bde308a219b4397756556d66a962cf809f76594edb9acdbeed645b3cbea7b69f36f1355499a4c7754562d6c9c89ba558412c6366f6a9d9635afa4391aaa1273e3163a0d65b348ca4e81dee7b52d8bac773eb49d66fab9b1bb190634f85b2709c12d651cf6c60e361d5aad925d2d6932d06ba178196f64b144cdee8deba83230abd6b83e757b94b7c246dcf11cb6485daef456ae6ac73ba1f005214942114c36f8bb12835cbba99062a13849f4436eb7c1729b5f693ad7a2dcda368e6de166af768ba4d61a528b20e9d1aeb4a686a2897b6f783e2fabd8d4a9d56528fa25ad73f2b9d33281a2f9c26e5b5738af2fc51949229e7cd5c2c17395591649cc5b6535658c82291acd72832367b25691aea94d501b7d2945f69caf2736938d550b426b7a9e8bc5ba642519cab19aded6b9f6659d18c5677bd91cba09962b26d54d9aa2ca3235746296538c7c24f7a143ac9307fef074e169be3a5ba517d54a931a9b2db584da7cc29269a486459aa462f74ded9214493aca7c60e646905e5cf9d9907b16fb529a5beabbd1ee7bf331c62c33e746c34b62f6c8c1ea7ad377a62fad2955aa8e7c65f84cf092b947c9b3665dd4c25bc4aac6e9ca94615736726d2336a630851ecb398e8d5c8646cc72d87c2e373c611937d07cad1a41ae9ce77ab2d4941cd6c52f7aa6e4c9ce6aa736a55265cd67e591652c85c5b85a26a9b66752a4e7a2cfa22774b16f84648c35d53dd4f7621582dee4d5b0bba3173d2c73d94856077d3116b1cec565296accbb94d6cab1bfa4a7cc56ad56b7bf505ae1481e0aa36f36eab3cb9d95cd99cb9b5a55129d6728de916ce2c6d171cb1f0531fd6c614a55aeebe906b1acb9cd5f534b82da79358d83b0d4e5ef8d26b6c2316aed46c5d8859aa952f063d0793a346c2106da167adf4a66127918ea4574757718def38e20d91df373eae3b56f661b26be4b62cd15c29493ea973d29549ce8c213a95b19364d6f96c8ba7154cce645b96aeab7c630ad230ab2f1fd6968fe158ae2e655918cd30a36516d9bb9bdf455eb47a2647f3737da2d742ac6da6ea2e91944b09ed0d76232432cd646105a18d5bb2d6d5ad9ba138ae2bb468fd3e1242fb2649905c9ab75ab6bd0c7847879b9d08ca997ca5985e343c20bd364a8e1ee6be6bb1e992494e8c1cf95274b3c3572e498b5fa63daf9298f9364b6bdaabca14759ca5b2298c9d5acd6c8c2cb9ca0f73e2f4dd32941aaa2d4c849d39c8afa5d9e6c1afc45d04c9956c5ce6496ced6719bdb1a622d8aa72ccdd57a5f591d808ae6d9353372ef47d995a42076c9339526d5c9f18aa6db5e0f6cd3175b0d55aa8d61d08296da4ded6a6156d6954c94f722c844213beac95424d5f1cea3a4c83e717c9727b9d26c1af42a08c3a54836d8aa9467322eb362f9b2558b6aa797777e34d33653ba6ef8c18d7459394a078b96d73df48e22b7aa1163d18ae5d28bdd3abb46aad909c26f66b379332fb494e6c3058df2e83af673e2e8dab5730b372a5064dd343b13932c8b469742b5b62e515c5725d1ce9ae0d8bb938c27363e72632545bacd854c8cca8eb371329e934bb0a844ab7c9ee33e0db2977a51c96565633a1253e15932909c5ed49a3395591b5ed99c5f76494cac93271f5022ad4631180a98f82ed4836504a671845b18c2248b73375193932f44b772acab4e4aaf2d6b26cdb6652d4e2635ad0ea939504b24c931f09266f6c9f0e3eb1cc532dd634826505ad2a8cdac8bd9194a7b31a33a524f93aaf9337c842b37a22e6ce4e3ab2e4be2fb5ceb86675bbed563e4e551d24c90c9bee86530c45ce96b710c1e185494c74d4e6ae9392e6e7a70f4be174ca8c558d3b4f2f4da777bd94948f9915b554a3463eea5268ac3eab73eab4ae4e8b3162e25d646737876f7426d451e992decada7495a4c7b9ee84a8b4c611739b75c13364cf09d7112ce13b4270426729994eeacce4366f72510955ae8a1923aa736e994bc1cbbcd8865d339531a79dad73a698de148c693b4294941b85db2ca2aced320cbbeb57b2f7ab9319b90fad2b182dcc8d24e829b2835d26bdef33154e49f3941954aa38b314b466297529363db0b3dd2c4dd1a55ae44c9674a2aa29ac7d0b15cdb3b25b114215d42b2842b2dba331a972cb31c13db63ca8c7dacd966109b0f154df532aad81547a09afb467cc3931345afa21f46f90463b3a651f394210b3d8d83a2953e2c7268e5af379a9ea635af94131b4e749554d8c2731e14d5b6ecacdcc75e958ce28b41b27b5d57628a8d9b99598fcb5b4b436abc217a427072b297ce53819938ba0fbc5ed64ad26197b536af8bad17bd0e9ca9b8c1b4649ea91e4a2be52c265392a0f8d1d85a54fa469583d8c5bdcb6d28e72dae7a2114ca759be3bb32326c62b9da9483e109ff115b70d613ce6d25281da725a118bd4dd42127da5092511553136b13073db99464b5be10 [318,1328,2551,2770,2904] [1634,2049,2258,2357,3554])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked18 : words 18 = cells18 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells19 : ℕ × ℕ :=
  (decodeCompact 29 0x5b275c1e278c7298d1b283162b1d109f288c563b7b8d25c670b5111dc24e7a20d83e8f75f949d98aa3dd581a0a7c4f29c2866ad8ea32ef75dd1a62923c9afb3d906b2167c2545beef7e1788adcc95d90799d8caa7195e336ce49cf6124ce71a6d507d60e64d2b7bb4a4da503becedbd74bcd984ad0a9e60c79e72541f48e650824d6a4e917e1676fdc86534d8caeb9e2548da786ba4bad9d1aadd6ad64d5c5d36da93a1d328c18ca3091829b27e9d93d10eac329925706c96281dcb64e0e7263172cf26be36435b383aca6ca708bf8c74a8faadcb8aa4f925b041acd5adce763313a18ed898f3de968e8ec74f95538b06b5708b611826b693ecd6ca365add7a31f4429f394d6ea3dec5be0fe465172d757adef83ace9b30dac5b173f256b1508d1ed73a97c3e943adb07aef28358b8c62f9d98471e5594d74ab5d1a2d502e609b51aa5b5f07eacf8016872628a5eb4a428b646b231992b6d75969cd9aed864ab173106ac90c95dcb6ca71935ad6c1716b58d851cf73d728c77084e125cdb68cea663a763c16e3d6395b154b39b02d2f17cb054dd3374a2eaceb3b41357a6bc8c2f09c58c9b9b364d6f7322d966f3651ced41b09ce17aa9d43d623bdd9185995869337bdf8b35f394a737dab8855cee32308d20a82dca735cb8d21377ad28426f8cea9bae76b4dae6c3119a18f7c2d47622e732c8636129b24973956c39316c10db49f38d62b535f8ecdd4621db7be099ae6e64997cc5e99c62cdd1e74ad715a5ee6b2d291e309d6f980def740ee766d28422b7bd4f8b5b4ada07949326459058d18239514ae365363455a716396c64258bd653a4ded939897cad672a0a741ef9358e4b5118f2313dd8a829f391d567d1f393595742f5c21f4922319bf2a8980c94aee8bd543cdaa55ad293a4ca4118a111462e328ba2fbd232db10f54deb746098d23373179dbd6a8aab0a49d634a526369093a548b9488a627b56557cd06fbaac8a8cb84288759d34c5a89e948abe498c1ad449d0962305d2b35b233c232b9176fb518f8c2ce9457098a2e54b109299283e0e66273aada49d1d0635cd83a6f8ca33b3e559a8ad841f3548565464c526b58c110c29157c2ae7354ceb2878a3296c2756c8ccb2e566bc89b1d71badb73c2d3b41eb755f2b31ded4da54d2ac83e306b64dbd24f8ab0b51b111c1946c687c3289b2dccb51d2e52ae7be52a36afb31d871a48cc66a9be13771fa63a4a7e537b31eb94d52721af4bcf97fd2e73daba61c82ca709d1d2549f7d41ce7cb69b4f587c80b4cd9492990851b37b1d46b615892386d5ed5de743a74fa2a6e4c187841b36bd125ae71605b4a56ed7c2717c58f4f1f44c1f46c92576a6e839857a6b057638abe4d9b2137e1f48baf0adaae4becf8e26e74e4c9018bd0a6c796937c1925ca086358a947328e632b2df3d42ca8b92d7561173b0e33ac9bce29a262ebd96d9350e7b2168d6779568865ad06c0f1b2e0973afc6bd2d954af8d2733bd506e24e3de0c5c68c972114c3129c0ef9be87cd535936d9e5df235252bc1f1f45cee7e528b28b52d91a4ccd62eb97de305168d7b50f7ca118c9939314f9b5ae649edac64d940ef73e1582eb186a0c6b7396a21091e6b3ae2c4e9f16be08d1dafb4e317aeb1ad2935d1eb81dd76b9fa5ccf26b6d17d9f07430b64d2ab12313bdaf456f57be4dcc2b3b570db350e81b578b94c449656b68c94a375ee13c3632c4e08a498d3c59682a88abe4aabe16516cf249f08b28e6ba3463e8c8c20862cb9841b3a4270abe52541919ce4d85955d5b2c6d2ab8424e4c271a4668a4a4c427968a66fa4253aca6a4ca706cf549c593819f6bc9ec32192b61d54d60d8be6f99cb25c68ecddb09557a835779d551635f36e2863b60d455b6ab27483dea331ac5364f32a515d9ed241b95322b831abb4ec9a396883d10295139c20c855b8651f283e46bdeae93f8f73e2944d8f335cda3d49a5a3084258aae5156237b41d57c66e646097c5f764714959b169e384598d9e24dd2929bba4b951cb7b1737d74d535ff4d7306c9b18b7926a8e83ba0c5cd934cdd87da2cb46704c2af7425a8419292c74b449079eef7634f4b6b6628eb72a2c8f2526367273211b52527a3b982ad1749aa6ba2daba569ccaf8ba315d64b66210525b28d1ae93e0c851ed748f25ce167cd4f6a98ee44d4824f553e557c0d56c6ae93975beed19a656d4278ac672dd1274b5b965dcf7b1d0945c95bdf45cddc635536b5b25aa1a9b2f28bacceb5af75a369c14b899f094e4fcd2e843e388428b5aeae7b5cd84e2fb426e7aa6f7c5c89bdea648d573e107bdf25454f9c60e42eac4a61061d2f9c155ba11b8cdae8c1f16c9e973ab184671632d25662d626ae7371884a0be424d84a91b5267a22308568a3c2b06a14f23eaab43059395a7460abbdb0ae2c762af78ce39846ce6916981a715ca3499e49d916eb32519c20a5c553b49f8731337d0eda36b0a466f74e6d3354e5c6b34c9192b9b57b6957c12ecb55384dd6641f07a23483f155352d6e210946da7b5ef9b9f2a49e4945acc6d6962de5b3235c5a529a24c6420bab9d62d6ae8ba90a714984e4c7c533949b09beb532e50a3517536b26e7d4845c932a915316fa2ef672ab382e089c906b4a4cb22ae82df5b2a525366a5369b6558f75e357c66b7be916b12eaca51f364d5ba147bf8b7be8b746d473ded6b2b993e8f63a327469673db27ecf48b92f55a13a367169d6c6ce6a7ae703cf5282a6e5da887fcb2a3d503dcaed4b716b598935d792eaecc8d0732b1a2149c3a6b9d9544224dcc953db2aa909cfb49aca1a0f7e646ac63ad59f3a72716ae8eb38af92e126c9cd6a9ee6c62ebeed5739f09434f9de8c8c66bade267cf6c7de295ae77a628c836b18a9ef9b52b8c9506c63a7c21381e12846ac3cd907994dad6d49b26b66e8b74a6e834cd6463daae05935499ae0b4d21672dae4f9f193acf66190640529b6acaa96c9c9f692d8f7ca6c7f66bc2ce6545ef529d59b2c5e3d478d57295e56b3d74dd6486ba2d640ed5b9f34b2367b5e59190b5c5944a952861106c1986d9d488e96932576bdaf650d092a8b619345b9b065f2d9426f7dd9584aae7af31275d0a37943b61484a709a173765ae84f6abc5a759274b51175d250bc611a3eaab25dc821b7cc2b253991d3a9665198762146ccad2c776842d76e29694d76631483560a7bbf373def7bd9a84dd263dcc836ee846b6599d6646566cd538ba0bbb56c84d8f7e9cb8562d7c1a55ca290a9efc6e0d762944dacc6be76ae62cac295b39d1e516c9a614a4d8e8c648a35f39d615b21d272b4a5ea9163e577bf94a166c69e947bd2f7de2b8d2cc9b8f6658ed842727496d7de146524f6a2f4aaccc841a8cca769b5927a20c612f04c1956cf47956119ba33d7e44a22f0ac24d72a99a43117bd31672535c5753b5aea49b153df472a538aa7cb7677550d2722ed65229ac62ab3dd4547516b70a8d22b639f0b4675bb6bab5a0eb1a34a59d596db46b98c6ba775bde28b216b416d9b2344ba2b7b55773658826947edb043d0a44ed9c376e62dd77623082ab27c1cf4de1697dae7c930795e95555143f1b7bf4c [2498,2574,3073] [22,1677,2330,2670,3878], decodeCompact 29 0x82cee8218c942954c2ca8b22fb3aafab8f7962074c313649b15c6ab735ef7494f65977b71b78ce2b8ae0da4d946c5936b3326ba96549c86c90c63a527dad2b476d8c66b437507d6d54cb48702d584db6ab30e539f05d576861b642a8742fee6ba9b551774b11b8aa1064e5583a6e8d1b3a3e8ca5ecd7d19264034721496a57552dac534d05aed6966968b7b18415173a756be498cde93324a8ca2d52acf7562e8ba90789a29c22d83ace72e86a368c8b66c84b2d5d2155ae276ae11642d5a26d99b66f75b19646cf8a9cb44a548a5cba2a388c593966759c6705c70e3c2166d2acd32af545b1b2a2c93df68c4ad7ce7883290733cc7b6062ca569b6344b2e8856327a9b07869084eb363e90826d273e8d8be08736e8d3eb6745ed3ca11cbe15a3aaab4d902c284d2632436abc3d73259f17c9496adf363aa87c5b26c239b2612a39f774949cc2296c2b19bea8a520e9c5d9a3518835f6a398c63a4c6ddad7524b8d6387cef57bdce6ad5c645e5855eebc6cf7c1c9652d0cba2d7028ba4dcca3b517f9358bb2e655d45b90c859b1646f0ab130a59b17505693dd49a6158d19132cf3ec2ada4a2a6c14b63e776bd6a4bd2c84609865ba01ac984192b3e186ce73846337bb3082e72725707a189832cfc39778528c82df47c9ed749d76c492b4dd5c456b84de3bb60c6aa32765f875ad063b6d2c62f6bf5953a29825d56c9f28b21159aad94c6faddcda2d2c9ba8d6d24f83f0a8a5eb525168e3896b22551a8bbd9f382f2e4514ebda71c5df0d3ed2b524b7eacebcd7264e70551ec85989c59d163d745a18e942afb3e32b41ec66a2db299063a33819198468cb39078ddef5b2b2a4ad18d652ab1166d24f549b49c1527ba0ebdea96decf49e0f2c591a410d5ae713c64e549906c2f19c5339ce84c49d0949f46a98434e70651d9b26cf73d6b9d134641bc631f35cdfc94ef0a3e2f8a13274b0c745d59bc935b92d43e28b2d0e94e2ca66b955e9a6c1eeacae9bd9d033e4c75a55b9a131cd0fac4d0b41116d9c79cb28649b54e1af9b154556334a5305be2892ad9ac1d2c49d572629725f24a5ee7bd0c93d735360c8f2115bd98955f46f56f4da2a429b4b624d5c9ca816ed456e9931ce732f435d74539fdbb233a5dd6b595462219b49517127252976aca948b6386be8c7d0d2bc23aba533e524d3b0916be687b6ee736e54b4f1645a7bb6b0825eecba4daae894c64cab8cdbb631751cd6baf26c56ccd2f85ca627c63083df4bf1553ca2fa49cc6c3eb319cd6544b9b6176d5b7cbdcc9622e94d7392d4793dad7a6af732c94528e4999153e568e1ccba5f7842fac1db38f211b29b24d1d574aaf7b1179e2979b5d58468e4ca99752b36d8ea5c1115b5757bb717b24c445727a9cdc3228529cd4d6868c67824f098de8f6c112dd2718baab446ee7390d8ba91857168dcf3941a874f587522b9d9ef751f1841b8b516a6bdaf535f5c12956cf4d6c2b17d66f6629b4b2065c9927d1ad94cf1946b38ad784b32c736906430e7cb12b197083248bd574ab0f2959498360c2ba15ad2188c1723572485e5284e306a2cf7c2709357875dab93dd39d9779d5b779e523e9d0464e996d2d49ccf5daac95572bb6339128e4adbab41f07b94f8ca09a1a8c6b190ab11666a8f659a853e529bd0fbce937c61c4d2b3abeb6a1b51751d483e7656113a254d72e0aa3dad85dc894a9d7b54bc19f4449d33c70b2b5ceac1964ce52dc16c9eeb6a52928cd2e8cdcea4ed69422e74e0ba57285bdd174c9855a546c57b5c6726a9ab731f2b554f9d996ace537a9b4849956c28c9b92f7bda8455aa3ba359264fa414bb3559c264a655d06cf31735517c22c85a297cd8c646d142df0646348b593b4e0ff56f2b4dcba2993b4a2bebcd4742307d64bc49ec7660e8b573c4253b4e135db955ea9494e28ac20e9cdb99d66ea9697a2a0f7217a9bd905beee3c0cf8dccb8d151835fb5a98f626117d99aa29ec8bcef5d10ea91f39366c6ba8c5b9716bdf49ca398aaf26c66a6ab498be8e8690b6e9ef9ba56441ee546b4c2dcbb39504b6ab9c22a746f655091b324c932879b4fb82951a36ae84af35b673acd5283929aa2556da0e832285d1d085d8f93e4f7bd72c3ed1d25725c9d743e91831b25b14d7bdac43e0e6bb3853a737cd339d7088c67c742658ba4b7bde98af0cca9aacca0bc22349c1518c20c6c2518ae0c9b17d53256748ea4d34f6b99782ae695a6e8cae6b499463df1f51f46e1efb362a9d9b7942f161cec53b0ba414dcda0d742954be71846148b2947ba538d6f594e2b72cd6a95ca639ed2a56e6b9c86ce286e5779aeb0922e44614e9d5d19ca0e9bd9283e57ab60cca6a6c2ac992e8e5c31589e6c9366f74a3763a2384a3b64255a39518da1289ebd7eacebdeebaba369d2727958e8ae1c6a16b83647a4695ae63094df18c692726357e46e74dd07b54f8b637639b5b4db9ade2b5ad8861dd583aed655f0a4e529bb678c74c92ead556129a7178ca4c7bb67cc2113b9b7942d26c252b3eab521b562ed4535b19d15182e92abae9cc1d233f0a5a6ca7c17163e26ad5a98adf09d2164f10f866ad562117a52eb35fca2eb5b21546452f6b92d7428e865b67ba4b91dec93589bd550c36495ad11fa5ca8c54a8c2ce73a50dd974ba08d5ae2aade568b8b3649c864695c2671b2ecfa9d297c9f47fa6cc698974e72d2d68952ec4bd70a318d85a349598d922a66e6708bdcc74e346bedb3c2716d9d0bc5f773d2c74a31a34b88512f4b58d979f59c6eddbec87b1da7460e5568972a317aeaa732104426a6c9d683e70b3e88a42517c5cd526f18adb7b312a755f3e42af7c594c554e73563931ae8e1ae749d36bde8550d69ae0e82db19b1d19cb4d9d6735c6f77ba15838cc45577a474ea254a6b6759cdc674d2dac5d1a318d4b6356edf4bb5925c56a8f20255e878cad2abe2964692ac530641d1a21509b19499e1984759b348da42717ca7c6b1b07d6099da0a75312a46aeb2e0f850d09330e83e2d9a2294bfad1b93294530abef48620fd39ea94e4bac5d07ce4bf3ddb4c9538d54fa52067a9d4a49915d4ee7718573250abcf7a36dc99d738992d8b22f959efb526b9ca54c499a7e6107299262afc755f393531bce16b6df273d8f7e5f752a4e54532755cbab94e53192769b55b6609bdca7e2cc649b3a4e3082208925a9726557c6693d251345ca731686c596ca632841977c9f8541f09464e5dea99c5c57696d8b6f63628b61db5a616f8ca538b996a5a346ad4d7ca7383a456be63a34cac195082eea72e0cb5dc293b7a74ac6dc9709b21184990a41d164df093ced8528953273a99288c1f253592756145d26e95633a3cafc3d715b58eecda96ad90ac9c9532358d1915e6939572d9d1325ad94c2daca124e655d2525da92ed373db11da2a7e60f835147c2187ad685660b6be5082df29deae5d5ea736f99c57483d97465b862e377ceef739d151d9153df183a4d6c21391e6b5d2b0949f4655ee34e319420c2c5c65ae5775eceb4a794618c839f1b39789422f94a587c6479b9f89ba6c6f728a0e528cdef83213b2d91b46aeaba73d31d2941784da0dbb153638b4 [340,3395,3490,3832,3901] [935])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked19 : words 19 = cells19 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells20 : ℕ × ℕ :=
  (decodeCompact 29 0x8c1525c50893a0a9cef193d1a73d6e9268cc2d8e82ecb9b1b56b5b38d12ab29527ee0465a11cc5ec7598e43a5561da9a2a0e659a2d526e84618cd6b4c36d34a96c5ba8943e0c9ba344aa6d5b1f42b9b67c8deb42b07762c8be4f83a2e5e6b0722ab6b9b25c1d25e2107cd727394d6b5757a9d2549ad5265b7b6758a28f78e11c3cee967b242aae9ca6e6d231741b1a41ef3ae5c3ee31842ec73eef92e525ca89752334b946c3e5a8e229a99c661a32bacad64d4969de792d095ae3944609dde569b39cb3d92ac9cf94506ba9f0acdd35c1f16c65c941a875d948c9725baadb25534d1b352f11442d383ac9837cc54a46925596e691ad6ad7c2768c175939af93d9754a1369a0c8425353d6c8dd378c5edb42d46384e0c52f832526b5b09ce8eb5a699c2724a583751ad8ce2b7e9ee9ca39932117c1517ab135296d82e49746317ba039414e415d3a66577b629c49af45c8d7be7852e159ae13839956ac963c52b7c72a6a112743b62428b4419264e3786598567253d16d74232e62b09b28d62dcebb12f915717d17479e0d9c25073e114b9cadb9515ae6c66ab5333ae84695946b55526d62a0e85de896a3561e528c1aa231349330f6c64d8dad1bb9983c38cbc58a3330f912b09b54fbc24f576739e8afa420ea41727654d8d26e791b59dc3984dcd75611ce9d6adacb7c3d532dc943688656b196154943287e88e541d43b92d652926be74a45f06a1c6e46b59b5b39b5303d634466925c11392631abeb08e58a9e23494f32c520d5718e4adf0b3a75241adbc9ac9c5925671973dd87416f4bd6c54a6dacd328ea54936157a5d4a36b344e52736acaddcf5794dac1b543a92ab8d46cdf09c664e4a13aba3295629b3e76c5f3573a2ea656e490525aa507318e63e336df51ac64b661f57c66a62153c39d26aa2d8a2b36a2887ca704b1739adb0752475d6364d1b28b52f659ea461f69c0f37266f65e10922715ca2f9bd8955a0e96235ac5b69395693df97ea2ebc5d33db6a691ea8c95063ed1641b64d5cebd18d7de69a3dcf636736c2b1a31495418dad5ce799f6346d265a8b8c68c71a33b9d2b95d0da6770bc730735ec321b58c533aba1152a5999951b5a148ba7162e3755d759add2ac14684e368462f7dd908bf513c9c78d22f63e1294a8fb55cc3b5b88da6c835e86b2cf94e0a3c9b493dd09c99073a906be8eade4a83253ab199749d364e397a6109450b9366cbde2f9b9f3ab6567a2127cd1972b2d5cdb0844ab72e346462faf128625ed715cd1d650a3a48bc6b5945905ed776ae5b8e6b19baccb2ee9b49f76b9a983a0f83a6d4c6ec856f075e77725f58c2f63bc925c9d17ce5484214dc55083e503bf168c952a56ae5f23393616ac9b06d2959529491ef253e148d9ac8530ab49b15aa089d5d3b4fcc5320f9316d2a96e531b3cc5aa9d61292f0c441cccdd8cbb6336ab596b610bb9726b1556e6f169a0d8b1aad3372841a74c5306ca8f766119b4b227ef571d8b851e99b5339cd557b51923ead1ae4f6c20bd1d96736b16c56d5b20f7b9d08bad46caecc9d69a29cdde5f4cd3068e5eb435716ce4e9df4d445494559691df16c18b1be5084e2b6c5707c62e3e16c7bb127520e43610d26b4335b29b1f179e2b7ccb3842afb1cedd55cb8d2cb4c6928ba4ab36966c54dec8f1bcd31bd12eb62ad5ba312c0b27be7194dec6d6339b1f8851f5451b15d22e751d89599b8c98e535536b5e95be7d0aa4e96a904462ce9cb1941e464a0dc395074a6d7c58aac20f4bb14849d87c530946743468ca1d5593e6c90e94b410faba318c5747d0b5e56cfba572642344b593c4dc56da11cb6a8539af81a97ad9cf7ba0f85713301cf6b2caacd4cdd1936c6936a5f363172b56726adf07c5ceb66356ae247c5ca5b69873a303c119458ca6e6d0a4a8d52de95d129ad1c64560d6cd2f7d576a1a12b29ecbb3299d1166d1c96c6347a6a683d2c92b8b6b60cbad2c3adab651767e9d1bba117516e6be4ad49d2d4eb57d24f73f93941717ce335592d82573b29ef9cdceb466e3b5c7abdef72df35a8c67f32e773bdd3d4da260c92e508becd48a11abd77836198616e7c5f1966116a58cd467081f0c645ed3cd0f75a5253e0e5ce2f8c253642744998dc3a092a26c765f1ab5506ce479e64b6458f5c92eae6515bd8cb5eb685d937be54645e98e1b25c1f49c1a8b4651aadd2855ab845f483a33b4590851f37d9b173d71bd2f9abd1183d4fbcfb145e6e6c1e64ca5274655ac1576b153ac6488368973dcd7375193d0d42ecdfae516497199e1b941cdbcdc9924f3ab16c6554f821b15692a9dd0fd4a6e556a77cdea93d2c8ce97ab24e9eacf8a1d49b6315de32b3607821537aeb78163281a50a75ba2462ea354bb460e9c6bc9b290cb1cbbc658a420b6486e6419874daeb496e8ddb4942ec6be4e94dd25984db54f46bf718260b2ac6f8418903a0c7d2687e92d82dcbb5ccf8ae2bcc2ef726949c2365d62e9ced6691179a70c5298b656b3a4da24b23166a978d36b7a4afae210eb22672d9f662476c2f65ba4d6d4dd5c2339bab6550ad621747ceaee5a152c62a6c2f0aad9134d726d6315ba8b5ca70bb54a85255632718b657c30d4a4b4eba9c8a21559367552135535d68c2b05618d5ba689193a9e52dab390844f26269173ded8498bdb29274696845d06ce3293dd5c2daee16939cfb583cd18a2aeaacb489e718c17193e4a9327346e8a4d310a3f93921705c6fb8bd6abc251ace4c92dce7da079c28c92d6e666cb65a947c5f2736b1735197c9ee9ba4d851d07c14e35e8c8a632ac5ae750708b90579a4fbbeb299e12ab2ce7a5f79aa0e8511592aee83d8c7666e6c90f9a5ce7c9b35ea488c9a6abe4e43a107be105bdf2fc18b7c6cb7cab48320c3c294b40ad8ce0db56535cea6830b79368a7d1d18bbb73a50dc56131420c8b952639ca8b62abb192bd152739dd69ab6dca1084e4a6d1778ae0ebbde57ce6ea21d03336dbca50242729d54d959f38162b7b96d9d694a3691855b093aaa52e7babe1c8b5ee5a9ad9e24cb4271ac24c5b293a36533d6114932f85296b662e6ecad8357955e1084652541705af09745884c12db3f2d7bd7171e2abd12bad9b39c913663ae93ed34cab143a2d65e4bad5c652e4e7ce71bae998ce06721af632146c9ae3416c73d879398b74e709b23354dcf8c6ad61e557dd4f351b69e9f47a5965b630cb97595234aa116b1ae76c1125368d8361874710addef3498ddb7926320db41f08c252979ef65d287daaf6e16dc9dcb8bd308a96d72a637b88e84e3474db243a11c2eb071e776961a641b3bc2364d28f7adaf3c335839c88c571942529ba50a46719e290741b29ae9163a70418ec91e0054ccc9b4ac8ad105c551d45af85ca9549ec25a7034a317b16a742d1859b06d5328bcd46af0a741743b94fac5928ba495c8d6a69283c5a62d351a32aa7caeba49cd7d673a1e38a2e7f5a78ba463482910e29ba7a26e3ceb3a2a62c328e93dd5b4da88cb6f441ef73d548326e8c26e79171d3d8aace3055e3063a147bdd38c0d3625ed7be6c9b54883f117993374e3175dccbe6ec35d2eb41347e22e4bd15941cfb4e72 [260,1353] [144,2485], decodeCompact 29 0x559d0e558b8e2b08e952639af4cd0e9a1938d1b355d338ae6c8cc69a3decad8f14c6158aa36a4082962177e7136e0d55d1767eaf442a17853197ce6694dc8e35d09c1b784db382e13a72d472d1493e28c41898320c6b46e946d6dcdf25add194df05ce2b421ad53271aaa0c83b76d4e8fc4e5363a914d22b82e916e6ab971b07670c6b6d1935abd2e4a72595bcab052db65b6319cd096524e61a367a69662a93956747ca12b31f46ca8d7552dfe1d65d252775d38595172e93751a58e151632296a6e9954ce64a6f56a286a96f7acb064670742cd8313783a1e752126d2d75b2aec5e6bb42097466c831aba48c8bbe16ba949a3e128caba5b0ef8470ea39e842a502c20d8a62fc2e6681ed1a52ab83e75645f23be74c39e9956968472b93a505376f62e916d950b570d9c54c946769baa96c69b8399769dd87427dac1f095acf5bd374b23085aab8d54d2b4cc8d1b285ecb4594c80d4f653129e17672a787ddceaaa8b7fab275111c2589a2211c42b08d51342db69c5935c7a56d5d46a557b2b37bbe6d9bd0aa39f9b4d187b4cd6552cc471675113961dbb45b27ddec6be295b16d9d62a6c6cc7262da32ed6d6d2661ad8c22db35798ca174cd7288db09c6922adef87d34a52ac5b94aabeae8c0f07aa4b921eac3a94cb9b38b8f3b5e804ced005deb94f2b3c207a4e2cb304e541efbb72f92a737c66b41d4e9a5c9bb27194af28412e6d525a99ad84e8d832d2839af33e70cb96a341e48cdd083f361cdaa75d6e74a4d9d08f9b6cb8c5f5521f47c6ac846d763db5ae65270a4f52acd746aa4d294a51f1459d16b9a4842b18c50c8c26943aaa6b9fdbca53b4d6852d2abad728a6184205482e8f72e4eabf0da494894570c3e8a94ea545278647117d2af7e24becaeca41839b5127d4d77d6e87c5b02b1b17c28cdc1c9c69d3db62e6b6716da4e43aae946aca36cf43e9896fb2bc208466305adf334b9062d4d8c9f5736112c4cd83e7763dee8c5d46b5e76bdd741265a5aefe211394610c31ec7eeaba422a744e896a658b1d084590911af7a9b8932725cdd08454d2ca0fbd0898417983a668de0d5d68ec15eb6c65e43bea5b1b86396ea4a0e7cdc7619ac6bcf1dc64f99e2c5c630a66edcc6148c24c9f0fd9d20faaeaf52f53ab5b7746f1b4d6c7c6865d16f4c6bd3a0d2bbe34bcd6d54a179b5ca4b26c7c66f9bd2a4adf48419783e545c11c921f4442fc8c1d1acdf672dad94f11752097c68f5574ec35f66b30b62e508d990ab663ad27645db1941b1bc571bc58c6b5b68c258bb90b2422bad9ada994a34e2e5218b9de709ee35945729b2568463f7c20e824b28b4b18b7728da0eda16e0d9d45b2326d98dbc1b06d1cd8392aca5526594dbaa4f51e2e7d5ae84eb4535c97cd72bb34eb421084e4bcc531a5e4e7be29a2e49b5a8a4c26883d349a5587394f9da32bae2e7466d5e2a6554ad64e6d8c1499350c7d5b776fb29cd0e8a64e8ea166c64b32a927cea7b2ea79176c5e6178cab364df09d5ac7ca34c40eca55f89ce52addf292e15846b29b2943c5b1934f1abaae926315e1d08c56d732ebac5cfb25b0cd508a3632636cf634ed8a5d3bc6128c16e84a0a6c6b8bc2b052d488b6ac95e774baee59df034d097be257d8ffbca7386230e9251945d09c210abe75a26eca1b2d4a96e8360a7df67d12747be6bcd6537d2b7865e7a31b173d715d6ed945cf93e92ac1ce861159d1cf5426fdceb18d06e4ad125a6d163a93bb4ce8ceb15be748b636e456e8d60a617287bdd343a4c7d24d332edcab2b9d1c99ba8ebb90fa46327411785a8c8c64c8b90b6a16cabd709b62c5aad48452795199ac22f72f2d526cb6b98e84a727a191b49c962f347de6ebbdca7b92d936a7636d5a4153be5af82a4eb44948d3b6bad2f3b64771204bb649dc6b382d526a6ee5417a5bdf1451675a66f73ea453256735eb4d5d85c2a835113ada8c8620d9ca0eb35664c2935b216ae2732e1349c1708b5b28b24f74990625cdbcd2d946ee9b12f43eccaa8f64563ba0ad53536b8b26ea399994a167c9dc925f27c5d5941f27ba093a3ce5c2d565970b41f68512a9355abb53292835540d24b603a25d04d5534b4107cdb4b452e7ba13a09557b6b1e430e7b29383d5da2e26a2a53be60f82a35ab0b24c61168ea89c6377b9eb6b4f15be8f899b55ce2b63157ad26a820525c1597494f9c1f14518f7d176a5311e0e0d54a0e9ddebba9eb4466b7b50d6a1b09ae8d8298a5baf189db779d5293e4b6198c4d2957626b8bd5464988b66523b51a9a9c182af6b5ab26e19d84d316c7949320cac2ab9b1b56c5ae6114e6a631a3f0b32eb3459b03b93295dea931f1761d17ce7c95e87a31ed9465055296552ef8b6244c88c74df594dcd7a9af94a2e619af6beedb5e44851f3ab728cb32c8bf5183a73aba6b9c5335b8b16d1926e9d0851584c9338cda57417acd6cd7ce2ca51d465d33bd1d79299973e7a8cd8da299b6b15373e116c3535d175bb20d5bb3155a8d8415e829d18c4f165572b39b16497753dd49b5916b28e6be519365384188ac252751a891dcd35ef5836308b931be5ee7cf106bd8fb5175776118b97493a6da250f5ae129ae765494fb46126b22f93deda41698b96ec67af6310cacded632936b9d97ce0e731d34c693756b07b5d68398c5c4cb7ea508c3526b5d5c2e13bb62f7ce195b2ec941857095264a76939d1acef4a4611a4970a3545c414e7b133cb1708423396c4c6564f6c550b406d84330639cfa4eeddc0b374acba4de5551e76a5ab6da507e38f63d0b5cf2c29eb5a4db4949e9942ec92cf45c969b173b6aa4aa2e6bbc95994d698c5f6549f6819899e65182e4cc45eb74b138ca6e9c24d91e0f8aa928538f6c92a77def2a5e66ba32715304d971b6d728b2105ab758466f55258c4e2e6be8e839f4a55f0ad2308ad4d552b594692431cfb34d08c48b8ba7374e8f8b576a2daebca31b75f4ad9cba433373ed2a4a268566962aac8ba309197b8458b7c270a37b31d1ef5c62eab5f744a9072d53941ab72d70642117be506b573ad22e84e0a3b6b27c60d43e4eca5d86a9e660e2da3db1db6eea36478c1f5a3d0e955ae8ee2e7ba0d3deee558ec741ef9221b4d5155c2105becc65d6fb61b19c5f3456f2756d37c9b1a424b5d9d36c7107d530b4db36269059eac62a36840b39c5b75c254752b56c73163af26b9d25454c7b8f795e544ce184a5668b9568ea0f93ed36dacb9264b83e189cdcd8c54d64633b45e5b32583c74c735f29e251ad2309cdb21be18555894d708aa26d8ae4b3d5728cee77d24ee5cef73135a4e4d4b7565c1c7c4a4c62cd2642ab7a20c951f2b420d4ba390b62fc4eb7542324422fa949784276935936b1acb8ad2945f374d8e8b9786e55193a199d647d4d142ce7272df194a3f85ece545516b63694df17da365adea6a1e772da77d5b5ac6b59b0d7d12cd8188d6aeb1d2ab25b632a3df88e2d2739b284e144428e6d590749b0635fa6be6f23e05332499ae30b55cb739ee9352f7324e4c51ab4bad3c9ec75298a3a1655dd064b0c657727c931d5996641f29a1705a9d4aa6ad521e84b18e622acec50b452cf9130c53e91 [287,1697,3327] [335])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked20 : words 20 = cells20 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells21 : ℕ × ℕ :=
  (decodeCompact 30 0x6b9b19b6b070a714a2287aaa78feab74196808c683638696a934d91f314d5be3272d14a45b0aa20985d75719ec9b94993dee7a8cd52d8d6b20ec3b0a631ec931775395683714a4e3624dd77a5b69deb1939a814af63be714ddcb6ca0f6aa959a98b7274f63228c214f7c1ed53acb95f318c5917a1f162cee4ab51ebdcb629d17c55a8d2565a5712ce6f5be8f7b54954ad37b56d639f534e239acef644d39cd2f43910719b4636a94408d656738416fabab3a3b266b10842cf46ca288298e7b4e911d4c9450b3ca2e93a6e6b0cb72a2e9bd708b629c45f1948ea5b96aac26f5b632ba0ee7d2509c22bc26c98ce2999a126d611a2d348d1ec2ddcd4322573eac6d24f7c4a968654b39b73322f74e361aa0e64a3183d11939d4bc4e8a41f2aab717be0b998eba29cb82e094c9b43e5e984cf55ab90652c77b5ed6a5ca1b9ab5a2534623042dcf11eb78664d75e2db61706b1af73d317366b8dd905d6194b6338b30db3a6c5c98f725d09bd75ac1e86e9aa938989c9aa941c67c578819ec514f5545e9836e48492cd554c736d184e15bc990a3101639a7341ec7a995449ee5c587b454b9ddf7b9a706257443dd55b287aacd15d36e7a1c973e70531ab7bd125c91583a48b1dbb5ae2b5d69894dd27a5f3635356c52b635e87248f64b1385197b48ecc492f63e70b4de922313432748b1ac5c2106b5ae8c96a7a243b50afa95d1ad58f2b192b268e4397161eee532aac358e7c66a9512a6b94e5b8af835907d28d441cea20f3666f05b9aa9ca0733bbc6560b33a0e541f29598f5ca71cd9f085a6c824f73d5732412ea59366e6d5539ae73e146c16b725ef82debb6130939697a58cbc0ea7398d824aebc592452557b993a4a18cc90d3ba6d92e3367272a9ae99e2511b18ca55ef9cd129ae4c6498d941ef82caf73552bc1cc741a94410d8e5ac8ae73a35e67b1887e250999735e1a856a4c7246e7e9e87424c63dcc73d6ca21f095da9a2a2d852705adad91a2a736c86acd66b990639ed8263a6a96a9296882a29db16a835cc43d77841ef52dce54df2629ef8ae15bca4954228531b169ea67c4d4bc20d6e9f3cc630739ccdca2f730eb93f0a6c5b25c6959c7135a1d26aa507a98a64603a41ce24aa8b462c9c9cd4d62f696307da2a842718cdae8baf39466d7314e9416995651231318b6885a24bb467372b46bea4d736093c66c344b2c3def8c6adab9d13b5524860864a0c699f87cdb87b5696c5a9831f55d1ba6c22b6adf17ededa195169d866cab363df68522c3ad70562ad2b22e8406c7456f93a52a550b4b6515be33a42483b9eda42917a2516bd976ad896215254ace82df6a35eb6c225839ed5521364df47528eaad945a62f7357023dee591514d5b795df45460eca8ef33e5c6bd8c8b6129493254dd26c9ec825f18adc8aa9135c22e6bded9390d5a6f4739a9131ee7c2194419144db681e68ac8785552cac618a8670d558bb0f32d2dd28c5126a531ac66272fb2ca9aa42d914ba12561d44bd957ba776c1ef7a6ca82a75ae0cb9d9f05ca068a9ac6b5149ba56932cf6cdb2a4cc6bb9779aa08835afc1d71746d2a95e7841b58394dbc2a9824f79356b4c211a296d19e4c92d376aeb05316d52aeb6de8e53cb183a85d19e46b9f183e63459ad8496d6c98f8d0c6b7da8a9e4f84179bb15378e75a3deb53d90b41e6a65ce65a672c22fd4dac92a4c7515554d2f558cbcb0ed7bd4aaa8d57a5649be716c2d085ded5c931b49308b2b210dec8baca7cd2f5c9fc045d07b5736da099b97f81e92bb1c7d2e107497282dee7b30e6494ca51f181e1192a8f7320c8b62f7b5489a9f1cce0b6493645ef78bcd27cb0e6358bc3def9c163a44b3249efa364699b3844a3234a0f9aa355b57269d386c689549ed1bd0a8464d6a6b04a5ad9ba3451e11ae24a6bd6c4aa8a63a8f83d6a4d6689be303a68e7b1f36a12c2b12f942b694a837ca52bd64d53910741eaf321a4a2146650f3ce6cba9a89611034d4f7c92d841016a1f08c970528cd83deea2d78542a94b934b3d4cb56c99d60f645f025515bb92a8b5d04a66a83e7382dc7baeef03eeb4cdc2a35d0a49cc88d2b4a67593623b5034f2dcf72246a35af6bce79d1908a6517b9868d18a652f35b9528c4d9d5db2b35724462483570a29b37b9b18be355bdad81dcf9d50b41dd052db05570b7add353a768be6faaa8eab284b5d517c22e63a2b32f8b936913ae302cd697b1d14b1aa33911555b55da4e8567163e13d89b04463182a306d2719c34eb2e2c8374e939338523014a2753b487ae2c9ce6d2bbab9c0d58415389d8c76233625ed662cecb94a466cf2a56f549ca9bdaae1b126d6e774a9051cc9a95748a1c6d81579453231a915b967d56cb3e58f5a28e8c5889360f7498c5cdc8531246ab2e725696b58d6ce3ca222ed2a0d4d595492893ab53b222c5ae50631765da2b552d38ce26dc589ba97185e59b262ea31ec9c9ec92df5939a05adea83d2d325599d1eb4d1717baed6218a9b8eb462496b2528adab6ca33ab16ef38f87c1c645e90a9212ac1ae7c530caaa4535975c6c94c5f7c464f53612a29ce33ef27d6076bd8b6d1ae8e36b6412e8b6ee5ba1478e3133610518a99bd4f92710c39287ce0c5528982d8c70e2e99f8f5aaa8a316b7ca086226a6690b5550e9ba337c6055b29272903b302ba24d05d0f1a56359c25275d8e9b2b85c5115dd57342763e90b5620c7c59151136ab1ef4ae698baab6ce4dab7178459162a6c6314d64a91528ea5ccf3736b56de388358b8cda97c16d921648be4b6fe4ea428c6a2309aa0e82eb4946516b211649f26c0f5535cd9320a6bcefa472f6466e84a0dcc1ee861e9725b7a99c57ce8a83a8a9299472a12540ec7c571839944ad048b2cf9c20e7d6166a60a6b1c4c99cb6e5706322a7c92f4b9f26c54c9414d931f0a991182a50325ae93e8b735eb66908daf065c58b64def6a9f1ad72a526a25c9ee6bd8face2a13591aa18a75174a4ed37e2727bd487a2537417f9c24f935777a6523b56e9450ec394bac1c97c2286429273ef58d58e645bf7362e62e0d52d704ce746ca0f73286ab6309b590bb5e88d19035e4c3528d9a9f26c25972d2c99a117b60e90e7364db42316fb192a8a32f64a7472175535b182e718ddce7a611646537b6888396f9b9888594864e0f4b149e3eed82f2f7a510ace33955ef6cb7142e288e9f37a90a71dd13adad7aece4b9b39c1da7a14e85e0e25ac7adf527a60e7d6438b98e73d498362c7c08b42d88cc928a5dd26bd8e4ca2d4ba107ae309af8975a6f7d9afac24d3a9ec6c5b37364e6626663d939b60e7aa749b2aa3c18f932e6b38d0b353159e730ce756b2edb4d27933262d1972a5f64368a7aab732d348620f519b08cdacc4da79c5749320a9ba565c9ea822225c18e84caf5c6366b08e3456c6b5935a2734662f3a3381c2734c8b6ab4cf2de294997565df35a94d6c63145a4a5d99274d8c9b52a925af6a56c5cd737414ba35d242d2a5b14a529f952b155c4f282e8d5a1977b9b0321afa64afb4e7553e5874910726d564ec8b42956c64f35e33dad4e934c9a51287a959aa3357c9e94b16964e325c60c83a12 [1268,3315] [4074], decodeCompact 30 0x8dde564930531532d5b574a0aaba6f915f89ba55739ed7c1e76d50f9bcf134d29ba9f25a9cf955329d550549ac7a95075aaf93e0a99db183a6c626656b988a3d9465e47c318e63ad87ab2b7cde479e4bcb66e7ba10428f6abd7c629fa5a10f922f67454b63a528360636dcb7be5083a6e61dc962450536057a74c4b6cdccd126ac3081d12739e873a6b92e8d9d2346aa899bd974dd929ba4a726106ce4d148cb83d936aa33449f355e8f2b9fa981b076e0c945a95256e7bdea7558f62e719b217d25d05c5759aad65b18d61e6eb32745b154a3a569ae7559546719b2a91f84298b7b9ae63dde63616c50f2851117454a69e0e7528e3cb2993189962af642995c68f815943bee1638f085106649ab615ce93ad35bdb171ab532d897b990d5d6a31a927c9e74b597258f08dd2b73ace6bdf054cab7bdc89a691630cd5c2ae964f47d14a9d5ac52e0f63cf26b60c8be29a4dd3649a49416e73dcfa38ed5ab6b4427274532929a95b2348c05273e148ce35e3992739455a94e8b8ce5c9ad42719935f53b24e61e926b566a250c6b18ba50d5542918366b7c5cd84131abab28be2dd1e0ea99d43966c81ae6945ed8471344166329b65424c52e6d748cd939cc7c1f2546c7c4512ea26b7b20e7aa909c5867e16e4358c6c56b5b6328460734972cde501acb87ad0daad0a73c8b73e33a5254935e6a4669a118eabeaed458c8366a629a9655f76b2d394a3491dcdc19b08e17151decabdee610f77ba893951274ecb79eaf7a32aac14c4a228aedcc749285cd5463a15528d27d18d4ce08a2113a25e77bdd55c94d849d1a2a2e6c53335a64c29929b2ae93cca9a1713561098a0b721b6310b15d1716bd9051e349220d7e5cb4a54961d3773d98bd5f15316e7c008c14b2e56b765671622d441d4d3aaecb5d0e6718b9b21499d331a92f8210fd4a71ba6754ca6b49e1353210e3df47c5548c5afabd6953dae726758458b95678a9a09741929c9ce7e8d8636335c950651927c948745f0a2a5164e0c63a8d6eca84a97273d1a6d1b274a8a6d1ee8d1f2a1dc97a2456a53199dab51512a2ad074d918c90acaa2d615ce3520a7d230a44e56418b8d0e6645d194a861d1324b2eab39af5e16e449939d913746a8b32714d52893530a3ef081d6d92e72ba9068a6078398e6462a8a56e4b1eea218bae9ec9b6944359323c8b4370d7226b6420c5419a829f2a2a2bbb186566d672e8b331f47a4cb439d25ba114b6914a18e75cf5535573ca299bced83ecf7c2ea335e96b5f093f2674ab454247549d1a59d173a135bd2a9a1aaa1df0ba56b6d253639ce648cd25207650927c1ec6416e6b6336a6747c9eb8cf965b2ae6c62e5c2334ba90742b05b1b17b108725927c92b9ba0c6bf67b3089ba68d7b970652907b230731ee7ba485b8ef9d593ad5ee6bde9a1d6b751ce555b48718f6d4d313e576ad148ca0dbb5ee9524592e2d894b28451775287644f19272f4a9f37aa503a10d9bd715bded729ee9c60a845ae534d3ab272745d4621aebb28865ed37c5ea7a9af349cdbf270e756164a144920f4a8f08384b5a62a9acee6b5ac6e60b4415376d79946159bc689360e9cd535c6ca9a1e7745cb74dae621ec64e907d2907d16c9b9af751ee9ba2ea41706ce8eab950cc9b0709f94cad09a91491dc87c18a4a9c96ae9a729f05d0f17adad54129891ca9496d8b1317a5ab956d063e6d4350e7ad7263b2da9dd55472ba3aec75e0c3ca87844efbaa8c5b6468bd8e6cd0c732373ea7e246549c66c541f063eb06d5f0616533b10a5c10c52547854d492d335ae528a9b5539ec69ea76d2ca651b45ae6a6b5d495a139b9955da0d8be349214d8bdcc5be2e3d1034adb293e9b7c598a390d2b50b5a96f59f317554f6263665570acb32585556b8688c953732395b18c73a795c9ae7d16a4da6d93657745d47a68a53a8e3c6489b1aa741afa21aa74e464ad29536d36c94da37317396d3ba6ee994e5a5ad7ab8f4c990bb1f3429ef7316e7dd70b49d6aba0d6ce2fe0e2f6cdd0adcb67d92da3a16752d13c9a8bb20875a098318e7c6148e1509719644a2c93df66a02ea4e139c26c1f2906c6ad44d895b1b2593465219043eea6c60b49a07a48ec725ab73ec7b3d939b84d9bef574a3472ac28468d82951ac1cd3be2f7560e8adcc81d2d6e9e942a6d84e31845545b572aaa205a5aa49e0dcd353436702d2a59b9ce6c9ac8421043d327b26d7ba5264d8d935b56cd155a6b1cb4ce71932841f14a2ab5357133ac7616adaac0c8ba2e8ba8f7c3137200d941a9952117c6738bd785420b5c651ac9b11b1c654a7353a8c6e46da356df8d487c3518b1555f66874cb0cdda983e15b6e9195aceb4d2eac554aca498ceac8c1c75c1e64c5d68427084a2d5bee092a26bad572a538b396bb3a127b5646be0e52a3073cf77360e8c1c8ac56b83e2e83ed461d0f7e5ef73d657b60d954cba320e9266a6b8a0a362e75cf09c22c52a4e9c2b18ae94845f632daa54e53aa24b6d5ef55e8a636af925ac9a54b9390b622cd3ca7463e959314a44dce6c82b8a5ae8dab24aa4c8c5e46b92e83dae541155c3d489a6d7228ef1aef8b6293a1efab9cd62a8c9b4c773df1b26b51ca099add373dcb6bab0cc1aa3462f468ec84cfa43e5052e6b83e916ba0e9528da9d086596c909f462ef06b2368d1faa152d84e113b5d3bb2897ade78ba2e59dae79f6b7aa2e8a634951f4731f18316b451e883ecb8d2307d447e4a598c58b63d409c63344d56539ee6a20d7378b64a2e729ea82daf9c9d1426729da4c6df6c535f0855ee722cf6515462e0ca3688831ec8b9278c9c7341a88ab34946257e2ec74630959b47a97b921ac6af167b665d39ed5ae924a4d274e98b39b78c26e63a538bd6b6555143212b85724ba3167e559c6d64991261cec6219a5b6ae82d148ae347df06cc22b7c2759b6126360b7ba4d3cee8a3a227ba095bcd2555ef642099ce5092d3273e8c7526f5c62f5ca4c52db44ce0fa367252e13796ad92e156be22835cd7625251150756539310e5c98b6d68e95a66591d27b56f739af6c56f8362ea52082333253d0e5b94d3a9efad5ab739d3b9e329b60e5bd333b6545c0d2631b57b6728b50e3a1e6ac6aa9300c85a13c46e65361213ed0935ac7d594826b63a72eb9dac749ac1c4f26bd914ce0ca4594971288b94e9315052d3836dec63dae4912754dafa456ea36b4aba15b4169b2f2d3d56d8416c429eb8bcb2ad20d75a4f72a6abb625799aa7a9e5a42118d16f42a73faef15b5b09224f33ef45428e339934b98f82d084124e7b1503998ebe8f5b669052a344bda7c256bb5e0d7bd0c6bd4a830c46ad917329083e4cbb9eb7c9cebe5b383e7393512846958adf4899046adb47ae8b9be89a09247ae5294990752949902bd3d4eb5daa8df0e83a4a6558a445b67b5909a6553c206631f604530945af935ce44b2c8b6ce9b9e98c9b37ccf053a099b8f34ba3085def9ba48949ea6b96f5a1543ba31ba20eac6ac6ea2dd446b8adb1ac6158c5d2711b25c2535344f92ed3535b26a22e759254a18f93d8c6e1ac911ca44e103c9167a1b5bbd78501f25ceaaba64d09e05d54876bd74629c7 [26,1372] [379,2334])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked21 : words 21 = cells21 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells22 : ℕ × ℕ :=
  (decodeCompact 29 0x8a9c9bbe92645eb9b54cc3a1063190499b1a3ad16d5498a9f274a4f93a498c612d5712ad96a9a6cc7d1516ae6ac49eb9c7186b61071d6163d0da34ed6ce6e3c57082e107d5b7641b6832b0bae115ba506d96d941ed82d12cc1548b5f6abe71d45519caca7c65784e0a93a8c4c2ef915b493e4abbe977c572785afcbdda74561acf105c1e6854f2a268a5e26baccd29a1917cef4841928360f641edab90a7da699bd138ba317c2157d6b4a5275722d18427573dacb51738c6934dda45f64b94273321af4cab17adadac98b8b8b5325a91df5094ab1945cf54a6f5cdcf7b9d144d54cd8913ce13dcdf581f2b6862f645ac9c5b37cd36396727c5f3956966326b64907c4554aa52c935cf549cd6bdc3e19b18be72d4e948592c86aec6534ae2d929ce74a2b4f8c5f4cbdf199a716d2f091eb29bed59559255a4edd6ae9d12b55a4f5c633ae16a835852b9f49264ddaece731556464e9ca4fa9ed59d58f83e1942ed77da2c9216a32a908bf3b5cdb0b52b13a1699b9b0630fb745c793d396b2707e613b52707be70825cd6a2119edee6cd899b1543b3538ba71b62b09260b3d611cbdaf7a5d0ad66883d6e840b38444a69232635317bad08ae2f942146356e9d18a6ce546bb73c4a108ca6eb0ed4689de2662bb1eaf446ad5b26a8466e529aa936ad7316e4caf4bce5064d70a3da672db0b4e0f72612755cfa8d4dade2e6d951635e97418f8c5249d1f3635cb6d1138523483d7a91231aa9328be8ffb1d79c12b4d1f099aac559f893eb27b9d25b599715317b2107c1d38ba6ea2af161a329ca296324aacdac86172baea87bdec86f0f74a727ad5396a7184df22ad9a9ca2c3358f821cf5be71a47d692ecb8bd707bdee6b6e8819554ae946ce9a5063362e4ccaa666616b83150632759b98d951ef6e2545ba2d9aa2aa4956bc549ca6294c371849f46c9f0d42ae5262d8c60c455e05ae2a9d5e971df243e2d9b64b8c710a4a126a6139b350635658cdb07b92f3dcae83e7093e768c66e8ca0faca6d6b9f88ba26bcd8c45150542529d2175d19463190752109cd6a4368dc3f1b74729acd56749ad8468b599c964191aad447b9ef8ba3495f168b90d9458ba4d72a22db4433149e928ba0b755717d11492e558a6b29b5517b20f7714f8c9356dd6f2d578f56add36329c6948adf07498eabd758456eac2333d2186ba2942d7b35debaa2afa45706cd8e6418c8bda9755f0b3f2c8512e4a19b6b6d64d96f6c6b19e3559c64cac61033174529cfe6513c25908997542e144c517446b53188e6c58f6499391f72a4e926d5904369693acc4630bcef71a16d0ab26bac5f45273f4257aba58a538e95ea37b4d6a895d35ce0e33ecb6c6ac8cd70bcf4f5b50e8e5ee3aa4f7e9732b5697ddf58de4e635155cea959ecc7a5b4dca738ca13c39d37417493b4b3c250cc5f58aa545c1cc759b09bd757b1939416b35249b25336b611a9e71c39d24c747861d0754ce9de2e9cae85264a739f57d5b1b420c7ce186ba308bd6d7bd5584e0e6496f69daca0ce9acc69a4d8c8c90f81636264ef8bd308b96e3c5edbb9d293170cae8ab1a0dbae769ce34919ae4d9f2abead6c74d84233632659c196ba2f2863114424d60e12735447c6124be72545f75be67c366fbaaf1cc4ce8bed09bd4b84513936ac729316ae666bef06b9929ba508d6547adca81eea8e672bb20e9b2e7689ea8367162151c495a83b12c4f30a41ed63ad183ce82c9cf8b52f749917d17476273ac6307a4ed7cb6e779a8945d8639fa95ea8739cca4d729b2cf6adc674b09335af55a56635c67e236ae62a4c670a42ab8316ee156e852919ba4b95ef492668959eb9ce6c5468e63defa25d53a5d14d5a8ac1459bb0874451331739c553941cf5ce957b1eb9c372656a6a4a0de4f11cb19254e8d748d174e119bacba25cf6c67c5c0ec90e8bc421492a5094a646b0f2abaca82d38b35b093251a4b11a21cd2c6f14b8f250a1299a4c3ddea3b9d1795f55c272acd6d7b9ed7da0b9b9ee8b9398c5579e1aee520d7c5cb6be298c328a4e526b99384a546b6757ca30ade4e912288be0e6cd6b6c2ca9dacf755d053e8d7d2a7a412fbc1aca42f195a504398d6c9378c4ce452356ca2c73e11ab54dcb528ae1d07b6b3ace7452a2f3ba4c6a9b3b41d3a35f093df17c9b363d9054e195bd588b5cf6b9ef5b69391f713916d6c68fb5297a2e4e739cf76ab09bded921e946e08634f35c2b363dcd8520f9d9ae722af3da2d129cdb25af5d08a52aeec4568cc170a30eb632947464973189bc2894dd4f7da447357196652a4d4c84dd07d2bae42f3bc5ebf2e4face4b6c08d6e71454db37c58c3c1948ca73749f353e0b9b95054294db9d374727a3e6d8cd12546d0645ea955b243e138d212ab0f07c16a8da8fcc592949d1bb26c82ded5450e8cd144ed326e634446b46aab46c1688ca308a55b75a50acf773088b7cab29520f74152d55899e1d2a15d18aa89529ac8b76c8a98db35efa42108aad3841f882de47ba6cdb2ac6adb09497066d499d8ef8adb496a383be918a134649779ad8f528896cd929ae8b4e20f82e4daba70649526c2916ca706aad3c25ea631d54a5733c62f74211c35d0c2e4c71f39555f0aceb3d5d2dbab546a9914c60c5d614939e883e3172aee7e26f74aafb35ecb2e4e2324b6390a7ba369560872999a35c79525354213616948232c646ab8c58e8af707424d9b90d8a4af355d153d4e6ba336ed4a55a6b36aecd3359556d383e6b9ba0f6ce2ba41ef7394e8b2d66b5ae4d8d14196c7adf0d516d9bdedc3d30ba1b3bce71820aebc8b6cb5eac225533b091c5cb8412d6b9b2b496f6360fa31ef521ca84de68b56c6223383588b298b7c9b08a570cc60b92b728c5aaad235822c79660c442508d98b8cdad3a9f4ab26f1d65295a12a4e8d65a388baaa8b2318c2342756ea32929d6b2854c79c2d1b62304464d4c5968c315939d1a3a0462a5b33ef6a3e715424f9b16f54735bc56f7aa6da1e0d632d06ddd39466c82e159263384e3085a10bc2846b9f39597176ead1c1ad7224f6c9b0519f34c170999d35c587859f1a4d94851d742691aca87715ce9a175b35d18ee4ebc21873df67c61593d6c7cf0f7388c4c53884d908c55984d09d562f9bd734c57384690950d3839b7ac5b4652c9b46f0756316c26973a6fa39507b5ab3a9f44bde972a2b734efb4d6d6adf7831e883d8face58d3a910467152e3534db56b2e98394f32dda95508931aca41f589e67d499383a88621f0ab1e95554fa2e4683e357bdcebce507adcc9b635a4d4b451b26b94b54e74ab7188d969bc1704366c6ceb1636f59b68b4be0d75deb8b9b08b96b62a8e8aa6caa8f5a9ab3642096326dad69496dae6ae54719b8cd974b39d08c69583613a7676a35896bdcf6b6916418c9e9b96c9769c0eb6bd6b541b7649f022fcf65aba69554835125ced154e2b729778b2b3ad98f755e160e3174a9042cb85c1f464a098be08656d456951935ce8d60c65d946b60f349506a5ee954f591a36c49e93b24e94e306ca5992f2f6be47cd5f19c5963412e83dafa46b4ac1a69a9564a1cb84ef3a323a7cacd8c9548da0b61992a3231 [2154,3000,3409,3902] [2576,2771], decodeCompact 29 0xa31527362f72dee8bea886dab712cd7cacd89689955f395aec748eaa99ad85ab78ae334bd1376e6fe2a29a31fa529f77cdaf6e58e7ba2b61d0d651af7a96974a156b29289cae92dae7d62c44112b36ef755d6630f4661ce5d1f265e706c2cb3b8bd83f6c9b5b36a2186ca8836dd141d6a6c8b37162f6beac8a6350c27083a949ba935e90e932315ce4fa61f2939519b24c621e76d9caf414ab32d563546bcdd0745f24b16dd2dad331ad945c9aa989a1dc99a58eac1f3ab9d1ad62d51e6ebb1557d3c9b4a67645d3b3e4e5620b7c62d924a774a4d7ed92a3aefaae9469a2dac5f2946343f60f6a6747b1ce597328c1ea6ad899cccb461d49d9548c183a36af7c5a8928cb4b21a64295cc94aa57153b1b873dec8c52b8512a9322e61dab9c87085a2862dce9bcf0831d373a51aa1908b16e6b6513b8b8826107c60dabad16cdfb7b64e7322d5c4b3d29d1346bb5a18d4cea97a99b3ed7a856ebba9918c5cba5d70560c822d87b3e152428e555f22be7580a716b5f393192845cd94a7264212a4d4d7b6e8491546ba0f5564f8cd55935b16b2cec2f12696ba7a7118bdd1aad538b1946ae2aa4dafcb5a9b2e6b61e50841eb7bd316714c4d26f81e4e6aaeaabd8bbd6546264933a1353a0f842b764a5164d762be3563d9582a4b81ef3b420f53d6fd49722b6caaae936d9333ee49822a69c5b28c1cd5f0f1a2a736cd29952ed7421264e39635d37c2cd54df265abc8d1279390d35a0f94d96aae7073d705c1138e18fa5e564d2ab6b18a8db052365084d719420a9c96a83cb9c42278b62cac9e68afb59d9eb7ba0a7b2af6d5ef631d2894ec8d8f38b1ea7eed5aca90bd9ad6c94db3a0f6462c6b55154613741f383a29b3a968ca4f4ba319492a8ca56c9a3382d52649e9721ee8260a8324b51a6d8316ebc29b6b9776b570ac391a49aca31ea1a1edc620e8ee505f66a44a079c3105d1986be33a392e9c8966d22b8aa0a6bf0e6c22a45e737b9f3a464a8ced2446446a16b92e0a819b3ad1ef520ad846b8ac60bb52ea949d6a6a0842dd8961f0d29ebab6ad93dd19c2933b9d153def4398e4b22da3df46e6b1831d173dce8d131a4e0fa2e87939077caa0c50cf52d38aed0c79dc761dd1a51ef9ae319494f8a4f45b9ceacff39d66dce5688ca8b7466d83df39492aa4e6d8be6a7b9cf839f22c210545ef8b5726beb78b33285a1054ccf7a5ae85e8fb3b118bce862db375d8c74d0e74d36ad2d76b60f801e9c2e896ca796c5ae6acb3b52f795a0e5c90d74a547d933b4290a2950a4e309d7539be8f6bcb66e210dc66b5c68863a52a4a52a3c067c5a7bd1f27bd4c9252b5c0748a5f593df05ad929a9e7a462e9554a8c254abdef73db28a66c7270debdcdac6ac736719464d8de315a9945b38db598c8c62d959f2c3d128caac7cd4ab413552e50641d4639d55a22d6da196afcd95e857d63ab62988a60f7ad8e83eed83df28a2ae899f1ada70792594ad6993b0c3e1f46cd6e865308a568749a8432d1ab40e73ad13c990aaf2e8cdf13d9b45fe117b2114b24e54e4a9c52ec4931cc6488ab755bdb67e51372d5a6de117c6f27be8a88ef2431715d6b09a9ea5c77179f2a7424ba318f4c349ba5723bab15b170836aa9c9f1bc9f6885d06c5e964611555ed449726d1ef93551bb9ef6da988c5b39cd8caea9862db07cdd15d1d85a2b75c5508bd715ad516b1d9cb9a76c21342faf73e104c14b191ed9a5785e6f283ac7a4a0a74e495962d7b1d17ae1caba2aad4ae8d98c89e8c1b24eb560f652594a9d25c969549d2949cd6c33137225a3a936c98884a479c94face8babad13b550ab16e6e90a53e4a9b5ee7a12d849af9bea8abd945cd2d9d9f554ee55a16ec3737549b1a99c684a90452cd8c5d7aa90bd262e74d15c21ac8ca7354d8aa4a3083a558b60d7396da452a74e13e122d9552b7ddd3a5676842096eeec7b74d5cd35ac79295206889d6ac6a664ac6ac24e748f562d8d8c2726d18bddad1a32f5eb28c75af0bddf4532509ae1393e2f9318963d5252def7bc87955af4b9716e64e3ca49ac6557519485911742d46a9d53c9ec73f34ab5ac544d00e1b873a70799b36e1aec3173acdf1dc4e673d764e0d4349d064d6f8b6cd445f72bf2b43a17651b1644ef59acfac9348d6f6531736ca752c6eb8356be36926ddd031d4a85db26323449a28ae2d353a8da96e8b510b831ec8d4f584a735cd0c5d15776d5c63e159268b5c1cf5e617898d6531e89d2c943a5be46d2849f78320f3cd6fc198f5b7577a96d5c1d16c1937498d845136b195a9ad1356725aa6b9bab17d5d772e2d76128549517c6cc7c99284cce74e4f82e9693e717436b4c9f8856705420d841914362f839349bd4e41a959b6d77be0aa3db63ae2dab6539e1f5bbb907cdcd621559bd9941d8d6373533d6f935b28b951941088dee975ed4badd47c3574b6ae6b1116c8b17562e7b5f85b16fc459244a6a7ce4f729ec646af025b5a4db592d6c9564b7d2878c6947cecd421ce7ca148b2e98b54f6baa8ade704d1b262d547c1cfa5ad57aa2d43df3862ca8d52bdde4e9c24f8bd8a6d2098cd9c96a2d756d18b18a7370b5c9b883d8d33db1654ed722f15aa12e31ee84ce79a66dbadec9b9d25d26c931ca962335a14ca2ef1bba2f52e45931d272dd51219799e728ae6f749d38aa09646ad6ad16642b76416c465f9962149adaf7ae505263aab4f0db23a33ab99c690b5212d4214d12d08c4dd4be8f76606a392f616f4a3ed0522547de3c54ecf53ed0839ad8e24f7b29064ec7b4311625ed73b2d3b1ceabef2b5e6c867397a2293c6515b24e9b6525394d5d14bcc6938b9b06d8ed7b587a4feaa450a6c6d24c5f3a2f8e8d231659bab33104f1d09ca55a51dd5b8d843ab79398ea399588cc77b60bdc35222e0ead22caca4b5b88e951d36ab2ca460943aab5ade97c650629ea432b96d8cd732cd9420e9ba15bcab9f2db7ab20d032929ce6b9468ab2a0d936d17a9a78d192838ad925d04caae4bd89436299cdd8ab6928ba308d9ac7be508312c936ad7d953959737be8f850d7ae98e9de4e6ddeb8c2eb73e0f8ce471daf5596684c716461ccb35c93352b7452a241edcadd04a196c1a0d94cec4c69336211646d27be746b9cbaa5cf6bcb36be6b93ad084a47721ab735968312e939918ae99ab5e96690e5c593a53399b94a73a51831d7cb62a6ce34636d0729925beab546367622da2d955d23072615799957d6ee8c296839eb4c252c38cc6e60c7a1f36424b9ae8e7b7048d18f6ccf14514f72e2f9bcf164651bc6d4919ab7c4f374995b455043db1b3319a9f11754b76c16d82d1b4364753e1056b72749d242dcd841ee65b5414ab183de9a2eb16b4c5841f77f969ace85b6d50a2591aa9ef741a87cdae8c1aa8b692aab32bce90548e6e1e11b28ef931ed7c1afabeb055d8b536cf645f74d245badf0dadcea514bab66d42ded82e0c5feef8b2ed81a6c8ca7373635dce91871705298a9d20ba2e8a6d1ef7491272eb224a359ae4eb432c658d18ddb7861324b5916da6c3210c63ab4a599343a917430ea557091ed25aef89e95229de755989a360f54a999467579eb17c2ee9a1cd [711,1267,2369] [258])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked22 : words 22 = cells22 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells23 : ℕ × ℕ :=
  (decodeCompact 30 0x85936739757511045dce1356a5418f7b98e53f1209e74c4e2c69df394e508366cc55e8cc5ce312d2ab0f07414e8c1b49ce7094a8c72a17535513bd0b5a9f02b9a88c1ef4c439bc5337b20d72e187b113dbf44646cd7a11c7d2718d148651929254d51110ad11652e8e3c28d4bd3783e9682dad7d98a6d0a94a5f5646304b6119b950755c86a1c98414c9c696741918cd0a8b8efa5150556308554e5c532c493499d6caba301c1299438e5b48d4de4f7226b72e8d7aa073c9ec7c5ef9264e831f15b1ec8496c4c0ae5360e5a673649848296f4baaf46eea4beb08318f96d6a541c78b60cbe113832f37c53433652d55e865d486d16a6b5d12394e82a0b4514b8460ba3e0b8588f834d4baed063d6a46290641ce39d746c6e97e8d379aa581a3145d912d2e84498992da9abded4d9cd3b60554a2e9aa8f4ba8e9320d511b38c0ea8ca709320d7ca53915138b60e8208db4e0f73dcb5bda973a15637308caa77898e4d20ab9d0c5354bb2b2d6514e4ad8e52de5362138a6519b5d1ab54cab9b58a133932801c38c662324c68d305cab29c63394f64e0c5c8e86351169507628f082553d452e64db3a2d8c428b7838ca3502b71193839b033e0c635b26d5c93234a61e0e74df39454d745d1852514ba0fa29926c9eab28cd70e7184e1089d89d4dabb0a4e3b4cb855e864f838465062a7283a4e7caac3a6ed72ce772e6e82193735efac9529d5445b3307494c4d66891e504bded529ce621896114d33d8da35528b6917b9176c5f4b2a37851796c152bc1ba842664b1ad7bd95831f36cce559d8f34e708b67263dec6ce509428f6c5978d1086284b239667622f9b62e63df28dd718ca6c7aab084211445727a9327956f961d23bdad5b76f7662f5adb288dd372a28a43425b8d26d26863d929498f6b58a6364d97db053a0d841f67222bcd5d0746ebb45a97d1b094a93340ed7a1ef8b9e74326e6c5ae8458e6312d4bd2ba5625a3de3a450f7b5737cb2c7ce0eb39f0a46d47399a8398e7456c646f393a097adec645a6731af941b1a415083689bcd2a7293379a0a626d15cd094262d8360c9bdaf98df142dae84e318bb0a9c17183e4e74d2a8bcd36be17536f1655cd9adf35c612b3dd4b2ea68ada68c1cb8630b6b2ce6b1949bd11939ae9322eb32175be487b9c95ae516e6ae8a9a99361183dceac2708aca7770e36d310944eb6d24b8c22c6d50e60f1045cf09b6079d6106a1918426e6c56872d2c6b1b46c36ab35358cd887b98c63daf7cd8f8cb3083d34752497c532746507b0eb8b56b7f26b62aae1c2906c1a37a9d29518d99e588d56f5d5f363d8f94e0d55e8b722133c4b14392895a336254f73ab9956b0709d482631845316c20c5ca153e1d0e32ae5320a945ab5318bbc9376665422d6c839f053d767a1f29462f83d6e5363d425ca342ec545fab46cc72df1429782362b6b1ce955cf6bdb07a15153a339a96d5b5ad42dd7cb5748c1ee5ae99932b1632324468d741b44458cb2b568b92c739f06d12992dc65c50662e755b26b81d0a9d2739af095aa4fab28a7d26d7ad1574596832324256c8320f8b6af9c973636cfb09c19d59283e4e7355268669641eca61f17d26c5a9a777eaf3be5283df5929646b267d49c98394b19a85832145a210b24ef91d25b32e88c29083d8b7c68fa3cad3469959dc8551d08ca424b24e932f08464f8a24b9424f637ab5984f5b60a83aca43d94b2d8f83a2d7a011422306a88a755ac8559633d3152e0ad4a6fb5ea759e12cc6cba39ab545099d993595aeabccd52a4f9398f72d936856c62dec72a0c6a1704e176543c97c6b4a354c6be6e7473333a2f94a084bcf66b2356369448ef37e991cb2543368e2c40e6ba1063b105c1ae5b6606c0e9a2e0db4a4d7a5246c9f33c94e835122be2b7a56e4cdd57b8ef73df16fa7664df362d8ea4d776b164735cd7d64f9466a3d6144b29365af254d183bdac651677422d154af3b5a97c1898b88d745ebac6e983d10e4c6e7b30e6b1514c5a6bae2c8d9f1a4da541d7683e8d6cab854951a3e6c799ab521cf7b9d4a362e8217162d8c83b114c96c3be4d6c1ab7ce4d8c66c9360e7ca0864acba31897aa694291478eb46d1aa84250541735ba116b16c8b2744cd950be2abce945c6ed5adf2835d5730a35d0ce65cd19c2c82b5d462d6e215d382a2fa322da3d78e1da9b35a9759b4645aaa320952e2d6321382eba7bdb87450bc42c144ace8262a8358a9422d455b57b287865cd61d4dab1d0a25af752f0851d4456574d1b253210a45d08a9504dacebbd255420d6412c532529ae6d9918ca4eb44aa474ae0e6ddb6b396f5be3161a6b7c8d76b96f624b3819e07b14f89375a49a96c1c858e6653e157d9d38c9278cded7d151d419653df19c90e8c9b58b96fa492fb3a2fabd109b28f439865c4ed7bdcb4d9a86af3323e10c55d19be317b97284e4d9d137925b36c0d4852abba233cb1d074d8fa6151dc65164193b1936a2cc94c66e9cd097314aa4a92841d6629514bccf626953c1f753257b496a39965a2e6f4b5d5539d733a915b2297a9e54bd58b461051e4f3c52c34db88490e8e1d9739eacb0cf93dae7c8ef9418e8469284cb11c4f1495d574d6b53e06d408c9c20e9b533b49a7d390b9413c8a9936aacb4b1b264dc7e1e8c451eb73192859ae5de0a2960d7458b62b285a6153ae367b5cf5c1d244db6921ce2d66d7556f6b911665eb71a338bbd32bac774d596c6c84ae6f92b0766a516ce0d831cb58189132b38ca467ce0d72650395ec4c1357b2ad7b9d369a704ba127b9b973cf1c3d75aa4f31b6c8a55eaa4a555cd90a2648baa3669f2a3d64b53a725c90a7cecc6d170895b36bdae4bd315b9ed92653aa19874dd064dca649686b6a8b45ab726e193d4f5316d9216e6adab831f70c18e6da555be886b6305c6316b32b3b2af9188c5b1758adf0db545752b374b0ea9eb0bdd917ba2881cd07d4cb71a2a71dcb9b635ac708ab58b846555ba35959e85362f62caeaa1ca6ae309e64952df07b14f6ba2d4c170649915b5e97c335b44905522d73e707a1f15a4c5639ee8d64f5bf0e7c96d919d08ce4e9c2116c130a2d0b4bd705a151630b28c1ca8354f8aaaf2462dbb997b357023e3052af33cdaaa55908ca8d3c28cba9d13b60a9a92c9498f8a1a69c58b6592a9c5ec73ad8a514ea252b7be318ad629e6462b9d54bda8b318d54691a9ace45e09ac66f8418f5c8d8ad6556d594be1cf5c45b7d54f8312eac52d4c1aa4bfa47c14cd3a6e79eb6641efb41b37ba296e5f264251521d2592345bdef626d65cf28d310f242146cdce7a1108bed14d8f0ca50d53d6d60d545be5a62a6b6bc8d932cc6ddb3ac64f52d6e4bdee9c16d3358f5d6314ca0b7bd6a9b9b54ae07c20b8a2d06741f1539a9848f57c432951945be928392673db27bdae92e4e73def731e43c1af641cc94d8e8410d84d4d3512d512f34c18c4a8ed5b1c924a0e755d4751ad89cf06c90f629ae8c533ba605545b67b6b09a6074cdb78b2903364e6b329641cf726b06a20f5acaa6c1316366983b19a26ab6cdab64cce8ecd37466c4360d3ad907ae4b869cd59aab7da70835d79a9cc6edd4 [459,1420,1969] [2502], decodeCompact 30 0x336717bf29541477d5b07cdce5d20b7ca28a4dec64f0bab68b742946210392505625ca73a0d8c94a7b97472dd772d8c4ad2b9298a74d43a1de76b25592e2269e31abdd3ab60c541b34a26f64d9273e098cdaf6b62f86291694aa4a970ac249595d1b5353350eb6558f64e868bcf36252b5c190acd30659311588e954ef945d043d498bd587496b749b96b99249cb67d98872d729a6075b1ee63d1784631a1877b04c86b9145396e42a8843e968c28989d69a32b2bb9f18ad668466cab0ef91b29739d58ae2b8ddf69b5d3ad54d8590b9c1c16c0cf845b47d2aa5596a6bcac6c1ad65132841f065a152d9cb7ccf1325905af91852175e5fd6ba70bce6c6b56b7652e82c517cd0c53dcc826f25c9935d5953d5ceb114c9b4ea62a494ee0f7aa2f0c4d663f31c4d33f5a6f64a515a1ac8454e8c09271c8a9a9479be33566d08d1cc535b4832b046226606ad6c6ad6be7183a127422d9c6354350f1acf4828d05b9a6cd5aadd54f855723b0ed246757d9f08bd4a5c84a6c6d97456c691d0939b57dd900d60f5c208a3dee6a1ce966308b2105497bc35ae81e96a49519ba6e92210999750398f7adb33d9ca749f33a1aaaca0b7bd6e8c64c3b58f959699455574328b51ad3d1b38ae1285612cbe0f62ce5b3195749f66d29163950849994b63259dd07d14d7f083539ad8d64ca566adc60b7aa4e871cb7c992b2d13a3a3633eaf54a0a7c1f37a4e7552358c2b49b2ca5be2fc4e5b6418a8ba18739778ca6d7bd6f41155840ec630aa7b9895a88b6a5e86c9d3a42cd5c28a721918a97283dcd741ebc326e4d6359494b839124c62c5469841e555ce969bccda2e5e6de293cd50525a49c53524a149252f7b62f6c56e8e2918a92c8b2ad69df878e6d62532b610943906ac306a4e85aa1b17d0f053a30a2556aba105ab8d0322d8266e3b72f535d49318a8a934aab53b317181e367f1516b96e4aa096da504ba4e6362b4a691d39ef8c35253a2f5a1ef5d98c7b62962db0741736d651b525591d71511cb82be64472e5424a53acd8f0f4a5191736098df035a546badcaaa1e75a0ef64a33932cbcd26793a2d6ca906622efa60a8b2136add57dc2c3498e535093b92d9b938341ab6941160a6eb32307cd4bbd62e5a0ae6ba108b4ca7c1f7a48e22224885e0b4c15181e2e835ca6a5cd9a6b14b5f46d28e6cd8854e5a5b1ae69c54a2d0f5c672d22168e690cb1d1849ab9a4f1755ad64e30734359c1c95bfcd926ea899d243e8f4b674744ee6a9ca8a12dc214f9430c2b10f73e6a2aa6844ac83dd55ab8efb9832639d172d51a55154ae8f5de67751da48aa98bd9b2452433cef52a8d6a9f07ba2f73b376c9334193272a55928f6b3dab9a58d629b845186335c9632c78532b2b50f8992c5cd8c5ba50a4a6593292645906bdf652d6caa673534ab331b81da8a6ba53531f4a3e09848557b9eeec92e9c8d034d32abaa86bf0b7ba767bed69b6265b5f33adef6c1cec92939b88e5c22f845d2c2af35a5b46b4af1a5c4a51b769138835c87bdaa8c5ca69dd4332304c92cbad2d9ae8dcb5355560f9b9ed5bda3c1dd0a5dcd83e725be10631c665e4d61da34a5f342e948b5888ce947d8678d9b58412e7450e7b531ab27494eac4bee98c4d1630f49beb26c206a4e2a639ca5d2955c2af329156b4ec9a65b7330e8a5eb541ecb06322ced059dcf41e6c72a4f925c9eb0ac9b6316beaf8926d945ac31d51449367a531a56d46d23570f1443a36231d2a46699bdac3d20e5ad6b7c1c97a5526418c9e1ac9362e32a0f7cae94490fc3555c21d1738159c8f174d735325084ab28c62a9b9af6158fab0ed4bc906298b6dd2c8a1e5526ed5adac4de4491d4a945cd72df48523363eca3aa684d249bce4c7b5cd9b6336b6ac3394d832237d1eabb6739c18bd466c4616f8a94684cd16c29884e707b0d37b1c64bdd77a133a1f294412d5ad8989e4e6b1a792df46350d806cf7b24cdb58d9aa0f71d6ea3248631965c4936bdd1496546d94819dcd94deb3ba6e8aa715ab0e6212e9e0cf3ad2940d790b68f70a50346a85e1d26bd2aac9b1955b074eab4b96a5bd2f8c12e5324f4420845994768c65c67758e4e949d394668a2110722322acf78b031743b4ccdd26a1ad739cd7e5547fd2b33a9783d35839957c20eb36a88b110935e8cceb57becbcb9956adab83e3a4a10d5b2e1391cd9a6b08222e6e5328bd4b5c9788b9d07bc8a65cb16b9d773dca5554f53dec8298a8c93064ad092226b9eee732569368b4b147643956360fab8f6739316cbd07d550dad6e9e1f17accd7ae8dabecb939c62c250544ce7bd6d3bb509d0e9131ee2ce2f8da258adaee2e3075e535a6078c9cba51e78c98d5326c2ad37aad70834918ba345a12682d14b35ceac26f842705d9a3546d08be11832f069d965352c7c994742498a2107b5d35aa12325a769e276a110755915cbc96ae2cbb981ace95621d133b154cc99739b184da65b8f6925737398c3b5ae8a46f866909bdf25d9807b57044734635d3795577c6d1451b76b52ca4a527bd6e651546c5297ae0a7654e58e2fbadc7806105d52a8adb274eee7c22e67031725c883dc7c61ac73df45b5f588d715a5adccfa76b2116ba8d6a9ea87179942505b26eabea94ae27aa8525d6278422fc34e95c9d42c76d9aace6b62c5ac2cac62f8cacb2dac892a2e932107c6f47a60c7ba8a44e292ba569b63363df1539ae5b20daa32c459c96d5e35b0ed44e158a6506c26ec552f4c92ec2685b2e93aa16f5cdb27965080e336c50c6bdf24e5f482135a3da79a9cd6563b5d1cd6e6076c6ac33d8fa5255b41c98da90939a7bbdea5a607a524a5b2d15466f6a1d5ebd753a671b7dd49ba11541709a13191d887aaf0a3573a0eb2d34f54d2104ce095b9505c2555ba705bdf5591e56d02b525ad7c1e9bd1b3239288ad6a7d68b7d32e73c2aabe6fbb10c635c961e4d7c5f782a4c6ba0d345f6a0e4e8a96e4596b7a1097bd6f7c971531e66464b84191c434a5ecf0945cd4d96b7164f93dd3ac16e6c14f42a93610d07b1f15c5ae7495884532842515b24ab3916556717ed8b7556ea2d72845c784b0d2d5a9748c66b66aa5b0c931a774732d24f58c56d6be0a8ca484aae6ab1ad2b2298362d8b52ca498e912c6664b3ffceba9e4ab29648c9ae5dd6c93e4b91eab8c4cb3c735ac5eb7a9d1b4e11a4549228cd4add274a38442ab6e5d4911ce7517085cd4630953d9e86bd4d61e0a5312eba9d4629ad5ca31a2a52829cacc9925be4d5ae2b1428b53dd15be0c7e672746ae6b2ac511ae8628a226947b96e645914c56c6e26b9b9b5565a9739af72db86cb54346aa4310e82d74c4dae92a32371725c1cd539cf75d0f6bd8ebcd8f6bdadcf5497c0e4ab231644f46c9c9cc1a9a2a91838da83dd16c681861156a5c95b4b48a2b57a0f24b4cb73e484be31862288c2516b1ed9953069d115e9c69a511792ed78e887a92c8f58f3cd6fab1d673a744cdee6e28c43210658b5839771adf1923386a6b0a42169452b519788356b2c0ef3cdf173aad8e10e8bd72a5dcf5c270835cfa59cb6b9ac6ce363adf34a1ad454f1739d24411044eb49426c6415551e0858df4 [] [258,515,1305,1658,2855])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked23 : words 23 = cells23 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells24 : ℕ × ℕ :=
  (decodeCompact 29 0xb1d718adac842f233573ed22d5b6557c6448ce8daddcc758ec64a32a3e6d3e5ea730ed43df269675ab2353f7103556a8d62d7c5f273ad7816b653dae65dae2a652936a86c0c76ba6c745b1baa4da55107c1ef6b60faa512801eba4236632ad6e20f64a0d6b2d7765afc3e108aa709d16d6465b8265585dcee5a1473deb9b5928ce924d3108ca329d6f98516c4c60e6aadf835ea831aab4e0f5caec81df39c4926ad8b34a2f8be907b2b26b6298c2698aa4f4bd8eab2347d66d5a9ef25e5093e337a28d951eab4b4e661ed551269c5f4a2728c3a349d60893194739d0b3eb36a9d34bdd5a4568a4196cc574ab209ad2cb7b9f484a14d55cd6caac5ee11946714be1394990741b2801715362883ea944e941ca1035ac479eb1635d16c14c95635921b8acdf2aae6a5d24c6d692945c3d45999296dae5cf9314beb0d47be327c0d35566c5b0cdc212c7a22c7c66a6ab167b28b7298d4bde962f10741f1a5d54bc2b4669cf642cd5d26c736d28bdd1b35cc91e678bed379a697aa707cd534c9cf54aef79a5044e4bb42f38ea786fd9362e5383a2a7d7ca9a52ed5c54a3212635d769e356adf86b14dae5119c222bae31965f163dd37b8f05bd17a2a5b7cd90a49d3d424f5b68e78e4c6a6aeacaf0b5df16b9a583df568e485c9f3821099bcf5a3cf4ac1ec6523465271720a9919c45e593739929c2263394f9ea2a730ef269956f14f63be87c9304c50e6a54f3b5ca8ad127b9e8a4a8d636788170b7374c546f36d58e921707468d63a2c92d321da32939318d5a8a51cc7320e65219d4dd16b64e6c5cc7ca0e6dec97a65175d16a262aac5ce9a9845b9916498f9c9c979de9831ac8418ec2e518c576719855b92dcda6a5c74b63ac9ad18c8b91183e6876e318cab8751aa7a16e8edec9bd3145e3573db17ad327368f6568da3f089d9aa7a96e7b27a9a67653a1663d708d30b9422ba0eb592a737b177b525991d516b9c955b35cb6778618f8d2caa32e9739aea665b4ad0c83aae72dee7bf1065e4fc2a0c65c2f9be70856f2931526b30cb4a4c8b2ae7b1556476292d0f725a7a4675a35b26cabb9ead1565cc841cba45e96390a8b9d083e529a24040e737ce6e59a8d695c8851745c2322b12b7322fae298953726b98d7d15074e6f8adf04335baad8c83abc8de1175a548a2377be8ab39ac7d9edbb4ce824ecc3e2d8b7504b4a08cd5580dba6b651449b48be0f751ac8aa508498ca4df03366d831ab2da126ae496dd2d5a8655c28d94e1a852f4a9dcd552ec7b9ca935a89beaed3e86a4ae892a2a9bf114c632b36aa68a5e63ed19c6f0551705ba91b59bd4a1557ba4d6beae43df68171f7be18863319278e9453185f116b86829e8c8a60ec3a706bd2a9e636921a84bb195bd9094731a4a33ace077523aabe6b745ee6227b641d554a2611ed28c24f7bb708c5b46e1536c54fab94865a796318aa3210a498d86a7174a2bcb18f84a31745675a6f373a7463a6353e0cbaca1831903c211435b5bc2a2a658d6b9e85c9cd64a8b9b4b0aaa556a8f8356328c62f8af56748d16d6cf9d50854eac73546b35c49beafa4eac8a8f26de0e5e1d062ecda1e51b4d6cb413b9c2124b8ce811d69152676d2e7d54eb3db783d2a636ce4399392d4d7d21b952ae6d23b73aabbaeedac1b68bd4e640f17496aa3af2879ac61598743116d14665ded76a6e4410f8ce6e03a297c7505c550842b2866f05c1ad939af53633919ecb514bd4152761ea530d16508f9b1ef6b9f2bd5f6b9a91aa5d853a477b554cbb0d4d1998d62b4ce97bd677634a58da6c73ef07c65163a316d2b05bd737356e6b5d053e119a16d851cc7b9f3a38cc4bd346b5b7aacb26ce8e7aa4d8a14a84d09a42146c0eb74df47add0c59705adcdcb5c88ca727b2c07c6578c2327c66d9b97189e0e93d8f3b578751f583db6c2634ac172a4d8984227c5a10bd9cc845c6656f06ce727bcd283a166c6139ba4a6ce2daa6105ae9195a308aaaebb4af7dd4d729d283dd3aa98e4e16b74b1783570a4dd0559f35de4da16926c8b78bec7a51c9ad0efba22c9b6707514d94ab58b68983628ae2716c18e6d1ebc41cb6d28852a4c6ae506266c450ea7c2b3b2a0d92d0f8d8f24426cb210a6d66c83cf3c3e17caa4da31f6a414c75acba21137498d4c22e7add1a3a299b56d12e6eec4d353703a51ec919a0552139c26f5474b346b2ac62c8c9d162baeb49699394a7d6aaa41ac432ea5b995bb5af725ac4a715759949e21094ac6a1d907b1ad7b62fb2eee5d9888b2c78aeca9aa46b31b4441963b278aadd174aca7e1ccb3e449466f8a54a839ec615b2dd2eac3ecc351af7b29471f11735ac83ef56b948949ed5428a6398e7a6d369d947160bd1e7b92e2e429f29d65491e6e4d57b8be397c1cf6c26d862f18566d2d9953e97274a4ba29474c9e9a4e725910b8d0f58d338539198c5e9b37298395293d779354f63d917a5b0a31d36e372b3a257b5273ddea75d8c84dcc9162851ab0b3d8bc46309d19184df3c3171925ab8317199d4d7bded6ca6b665cd65a2b72e0fc3e137bd989cd902464f5ae6c6de0775dd55d62e7caca81dd1ae5aaa3aacbde303cdd75d251d453024366945889c00c84ace935cfa4e0bc514c549d1b4911c4695ae24f845d08cc9b6de0dd45abccaa85ae0f7bdd29b9f049d8d447cd5224f744f23ce88752adc2d2f82deb7a57755511b428d5ba2b8b62904a0eca1f7b1aabcc1933c6f279a686b58f5b2ef8366953e5862b5685e6874eb28c4fc7b5964b6507ed5343bd1615d1bc531939d16d20d8b5549923675567831ea8449c2bdce7c62d81a12735ad6b9f38a9545ba946c7377d272cc6546a91174dce9b26d6add49c33e820ed832119b6aacc26892b14825b0b3d9523a70948f38a1a8b36d193dac8d28e7ba13a5274a20d3c5e08549f06760edce107b63594112945af54ef47a1f04e15533ad38b966be9cd6ca2f5bde66ce307ba08645ab9d68f3baa9cae24ab0fb55611ac96c6ac54a25ef8b8d171916cb6c69cda9ae1173a9abce6c58b933721f3aa2d6946ed8e98f9c30bbba8fb9aee7d5f3861338a14cfc2eb83d7082d8cbb9d3ae0ad5d15285a117ed1845d554c56c9a5f38d1d133e4a6c56a7460baa6f27a2728aa4f5193252e123b1929310b8d8f07b4e78c5d26d5318c654cba8d5c9b28c72abee0b9318982a2f5b9eb941e7d3677346859a1f28ca709c27473e327d57082e8774730639c9356698c60e459de83190c46259bda9ca27d7e670431b37c5eb4ba4a5316c73676952d53a1f63b53774951a9e2ea53514ce1294aeaac61063a4d84d9094e717592b42d2884a1780d94a1b6f3ee5565d52645f67c0ea7a5ee999668dad19d59241dd29316d8bd8e75dd4849d662190ab0efb26527c2cd7c90e65995636698c4a8948f67954f83d9444aaf5ce98b4afa1a197ab2b28328e63eec73938a460eba27554e698baf17268abbdce93a2d91993531117bdaf749477550b992449226f8b633659ab741c7839f47b49a6ba29ba1b5a3d7182f18940efa4dcd3e153445a64d32e7a7124e1ccc35eb845a97a688c5e49c217525d6d8321872670c32d18b99153a2543a2f [1402,1604,2155,2724,3370,3954] [1577,2186,3273,3864], decodeCompact 29 0x639da76b0e526634265bb54e7abe038514eaba3153dadbbf4d741f7739b190def63cb4bae8ea36b1918afb44f6639e59a22c959ae6c54cb30785c16d9268f3c18f4cfcb25a0c659b5ab15394b4b89112ba5ce7d1127064e8a9efac1955dd6a3558a839b73d9b28c5b25356fac90e826339c1ac5b5702b62784e547bed65ca13844d08b6693ccf48bd308c11765df4761eda418a93e2c54de7255cd8468b821d45cacbbc9f582d6a7b9ee6b8cae51ed3566d3b191a49f39326c721ce6a9652928e75d689b68a5d2e87bdd08689273e7793ae7dc26e81577ab212252688ca51642eb4b50922df45d5b43a60972712d358b7a5937af0ba2dd15b24cc9a106bd8773e369d1f03525351d2741ab5bee30922108daec635b2636aadc60e8426f3658a75190539ed42251836f28322ba5d6e8d9479d569abd31c71d774d7163e13a32b3a4d718378a4322dbba34a4673db54cb5e3293608942b83bf315c730aba32b420d48d716a6508b98e849af4b157a366b87a346b64d842488be0a946726c5b18cdaf6b65772c8faab6f8e1e87cdeb936484c5f1441cd5c4ea7d22a7212c6b287c569582f1c73e3283af37a9e8952705bc9834716f2d5224ae96c6083a6129360e9566e5324c94a30c45f25ad93b38884366eb2daacbdb26d20b8ae2c9274f9c97a835b27b7057694d83dcd5af53a530f53a4d4ca919423253e934461c6cb13549daa31edcde72929ef735ed52e328ae4e556d9559c9c4ded6acf49b9b8731186cdaa7add3831aa93a307cdca9cb65ab154ab4d0d4e2e5ccce721f26a8f09464d7c28f9b274a2d8c7a1ad2c54b8d2518c650645559c12d93e9664a708c5b78d549926ed6516ebcaec4d395735ee345ed5cdb58ca8c712333d9d57b5d98a20c7d5ea5c891929d75b63269e0d832279d246b424d8d1e86bd4e8c216ac64c75dd3aadac7c15453d256a9f41aa3073f1395d3023ab04260b6ba104310d5b7346c3b05beac3be4f955af74936745359ba0a84d2eb994d74ee95ca30751f57b5d37c1f1555ced378dbc266846f1742cf82ead63a0c7410d8c66e7ced09e5b26a2345c56920df08be352bef39aa4e8e5e36a16d8b9b29c96fa4610a25529bdecbd96dabe306b1b3855f0a558bacff07b20b8b68c82db5931eb764b5925d04ca0fb4a29831f1651ac9a9e7539f49c1702a6a982a2d8c208921f263136a32706bdd48e9d77662b94dc9a99d2b4d0d73eb08296f935aa439958b96f5ba8f7430f546313c137aa2ca622ec86a6e349c792acd43eb28adf273a947214cbb5507d4ce831176c1f1aae73a42ce649e94bd287dd50a492d95a9284d828bd9b659639be3643b285ab0c8a12e7bd686522a4d9b279a6c7de6f73f3e5aaf1aba137261583a755e1e7c9e725ce567c1d05518a7b911a51d49e21dbc4f3bd5cf84273742a9536c76adf69394f796134c4f37d2d5c3ea89d5ad7d59472a538b290645b094272851aa73d31939288b6ae7624cb3997ab8e95af6b8bdf5ac65245db2f31cb7a30cb2ad175d8b9b550ac56c7ba909b9898466392df093974959943beb08e0c3547f4749b87662eb450c7b069039d86c1abbb6d044d968ad169596ea9b129adefcc617bd9b1b90e8736cc82d3594231b4550cdaa77c2d182652695f07d5a961a6e5b1b385550526f4a0a774d574959b464dd97e152639b19b535641cae41d449a8d7c4e86ca4b53ca8842d2755cf4b16f82d6c9d5ab8a0afecacf7d54d726715c5d17c9d833eb17c673a2da48adabb99f64c1ac749b9b3e243cded831133ddcf6c5b0c9a3691e4cabf5b9b68e9dd908be947cb6cace29649ee8a9ceb456c952b359e12538cab424e6ce3784472c36f17ae48656319656bb36524d1aa94d30ca1f06526a6c5928c650936aca2e18646b5645c779d905c62f6a971821799e66a648af9d1eb6d4923c90f79a6963a709a30fda6536bdce7413792e2a648f0c3237c19a6941a78c1939254c6be908c7af3d532c354e71e184b18d7b9906a5cb93a075b5b1ada926c63363d92659b08b497c434f7c9b06354e34514849b46e130e9f393cb3049288caed098a4b6a9b2436717be48242d79998d3e2cab354e7ca545d1d1a1a4d525ceac6abab2346398fc35ed836d8831e9840b8a7b1274cf81da8f2b56e739ce4b5697c38e931cba39d136a5473eecd324b65e384ca6b6b56e65e707ceecbd650a22b1845ce5b592c2defa1d5bbd654555f18be55135f06ad538aa2c7d330ba132b46948ddaa751c9a3a136c558ace0d7cd4dba1d3945756a971bb0afa2e6e7b9d773a45465717b968c36e58398f7b6118c211b25edaa6b29c4d07c632836f6835b073eb182a149ba677922e74e545d9aea14f0b51b262173b356d6ad54bc28d7dd48741af5368e8d25670eadc26727c62f41a8f129985b5eb9c111a35f4c3571ab1bb75d09aba9a836d559d8bfd9922d21473a506bdf0a27717454b6c623349564e6f6441e8b418c7b6ea3a9f6639cbab9d48c94dc3df084ed42bdc985e6c7394c7be3483b32ac6cbab7116a9f38b04fa41cb751eb8478e546379c64b6adb692e324c61694235335ed9b20aac6046529384a118bdc874dca84593998ee2b9b3bc62874a3a921fd6bdd1a15109bd18b3651925504adc694a485d2116b66ab3e4f9b6a57522e9ad327ce6e45e0d6a6936456a879ae9d24cbc64f1e98f762159aa55a5531aca719b9eb56105956ab935afbad4c6c50e7c20b5adc61d99294a12745b164a6f54db7516b19b6534b9749426d7c6309b6a5935ec5524c946586ca2d5b48c748a994d90e3948a3d25938eeac6a9ae170a4e697bd0dc41e9749efb3b4d6b2b2ac2aa825739b59084df1726968cd175bdac74da79b5b08b9f15e9074d8c5833317c8f36c69273a0c725ca3b9d27add846e1abf50d39a75cba6f5e26a91f0b8cd748b24a9c5924ba0fb26496d2d06adcc531366f38e50e91a226e931d8a50ea8e6b27ced46b23074deab2e0f79d908b5eb9c1d485257539aa539ee6d6199b5f2ec1af74a5063597621d27c2943ddaf62596c4135c2e6cd35f85d6d0635cec41f16b1ce8524f940cd64649632342a54aad9f68ce6d9b24aa417885dea52a8e629cf8adaf546755a6d5b39f48c68734d5683e313ab08a566c4aeca81c8784994b51ef7d2bc6626d63debb41b16327083f0c59bb883a3262a528a9aeb3ed54b6aea35d6a1db8aae2a8b3104e5cd8c62d552c869e8c1ce6753d563dd0d939b1badb36cdd18ce1153e538628e863276c14872a294a6077b38c7a16cb75f45aa6f2aa2f537caa79697b6ceb61f55d5717b5b5a8d52855b14c193b49f76acd299e6fab2f28a60b66acd546687a26573d44736d05b271ac633789ea3398b39e945baf27b694a3a3852a4592e579c1ad7c1f17a5118bdd6552706366f79a318ae7564929151b246606734f16af156b32c946ee83574b4a72739d0436c3645f1a41e59bf0f7b6388572ad2aae852115adce532ad736314462d9c643bbdac9cdadcadd06cdcf92dd155a74b69738cab3a34ad841ec1b1d0755ae8446e732d0cb1f29c54f92ad2831d55b1c87c96daca14399764bf3373911cd9993ea4c5369853e47745764c305 [2295,3958] [2532,2801,3399])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked24 : words 24 = cells24 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells25 : ℕ × ℕ :=
  (decodeCompact 29 0x6d2b39122e64331a261143ce9431e9257337b9149ed8e63dea3790b7b98a539d48e1f782ef07d92e876327996b83ece55db5b35d4add5142a5375590819b6a194f9a14f7bd0f9364ccc68ba25579ba8f6b9927b0f4abdb053a907aa30b21379cde854f115b992642ab74ddc4c62985f558550b64650a49ec83ead6ba4d9ca8e7a0ef955ae92a719bed17c133491f7ba6525529b9324f8d32e4d52d546168b1d05d171342499acaa74a347bdad8568d7cd166aa32846a944a558464c74d44b41cd8c45265a6b632b5ca5d05d5d039a6c9be346adc78d250b22963ca72c1f52932318318eb1d527beaa7d64f8348ea397053d504a98a9ab2f7b194b29cc7d548a3e695b32f7be319ae4f9c2b651dcb9ee036da758c18e72f23841b594dce6452b51f2b7c5f36c1f68c6168add3829d09bdb5a4516645d584489959d19d2aa8ce5383d74541744b62b736d35414c8b98f5aa085d6f4741f15360978e305126abd355a45eda51f25bd649c9d38d76ea5db78423473e2a1344dcc24a7c24db6551b424f725663bd6d3b5b5659d44d5f365e4b7920dba1b17656c93ced831ed6d6b3fd07595e33cc567f4a06abcac52e72aca7a929f0a36d44ba6c441ac7cdf921e071ce547d6ad5da6c4c9646322b25618a3b3072e32ac6d15ce6f526c68c988a3c1075a8f27d6f9558b8ce4c14535629947cd92929cdfb2cf7d6375526c9bd085cac9749d14cd69735c85c62f6aa1955a15a3ac8726739c5969460b8c98abad104c1da649d1939d8931d7b468fb95919c54d93aaf52a704360eb2d7022e0f638f65f68fe42f373e526c5159b5bc8ae8e5d10e6a9f46b1ecaa56c84a55965717c54facd907467033576946029391179d7594556a34f0d62349b1909adc3a51908b9f56b9cc4e5cd3b8ef53693849cf82e307c98d7d1d2629f06b0f6852317c5266d62e8d64a849c48666c9a672436ba6d5657d96bb59685c1b2d35705db268bdef2518f7279d8464e7519345f514359a99dcfa153569d3a6b6ca8be8e7cdd9ac637ab21384cf374a6da34ceac1696c28cd5ed5d5e6b7325365e70732157ade86e952441d666d2d61e4d5999283dfc897937cd8964998a510fa1aae9b6ac5bc7095b2ed4a546b78fa3dd1a26075b1b3b53528a9719dd30ad2efa49359b18a3a1ee9390b8d64d74d77a4908651a3a46cec31386bd4a4c26e28d577394c5358773a1263de869f2c8be8c63f0c6d2ca89a51539497660e9a9ee3b9edac65cac135b3ace7afb57b92f6ca0f4c58ded294bcaef546ee4b67b7ba4cac1678628f84d0c85cea545a7ac17add5486b5cbcc0d37d1945a9afbd2b7549cd63e0d835e67471c539cb4c68fca5af64acf4d94d9b64c5bdf37bd6ba49314450bc39ad6a211add68819938bdd371d8adc2cc65d198462a666d17c85a866299a1957568b02dafacd67955ef7cdb1a2a2a9b5313de864d9d893ab05c2ca7ace884e6c6bad16b4d19be8c73ded8d632b32ca6b93969a31e40ef72b476a109741b0b5af492d887aef0abdb17c12a442179d56bb41f5559af5ce148b70f5adef6caaf6beae5c50b8368c4a7109ba917ce0982d6c62f4f5c9948d203a510eb3a74a56ea5b962645d3cbe8bc2a9563933ac6b08c5accbf1264688bb9714cdcde424f8deec7215041d49756188c5469d23454df0545ca84e175d130bb9d352e2b7bdab69ee863a9165973a9dd38b6a86b5eeed4c8bc62e8560e645ee4ddb953d837aa8c93ec97127453e375e1f36568aace4bd42f15ce6f456286ba6d991b193199718ee7b1ad9e67964a2c4bd6f541d073d6aa4d4b63d8b83dd975139462a97d1317ff784c52f7d1718cd92b2ec87521173aab765986c5f46c9d49c955759abac24f442b1b39305b1d0ab58dabdf3c2a50740d25f295945ac751ad732ce6c5aba46ed9c66d8c5c8645ad63a29a2a2dec6b66b177462746450d435769c28b8b6597f57644a308bd489572d7bc33a52567a5cc92e103a26e8298eb2a9543a5764db16c1f39ae0991daf9362d4e1ba5b22e3c2544ae927cd2b9da519458f6386e4b5f5256ceabe6ea26176c22f84e50b1e12b46b493e6caa18b8b5b87e5a77c2883222fa4e15845f57b11162b6e8ed686cab3abf2b9b8ef8d2fb649944b5716be6d844d9635a8551b13b1cc7bdec995936410ab39b37457423e46745d2764b184231635af52e315b9d1435594c2ac6d9add546f5b23086ab5745ee99db28512c8d6906b250529eb43b2e2414d6c90562e693b5b38ba53344b0635cc5b20f6d60f8a64bc9a54d31165b9c98de6fba1cfa99d08c21364d109450c8adcb5d27372e0a4c66a83e6d9b33479e0e7ca927be939d16b63b2abb5d72d657cc1e8a456eb412864533735dba45cd83e12736ca6cdf1615174b19163d734e1a383a69656ed5ce11631f67bc57c355494172739ccbb90ba8df0ca9c44729c83a31765f044a0c6e62d3d5d39c5ae5c595929ee9d5f02d2c95d25443dee755518b9d073ab12b9ac9168b741af9c90a4c289a431862dd0431cc8356e7ca767b2308348dac2699da4dbd607a31369b9cdc419755a76a3cd095a4a8b5328506eb6136531306274e958916a9d87e16bbc94eb31b85dd4d3c6c91cd3592eaa7220e6c54b7b28aa469bb35de210ee33154a21ce9c1cb6aed19b68e8661662d5451d6a69a8e8c6916bdd053899747076c2557c0ee9c6b26699454e2e9b56f5d54cb2a28a4e1962cb38c14ed3976a4a3154e2c7b5b18d14e42a12926b155e909ca5494a71a4206942ab7bdf27d4cdad61364a102a90d949ef64a0bc254e6a5d383a848652b52d912c9d297a524463454dd24dad28b66c7b9a39622e954c9b3653765f082e4f595fa740f653166939cb8464b92a0bcba316312e93ad58429053e8a8298d4e9ce939ce8cf4bbb1e9a424b824c88d9b0ac62ed9a6d8362d6c52dd0e4ba29b262de37518664618c49679c2538c94fbce164cd9669f117197513675a1a0fab12e5b1b13ba7062a706de518b98eab212a61ca961cc83ef76b62f9ce934a5e58c94c82e4cc4a766d62f5458bb4f6e522ee53dd8251ce4b36c8c50c339ef6ce2b9b5084d23063673d21b35da4bb45b37225b582d2336eb73a0f6416e9bb2b6c4b59b6729c1b1447316ca6a8364a6b20b5b4f55415962e518bb287aa499398633e687454f4554f9350ecb66d63292a3a728c7379dcc97bc936c20a3b267736ee4cb8775dbfc256894eb63d9ec55dd464ead641d06cda34a1b37264f73e12746528aa6e651b58ab3982dbb5aa6a4ba91aa5d325dcda98ca9c9e68294c65e0dbc2ef7cd0dab2925412da498a929d3ac66c8bd576ca51ab6b24be4b7dd8c3b5f16958fbc5cf8c5acbd5b17bf1275b515c194441ce6b60a842118725461d8a7a9b285699585326e2535ce0982a4ad28f464a7494dc963233159ed6c16db512e939ab3cdac6d639b598eab5f7d158e5b534ab1cd72edf54491b524d7568733a919d4e7836474416b6c610a3dcb6c1d194a3b5d592745b6b32c46b5aa6e6b393cec6470d73cd084ce6e4a546b213942b5449ed6464d6bea77d02b941cb94055bad278b108562d088f2e4ce6fdd17879e6f83f146d23034eb27a4f4 [3329,3497] [3322], decodeCompact 29 0x4c16c83d6dcb5eda05ed941a9dca6e9b4b156214a214b9d571c4ef0a52148b5d38cf309a7246a2ec9de1964ce98c655339d25cf114b2b77384ea460642dae96e0d379ea7daefaba6a91b9653e4e539c98c54f3c3115268fc4dd15cea1ac5cc731f1a9c93552c9b258a5e2cf6413284e6d7c9ce5b6534a93289e697b9160bde79a5578ca0f3ceb253dc693147edcf15a5eabb65971e458b0f68de4c84b148d0e99bd8e09d6dade2db4cf7952ab54871bb9ac63e9784d85ac64961d714d230526297b5ca6c2955c62b3d28c8c60d64db184a6c6494f64b110b634925e654e0a539cf7c1d07cdcc73b9092d8ea1ac99388d99d9283d2c730f25c83333aaa5ba6f13587bd6745667082d4f6c50f7c5747bdaad29d1796aabbf6da2b2869e083e1929424dbc2ea2de8ee4f0da2152b3e733ba48625d35b5f081f8bc3931bcdf064eb0755b373272936517dd678ce56637308326ea2df773e8c3c5978be1172a4d625f2ab6107bc777c5cccb34c629ce82ef0815ae72a16bb26e6654b6ae8b82db371eb34b71080a0e64e8d8b9f2a4db75b1fd5823272e0f5b9cf4ca2f935ab3264f34d918c9d73b64f1c198535b3a4d458de6a832b1831cdc0ad4561ae4348e5a23ab668955f2b7d1b0b4eeaaba549c5ea661926d5ea5d9295adc78d68c761d572dadcae0d756b26a94c7b5988a20e6226b8c9ef4920f3b8f28369083e109ead07556c9ddc96aab05d509a34eca41aa4be6d8ba896c74b9b15333e5b799efb2af0ed1e757dd77cd856c9f05c12f6b6294b72c6b2105cdf6a4d65ad6e81e26c84ded8b5ef9458d8c06d5c691ec4ea72293431d5656b023139631ef8b9724af115ba5692ab4bc6ed92ccd619ee6b1d0abac994cd34d570835486a5ce63ed05b1325296b767ec848aa82e49742298c5ae2d31184e976a68f8e1d44b6d4b1e8f7c1f2c2dac626cd3cb139a154bce489bd6b78eb89ddef7315473a4b7c6c78b6b25c371c3590632af5470e53d8966267c41678d1f1629f795ea994d116c6508a1676ac53b9a298bef29a94d5da525c1f0941b37a22d51d8e7ae8cbb6a6a3d2f53a2e83e31aa52f8ad1164a2d642115aa8f7210d72d89bcb508aec895dce4ad9aa2a12545ad7ce88ce7f164d1555614722499498ea61af7aaec5992aacc4add330a3d2c4cab0765b36b9878c6917b636841a88524ab2912ac1d26e1305b5d59dd52abdcf9c6b885d0ea519a4362dac9b3525249c5edacd097460d3c170a46114ae0cc42116bd326ba2b942958c9714a58e5b9ea7be76731074320e5bd90729efb3573ac1a67b21225d1b5c70b6ddcc648505be0da9e6c656498e1b393a2d8c5358c9937c58dcd2d133db3732f45c1c8b4a31645a86aeae53278943127ca0d9aa088b5c77c18c566ec6d344678d1a3917936b093a678ad534be1034d30c2b4b7e1aa929d25be4c5332c6bd6cd450e9b8949d63153955b2c6f72b10815337b1f754d14631eb65ee855e6f43616bbd709a6096326f7aaeec66718b94b1ad50b271065552b38ce5d1fa64d95e51d46bdaf649326ba8abd7735be2c3c5ac8f1b45b24eda167d424c559f03459053670a124f9c6f5155f6b3512624096c20b6aa5353b6f7996e53d1499e36a5ef06c96f5fe715b9cf2a31963eac7416d831ac89d937be9099cb23a5ffc2d862b98c838b353693a626b5326b2b2148ce519d58d4b0b344970944f67d4b48b694955f0dbd4c8c952855adbb9784398acd1ce5362d2c9ee921a9499157d277a4a2a5a2377b9b08318d5b6f59b9d24d62b9c971a268e69ab1365b1aa30c731d343690b4d909c2936612b9ad4f81692c36a93410c73a086d1f8939586c231812ed9221465a2d92d4e61e1132c9484d915ba708d65b73e4b43d6f5baae361327aa5e6a6ee832076de32ad69862f119267272e167de745c36d4319a2ce4e7e1f561df46df4e995edcddf04ca1084deda4569a1988652146b9cc9412a532538b493836b0a464b7d2704c1f08aa927c98d33610e9e30aae8e6b5cdacdae5d10f4cd30c3111a1ee2822dd63652b3a375b60fb3636741f0735b065da06d94f4b954c1a5062a6fb36748be87cc1ca5ade95b1d43baa89ac499b1937be0a7c50f6522c646115c20ac626f7494b3cdc6a3a7194a1956aa98d9d6b2a11852198354774b899422a655ec4c0ce8c6536522fb3eaf7562c936927e14e65aadc326ae918b84a93b463263e179c5725448b929ac8ae713a2978c653631748b1af6c590c462fa4d6fa5d4f9bd942c2716b19191caa94e7d9a5e58b69353d53ab14e955ad4ad7542e9483a35ab5f07a508953918b1f87b2c58d4ce65a8efa6067acf17d54a2b22a93d2ecea127c1abb3e4721a26b216d3d9d3721373b1508c1ef8be50ba5493a9ce6b70d9d2586c2afbaa52b322d66af062ef73a1c963a116590f83d91c1633835ec832528c1b24c152c5aaf7ba68741a99ce54aaa6c52d8c80e2cc3e518d5b36b6939ae91739f8325535b87565a30646c65b954c48b5a35f18a9b09f113845a7addcd8c5f3621cf73d528a971b408db4a2f5b96b85a6f73d7aa31506c66c549f65c60d8c694546ed8a5b4a524da36ad4c2149ba5263d4c34a717bdaa8ca37845f73d6f372d30b2a0e5a2cb73af5456aea2ed1a9e4fd2b2c8bdca8ce353d14e8ba329a4ca7c9b085a2fbe0e75d22e59a33931b09b66c9cd11c356f9319383e8b6be6f81d28841f1619c58c26b4b1ae5c5d891606a326a5d2f073e0b9c14f7626be49d0642b2349cd4aa6e9392c6462ca3dab7214e5d1d4a2d2f931ac9c79793591c49b9536679a84779654acdf1ccaafb4db172d0c736c96e650629eb955748ba6f741b685d936c633b65308cacea374a84eaf939c75bd6892e6dadab27cded4570cb4dce9320865974a31a3ae1584bd707bdf9859d9972945520c3b574854ef546b96468e7418d84a2e9be75939f3929997562bbbb2a8a6aca3dd07d615942103c5ccbb54ed520b24aa39bece8aaac55949a8dc954aaa8d97adb5ae82a3095cef3c92d5b68dcd0d69b6d35b9ab7ae8f3d1eabc1acb3a4c6b9967c14ec2e2d932c874256751ce3c1f43a2357ca306d66d9e168cce6abed70bb28e99a4c7d16fa5ed295a33bb7768a4ac3550fba655810ae36d777ba6e7ad8d93d57a3e8e9494d5d5ad7ce338324e7c156949f19ad386c18fa368784305abdf18b1c94e56ea49115b2aea46ac6c2647d94e6d60c6b8988ba0b9957ac2e2fc38f09364a8be977c9e874aaf742507260a949707ca2c54d4b1c28e3ca529b94c7ba534421162e51b43529d58d45e8d841cebc52db1e4c5b4b28c208b4d4bdce7669e6183597acdabcb0a99d56c835f05b5ecb51478a998ac1b43d1504b9f26becc9d66b7c24c632ef7ba15a3ccf535f2ab5916319171548cde1845a498b9b04c6309f2686a699ba0ce7b6285beae5ca14cc98e6be1266e3375a6c51e926c20e5ddf57b1905ba927b5cc349f6a4d8c83891731cf94a6d9c1776b5146418b7cb56bc9ec8da2b9bd576fd788364c32a2c4d18b8c9739b57f342267ae2f6c65253a14564917da568c5c49596a95e6e5c54e64eaea262d43e0f33e2d9d21a771b49d0c9ad9c7828917e574 [3454,3474] [676])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def checked25 : words 25 = cells25 := by decide +kernel
end WheelCounts
namespace WheelCounts

def cells : ℕ → ℕ × ℕ
  | 0 => cells0
  | 1 => cells1
  | 2 => cells2
  | 3 => cells3
  | 4 => cells4
  | 5 => cells5
  | 6 => cells6
  | 7 => cells7
  | 8 => cells8
  | 9 => cells9
  | 10 => cells10
  | 11 => cells11
  | 12 => cells12
  | 13 => cells13
  | 14 => cells14
  | 15 => cells15
  | 16 => cells16
  | 17 => cells17
  | 18 => cells18
  | 19 => cells19
  | 20 => cells20
  | 21 => cells21
  | 22 => cells22
  | 23 => cells23
  | 24 => cells24
  | 25 => cells25
  | _ => (0,0)

theorem checked : ∀ b < 26, words b = cells b
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | 3, _ => checked3
  | 4, _ => checked4
  | 5, _ => checked5
  | 6, _ => checked6
  | 7, _ => checked7
  | 8, _ => checked8
  | 9, _ => checked9
  | 10, _ => checked10
  | 11, _ => checked11
  | 12, _ => checked12
  | 13, _ => checked13
  | 14, _ => checked14
  | 15, _ => checked15
  | 16, _ => checked16
  | 17, _ => checked17
  | 18, _ => checked18
  | 19, _ => checked19
  | 20, _ => checked20
  | 21, _ => checked21
  | 22, _ => checked22
  | 23, _ => checked23
  | 24, _ => checked24
  | 25, _ => checked25
  | _+26, h => by omega

theorem cells_prime_cells (b i : ℕ) (hb : b < 26) (hi : i < 4096) :
    let a := 210*(start b + 8*i)
    PackedCounts.byte (cells b).1 i = ((Finset.Ioc a (a+840)).filter Nat.Prime).card ∧
    PackedCounts.byte (cells b).2 i = ((Finset.Ioc (a+840) (a+1680)).filter Nat.Prime).card := by
  rw [← checked b hb]
  exact word_prime_cells b i (by omega) hi

end WheelCounts

namespace PsiPowerEvents

def limit : ℕ := 1000000680

def powersOf (p : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.log p limit - 1)).map fun j => (p ^ (j+2), p)

private def merge : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x :: merge k xs (y::ys) else y :: merge k (x::xs) ys

private theorem mem_merge (k : ℕ) (xs ys : List (ℕ × ℕ)) (v : ℕ × ℕ) :
    v ∈ merge k xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [merge]
  | succ k ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        by_cases h : x.1 ≤ y.1 <;> simp [merge,h,ih] <;> tauto

private def sort : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | k+1, xs =>
    let m := xs.length / 2
    merge xs.length (sort k (xs.take m)) (sort k (xs.drop m))

private theorem mem_sort (k : ℕ) (xs : List (ℕ × ℕ)) (v : ℕ × ℕ) :
    v ∈ sort k xs ↔ v ∈ xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    simp only [sort, mem_merge, ih, ← List.mem_append, List.take_append_drop]

def events : List (ℕ × ℕ) := sort 12 (PsiBase.smallPrimes.flatMap powersOf)

theorem mem_events {n p : ℕ} :
    (n,p) ∈ events ↔ n ≤ limit ∧ ¬n.Prime ∧ IsPrimePow n ∧ n.minFac = p := by
  simp only [events, mem_sort, List.mem_flatMap, powersOf,
    List.mem_map, List.mem_range, PsiBase.mem_smallPrimes, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq, _⟩, j, hj, hn, rfl⟩
    subst n
    exact ⟨Nat.pow_le_of_le_log (by decide : limit ≠ 0) (by omega),
      Nat.Prime.not_prime_pow (by omega),
      (isPrimePow_nat_iff _).mpr ⟨q, j+2, hq, by omega, rfl⟩, hq.pow_minFac (by omega)⟩
  · rintro ⟨hlim, hn, hpow, hmin⟩
    obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk' : 2 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      exact hn (by simpa [this] using hq)
    have sq : q ^ 2 ≤ limit := (Nat.pow_le_pow_right hq.pos hk').trans hlim
    have hq' : q ≤ 33600 := by
      by_contra! h
      have H : 33601^2 ≤ q^2 := Nat.pow_le_pow_left h 2
      norm_num [limit] at sq H
      omega
    have hlog := Nat.le_log_of_pow_le hq.one_lt hlim
    refine ⟨q, ⟨hq,hq'⟩, k-2, by omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hk']
    · rwa [hq.pow_minFac hk.ne'] at hmin

private def orderedAfter (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => decide (a < b) && orderedAfter b rest

private theorem orderedAfter_spec (a : ℕ) (xs : List ℕ) (h : orderedAfter a xs = true) :
    (a::xs).Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => simp
  | cons b rest ih =>
    simp only [orderedAfter, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := ih b h.2
    refine List.pairwise_cons.mpr ⟨?_, tail⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp tail).1 _ hr)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def order_check : orderedAfter 0 (events.map Prod.fst) = true := by decide +kernel

theorem events_order : (events.map Prod.fst).Pairwise (· < ·) :=
  (List.pairwise_cons.mp (orderedAfter_spec _ _ order_check)).2

theorem events_unique : (events.map Prod.fst).Nodup :=
  events_order.imp (fun h => Nat.ne_of_lt h)

theorem values_in_window {a b : ℕ} (hb : b ≤ limit) :
    ((events.map Prod.fst).filter (fun n => decide (a < n ∧ n ≤ b))).toFinset =
      (Finset.Ioc a b).filter (fun n => ¬n.Prime ∧ IsPrimePow n) := by
  ext n
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_map,
    Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨v,p⟩, hm, rfl⟩, hw⟩
    exact ⟨hw, (mem_events.mp hm).2.1, (mem_events.mp hm).2.2.1⟩
  · rintro ⟨hw, hn, hpow⟩
    exact ⟨⟨(n,n.minFac), mem_events.mpr ⟨hw.2.trans hb, hn, hpow, rfl⟩, rfl⟩, hw⟩

end PsiPowerEvents

namespace PsiReplay

open Finset PsiReducedLog

structure Bin where
  count : ℕ
  powerLo : ℕ
  powerHi : ℕ
  deriving DecidableEq, Repr

structure State where
  edge : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Valid (s : State) : Prop :=
  (s.lo : ℝ) ≤ Q * Chebyshev.psi s.edge ∧ (Q : ℝ) * Chebyshev.psi s.edge ≤ s.hi

def initial : State := ⟨1, 0, 0⟩

theorem initial_valid : Valid initial := by simp [Valid, initial, Chebyshev.psi_one]

def powerEvents (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (fun n => ¬n.Prime ∧ IsPrimePow n)

def canonical (a b : ℕ) : Bin :=
  ⟨(PsiBins.primes a b).card,
   ∑ n ∈ powerEvents a b, (logBounds n.minFac).lo,
   ∑ n ∈ powerEvents a b, (logBounds n.minFac).hi⟩

def Represents (v : Bin) (a b : ℕ) : Prop :=
  v.count = (PsiBins.primes a b).card ∧
  (v.powerLo : ℝ) ≤ Q * PsiBins.higherIncrement a b ∧
  (Q : ℝ) * PsiBins.higherIncrement a b ≤ v.powerHi

theorem canonical_represents (a b : ℕ) (hab : a ≤ b) : Represents (canonical a b) a b := by
  refine ⟨rfl, ?_⟩
  rw [PsiBins.higherIncrement_eq_sum a b hab]
  simp only [canonical, powerEvents, Nat.cast_sum, Finset.mul_sum]
  exact ⟨sum_le_sum fun n _ => (bounds n.minFac (Nat.minFac_pos n)).1,
    sum_le_sum fun n _ => (bounds n.minFac (Nat.minFac_pos n)).2⟩

def advanceWith (weight : ℕ → Bounds) (s : State) (b : ℕ) (v : Bin) : State :=
  ⟨b, s.lo + v.count * (weight (s.edge + 1)).lo + v.powerLo,
      s.hi + v.count * (weight b).hi + v.powerHi⟩

def advance := advanceWith logBounds

def WeightCorrect (weight : ℕ → Bounds) : Prop :=
  ∀ n : ℕ, 0 < n → Covers (Real.log n) (weight n)

theorem advanceWith_valid {weight : ℕ → Bounds} (hw : WeightCorrect weight)
    {s : State} {b : ℕ} {v : Bin}
    (hs : Valid s) (hab : s.edge < b) (hv : Represents v s.edge b) :
    Valid (advanceWith weight s b v) := by
  obtain ⟨hc, hpl, hpu⟩ := hv
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hp := PsiBins.prime_sum_bounds s.edge b (fun p => (Q : ℝ) * Real.log p)
    (weight (s.edge+1)).lo (weight b).hi
    (fun p hm => by
      have ik := (mem_Ioc.mp (mem_filter.mp hm).1).1
      refine (hw (s.edge+1) (by omega)).1.trans (mul_le_mul_of_nonneg_left ?_ hQ)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt ik))
    (fun p hm => by
      have ik := (mem_Ioc.mp (mem_filter.mp hm).1).2
      refine (mul_le_mul_of_nonneg_left ?_ hQ).trans (hw b (by omega)).2
      exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hm).2.pos) (by exact_mod_cast ik))
  rw [← Finset.mul_sum, ← hc] at hp
  have eq := congrArg (fun y : ℝ => (Q : ℝ) * y) (PsiBins.psi_increment_eq s.edge b hab.le)
  change (Q : ℝ) * (_ - _) = (Q : ℝ) * (_ + _) at eq
  rw [mul_sub, mul_add] at eq
  change _ ≤ _ ∧ _ ≤ _ at hs
  simp only [Valid, advanceWith, Nat.cast_add, Nat.cast_mul]
  exact ⟨by linarith only [hs.1, hp.1, hpl, eq], by linarith only [hs.2, hp.2, hpu, eq]⟩

theorem advance_valid {s : State} {b : ℕ} {v : Bin}
    (hs : Valid s) (hab : s.edge < b) (hv : Represents v s.edge b) :
    Valid (advance s b v) := advanceWith_valid bounds hs hab hv

def cellCheck (s t : State) : Prop :=
  (100 * PsiGrid.errorUnits Q s.edge t.edge s.lo t.hi)^2 ≤ (94 * Q)^2 * s.edge

instance (s t : State) : Decidable (cellCheck s t) := inferInstanceAs (Decidable (_ ≤ _))

def Covered (s t : State) : Prop :=
  ∀ x : ℝ, (s.edge : ℝ) ≤ x → x ≤ t.edge →
    |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x

/-- Initial cells can accumulate bounds with auditing disabled. Each audited step
    uses the enclosure before the step on the left and the new one on the right. -/
def run (read : ℕ → ℕ → Bin) (audit : Bool) (width stop : ℕ) : ℕ → State → Option State
  | 0, s => if s.edge = stop then some s else none
  | fuel+1, s =>
    if s.edge = stop then some s else
      let b := min stop (s.edge + width)
      let t := advance s b (read s.edge b)
      if s.edge < b ∧ (audit = true → cellCheck s t) then
        run read audit width stop fuel t
      else none

def Refines (read : ℕ → ℕ → Bin) (start stop : ℕ) : Prop :=
  ∀ a b, start ≤ a → a < b → b ≤ stop → Represents (read a b) a b

theorem run_sound {read : ℕ → ℕ → Bin} {audit : Bool} {width stop fuel : ℕ} {s t : State}
    (hr : Refines read s.edge stop) (hs : Valid s)
    (h : run read audit width stop fuel s = some t) :
    t.edge = stop ∧ Valid t ∧ (audit = true → s.edge < stop → Covered s t) := by
  induction fuel generalizing s with
  | zero =>
    simp only [run] at h
    split at h <;> simp_all
  | succ fuel ih =>
    simp only [run] at h
    split at h
    · cases h
      exact ⟨by assumption, hs, by omega⟩
    · split at h
      · rename_i ok
        let b := min stop (s.edge + width)
        let u := advance s b (read s.edge b)
        have hab : s.edge < b := ok.1
        have hbs : b ≤ stop := min_le_left _ _
        have hv : Valid u := advance_valid hs hab (hr _ _ le_rfl hab hbs)
        have hr' : Refines read u.edge stop :=
          fun a c ha hc hcs => hr a c (hab.le.trans ha) hc hcs
        obtain ⟨ht, htv, htail⟩ := ih hr' hv h
        refine ⟨ht, htv, fun ha _ x hx hy => ?_⟩
        by_cases hxu : x ≤ (b : ℝ)
        · exact PsiGrid.cell (by decide : 0 < Q) hs.1 hv.2 (ok.2 ha) hx hxu
        · have hbt : b < stop := by
            by_contra! hle
            have h' : (t.edge : ℝ) ≤ b := by exact_mod_cast ht ▸ hle
            exact hxu (hy.trans h')
          exact htail ha hbt x (le_of_not_ge hxu) hy
      · contradiction

theorem canonical_refines (start stop : ℕ) : Refines canonical start stop :=
  fun a b _ hab _ => canonical_represents a b hab.le

/-- A run starting from any certified integer endpoint may stop at the last
    full grid point before the requested interval. -/
theorem frozen_of_runs {prefixRead auditRead : ℕ → ℕ → Bin}
    {prefixWidth auditWidth left right prefixFuel auditFuel : ℕ}
    {s mid last : State}
    (hs : Valid s)
    (hp : Refines prefixRead s.edge left) (ha : Refines auditRead mid.edge right)
    (rp : run prefixRead false prefixWidth left prefixFuel s = some mid)
    (ra : run auditRead true auditWidth right auditFuel mid = some last)
    (hl : left ≤ 100000000) (hh : 1000000000 ≤ right) :
    ∀ x : ℝ, (10 : ℝ)^8 ≤ x → x ≤ (10 : ℝ)^9 →
      |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  obtain ⟨hm, hmid, _⟩ := run_sound hp hs rp
  obtain ⟨he, _, covered⟩ := run_sound ha hmid ra
  intro x hx hy
  apply covered rfl (by omega) x
  · rw [hm]
    apply le_trans _ hx
    norm_num
    exact_mod_cast hl
  · rw [he]
    apply le_trans hy
    norm_num
    exact_mod_cast hh

/-- A cursor may carry a list of packed prime counts and a sorted stream of
    prime powers. Its invariant ties the unread suffix to the current endpoint. -/
def StreamRefines {σ : Type*} (next : σ → ℕ → ℕ → Option (Bin × σ))
    (ready : σ → ℕ → Prop) (stop : ℕ) : Prop :=
  ∀ c a b v d, ready c a → a < b → b ≤ stop → next c a b = some (v, d) →
    Represents v a b ∧ ready d b

def streamRun {σ : Type*} (next : σ → ℕ → ℕ → Option (Bin × σ))
    (weight : ℕ → Bounds) (audit : Bool) (width stop : ℕ) :
    ℕ → State → σ → Option (State × σ)
  | 0, s, c => if s.edge = stop then some (s, c) else none
  | fuel+1, s, c =>
    if s.edge = stop then some (s, c) else
      let b := min stop (s.edge + width)
      match next c s.edge b with
      | none => none
      | some (v, d) =>
        let t := advanceWith weight s b v
        if s.edge < b ∧ (audit = true → cellCheck s t) then
          streamRun next weight audit width stop fuel t d
        else none

theorem streamRun_sound {σ : Type*} {next : σ → ℕ → ℕ → Option (Bin × σ)}
    {weight : ℕ → Bounds} {ready : σ → ℕ → Prop}
    {audit : Bool} {width stop fuel : ℕ} {s t : State} {c d : σ}
    (hr : StreamRefines next ready stop) (hw : WeightCorrect weight)
    (hc : ready c s.edge) (hs : Valid s)
    (h : streamRun next weight audit width stop fuel s c = some (t, d)) :
    t.edge = stop ∧ Valid t ∧ ready d t.edge ∧
      (audit = true → s.edge < stop → Covered s t) := by
  induction fuel generalizing s c with
  | zero =>
    simp only [streamRun] at h
    split at h <;> simp_all
  | succ fuel ih =>
    simp only [streamRun] at h
    split at h
    · cases h
      exact ⟨by assumption, hs, hc, by omega⟩
    · split at h
      · contradiction
      · rename_i val cur hnext
        split at h
        · rename_i ok
          let b := min stop (s.edge + width)
          let u := advanceWith weight s b val
          have hab : s.edge < b := ok.1
          obtain ⟨hval, hcur⟩ := hr _ _ _ _ _ hc hab (min_le_left _ _) hnext
          have hv : Valid u := advanceWith_valid hw hs hab hval
          obtain ⟨ht, htv, hd, htail⟩ := ih hcur hv h
          refine ⟨ht, htv, hd, fun ha _ x hx hy => ?_⟩
          by_cases hxu : x ≤ (b : ℝ)
          · exact PsiGrid.cell (by decide : 0 < Q) hs.1 hv.2 (ok.2 ha) hx hxu
          · have hbt : b < stop := by
              by_contra! hle
              have h' : (t.edge : ℝ) ≤ b := by exact_mod_cast ht ▸ hle
              exact hxu (hy.trans h')
            exact htail ha hbt x (le_of_not_ge hxu) hy
        · contradiction

theorem frozen_of_covered {s t : State} (hc : Covered s t)
    (hl : s.edge ≤ 100000000) (hh : 1000000000 ≤ t.edge) :
    ∀ x : ℝ, (10 : ℝ)^8 ≤ x → x ≤ (10 : ℝ)^9 →
      |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  intro x hx hy
  apply hc x
  · apply le_trans _ hx
    norm_num
    exact_mod_cast hl
  · apply le_trans hy
    norm_num
    exact_mod_cast hh

abbrev Event := ℕ × ℕ

def EventReady (limit : ℕ) (xs : List Event) (a : ℕ) : Prop :=
  xs.Pairwise (fun u v => u.1 < v.1) ∧ ∀ n p,
    (n, p) ∈ xs ↔ a < n ∧ n ≤ limit ∧ ¬n.Prime ∧ IsPrimePow n ∧ n.minFac = p

def splitEvents (b : ℕ) (xs : List Event) : List Event × List Event :=
  xs.span (fun e => decide (e.1 ≤ b))

private theorem splitEvents_mem (b : ℕ) (xs : List Event)
    (ho : xs.Pairwise (fun u v => u.1 < v.1)) (e : Event) :
    (e ∈ (splitEvents b xs).1 ↔ e ∈ xs ∧ e.1 ≤ b) ∧
    (e ∈ (splitEvents b xs).2 ↔ e ∈ xs ∧ b < e.1) := by
  simp only [splitEvents, List.span_eq_takeWhile_dropWhile]
  induction xs with
  | nil => simp
  | cons u us ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ho
    obtain ⟨hp, hs⟩ := ih tail
    by_cases hu : u.1 ≤ b
    · simp only [List.takeWhile_cons, List.dropWhile_cons, hu, decide_true, ite_true,
        List.mem_cons, hp, hs]
      constructor <;> grind
    · have hb : ∀ e ∈ u :: us, b < e.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · exact (Nat.lt_of_not_ge hu).trans (head x h)
      simp only [List.takeWhile_cons, List.dropWhile_cons, hu, decide_false, Bool.false_eq_true, ite_false,
        List.not_mem_nil, false_iff, not_and]
      constructor
      · exact fun h => Nat.not_le_of_lt (hb _ h)
      · exact ⟨fun h => ⟨h, hb _ h⟩, And.left⟩

theorem splitEvents_ready {limit a b : ℕ} {xs : List Event} (hr : EventReady limit xs a)
    (hab : a ≤ b) : EventReady limit (splitEvents b xs).2 b := by
  constructor
  · simp only [splitEvents, List.span_eq_takeWhile_dropWhile]
    exact hr.1.sublist (List.dropWhile_sublist _)
  · intro n p
    rw [(splitEvents_mem b xs hr.1 (n,p)).2, hr.2]
    simp only
    grind

private theorem event_weights {limit a b : ℕ} {xs : List Event}
    (hr : EventReady limit xs a) (hb : b ≤ limit) (w : ℕ → ℕ) :
    (((splitEvents b xs).1).map (fun e => w e.2)).sum =
      ∑ n ∈ powerEvents a b, w n.minFac := by
  let ys := (splitEvents b xs).1
  have hmem (n p : ℕ) : (n,p) ∈ ys ↔ (a < n ∧ n ≤ b) ∧
      ¬n.Prime ∧ IsPrimePow n ∧ n.minFac = p := by
    rw [show ys = (splitEvents b xs).1 from rfl, (splitEvents_mem b xs hr.1 (n,p)).1, hr.2]
    simp only
    grind
  have heq : (ys.map Prod.fst).toFinset = powerEvents a b := by
    ext n
    simp only [List.mem_toFinset, List.mem_map, powerEvents, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨v,p⟩, hp, rfl⟩
      exact ⟨(hmem v p |>.mp hp).1, (hmem v p |>.mp hp).2.1, (hmem v p |>.mp hp).2.2.1⟩
    · rintro ⟨h, hn, hh⟩
      exact ⟨(n,n.minFac), (hmem _ _).mpr ⟨h, hn, hh, rfl⟩, rfl⟩
  have hsub : ys.Sublist xs := by
    simp only [ys, splitEvents, List.span_eq_takeWhile_dropWhile]
    exact List.takeWhile_sublist _
  have hnodup : (ys.map Prod.fst).Nodup :=
    (List.pairwise_map.mpr (hr.1.sublist hsub)).imp (fun h => Nat.ne_of_lt h)
  rw [← heq, List.sum_toFinset _ hnodup, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨n,p⟩ hm
  exact congrArg w ((hmem _ _).mp hm).2.2.2.symm

/-- Each call advances over just the higher prime powers in the current bin. -/
def takePowerBinWith (weight : ℕ → Bounds) (count b : ℕ) (xs : List Event) : Bin × List Event :=
  let (here, rest) := splitEvents b xs
  (⟨count, (here.map fun e => (weight e.2).lo).sum,
    (here.map fun e => (weight e.2).hi).sum⟩, rest)

def takePowerBin := takePowerBinWith logBounds

theorem takePowerBin_spec {limit a b count : ℕ} {xs : List Event}
    (hr : EventReady limit xs a) (hab : a ≤ b) (hb : b ≤ limit)
    (hc : count = (PsiBins.primes a b).card) :
    Represents (takePowerBin count b xs).1 a b ∧ EventReady limit (takePowerBin count b xs).2 b := by
  refine ⟨?_, splitEvents_ready hr hab⟩
  have he : (takePowerBin count b xs).1 = canonical a b := by
    simp only [takePowerBin, takePowerBinWith, canonical, hc, event_weights hr hb (fun n => (logBounds n).lo),
      event_weights hr hb (fun n => (logBounds n).hi)]
  rw [he]
  exact canonical_represents a b hab

abbrev Cursor := ℕ × List Event

def packetNextWith (weight : ℕ → Bounds) (width : ℕ) (count : ℕ → ℕ) (c : Cursor) (a b : ℕ) :
    Option (Bin × Cursor) :=
  if b = a + width then
    let (v, tail) := takePowerBinWith weight (count c.1) b c.2
    some (v, (c.1 + 1, tail))
  else none

def packetNext := packetNextWith logBounds

def PacketReady (start width limit : ℕ) (c : Cursor) (a : ℕ) : Prop :=
  a = start + width * c.1 ∧ EventReady limit c.2 a

theorem packetNext_refines {start width stop limit : ℕ} {count : ℕ → ℕ} (hl : stop ≤ limit)
    (hc : ∀ i : ℕ, start + width * i + width ≤ stop →
      count i = (PsiBins.primes (start + width * i) (start + width * i + width)).card) :
    StreamRefines (packetNext width count) (PacketReady start width limit) stop := by
  intro c a b v d hready hab hb h
  obtain ⟨he, hr⟩ := hready
  simp only [packetNext, packetNextWith] at h
  split at h
  · rename_i eq
    cases h
    have hcount : count c.1 = (PsiBins.primes a b).card := by
      subst b
      subst a
      exact hc c.1 hb
    have hs := takePowerBin_spec hr hab.le (hb.trans hl) hcount
    exact ⟨hs.1, by simpa [he, Nat.mul_add, Nat.add_assoc] using eq, hs.2⟩
  · contradiction

end PsiReplay

namespace PsiEventBlocks

def beginEdge (j : ℕ) := 33600 + 8192*840*j
def endEdge (j : ℕ) := min PsiPowerEvents.limit (beginEdge (j+1))

/-- Each 20-bit record stores a prime base and a positive exponent below 32. -/
def decode : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, w =>
    let record := w % 1048576
    let p := record / 32
    (p^(record % 32),p) :: decode k (w/1048576)

def part0 := decode 404 0x147a2147221462214422143e21426213fa213ee213ea213de213d62002e513c6213b22138e2135a2135221346213362131e213122130a2016a312ee212e2212d62000e812be20166312b2212aa2129e2129a21292212862126a2125e212562124a212462123a2120e2120a211f2211ea211de211d22015a311c2211ba211b621196211862117e2117a2115a2114a2005e4113e211362001a60006e1106210e22014e310d2210be210ba210b2210a6210a2210822107e21066210522104e2104620146310422102a2101e2100a2000560fee20fda20fd620fc220fb620fa620f9e20f9a20f9220f8620f7620f6a2013a30f3e20f3a20f1a20f1620ef220ee620eda20ec220eae20eaa20ea220e9e20e9620e8a2012e3005640e6e20e4e20e3e2012a30e2620e1220dfa20df620dee20de220dbe20db220da620d9a20d8a20d7620d7220d5a20d4620d4220d3a2005240d0a20d0620cfe20cf22011630cca20cb620caa20ca620c9a20c9220c8e2011230c8220c7a20c5e20c562002650c4620c3e20c2e20c2220c1a20c0e20bf620be620bce2010630bb620baa20ba220b9e20b9620b9220b7e20b6620b5a20b562000550b4e20b3e20b32200fe30b2a20b2620b1e20b0220aee2000a90aca20aba2004a40aae20aa22001660a5e20a5220a4e20a3620a2e20a2a20a2220a1620a1220a06209fe209fa20006d09d6209c2209aa2099e2099a2098e209822097a200e2309622095220022509462093a209262091620902208fe200da308d2208c6208ba208aa200d63089e208922088a208862087e2085a2084e2084a2083620832200ce3081e208122080e20005407fa207f6200ca307ea207e2207ca207be207ae207a2207962078e2003e400c230772207662075a20752207422072e2071e2000e70716206ee206e6206e2206da206be206b6206b2206aa2003a400b23068e2067a206762066e2066a20656206522063a206262060a20602205f2205ea200a6305de205ce205c6205ba20006c05ae200053059e2058a2009e3057a20566205562054a205422052a205262051a2050e2050620502204ee2000a80092304d6204d2204ca2001a504be204b2204ae2008e304a220496204822047620472204662045a20086304462043a2002e404162041220005203fa203ee203e6203d6203ce203be2007a303a62039e2039a203922007630382203762036e203622035e2034a20006b03462033220016503222031a2030a2006a302fe202f6202ea202de2000510026402ce202c2202ba202b62000e602a2202962005e3027a202722026e202662024a200224023620056302322000a7022a2021e2021a2020e200523020220005001f620006a01e2201de201d2201ca201c62004a301be201a62018e2018a201822017e2

def part1 := decode 151 0x1cfa21cea21ce2201de31cd621cba21cb221cae21c9621c7621c6a21c5e21c4e21c4221c3a21c2e21c1221bfe21bfa21be621bce21bca201d231bb621baa21ba621b9a21b9221b8e21b7a21b6e21b5621b462007641b1a21b16201ca31b0e21b0a21b0221af221ad2201c631aaa21a9e21a7e21a7a21a5a21a5621a4221a3e21a2621a1e21a06201be31a02219f6219ee219e2219d6219ca219c62198e21976219722196a219662193a2192a219222191221906218ee218e6218da218c2218be218b6218822000aa18622185e2184a21822218162180e217f6201a6317ea217d2217c2217ba2179e2179621786217722176e2173621732217262171a21712216f6216de216ca216ba216ae216a2200057168e2167e2165a2165221646216362162a21622216062006a4018e315e6215e2215da215ce215ca215b22159e2018a315822157a2156a21556215522153e215322152e21526215162150a21502214fe214f620182314ea214de214ce214c6214c2214ae2017e314922

def part2 := decode 110 0x23862003a523562234e2234a22342223362231a200864230622302222de2021e322d2222c6222be222b22228e2228a200167021a322722225a2224e2222a222162220a221fa221e6221e2221ce221922218222176221622215e2020e3214a221462213a22126221222210e2210a220f6220f2220e6220d2220a22207e2207a22072220562204a220422203e202023201e220062000581ffa21ff621fde21fd221fb221fa621fa221f7621f6a21f6621f5a21f4e21f4621f4221f2a201f631efe21ed621ece21eb621eb221ea621e9e21e9a21e8e21e8621e6221e5221e4a21e2e21e1a21e1621e0e21df221dde21dda21db621daa21da220006f1d8621d7221d6e21d62201e231d3621d2a21d1e2007a41d0e2

def part3 := decode 87 0x28ea228e2228de228d6228b22289a2288a22876228662285e2284222836227fe227f2227e6227da227d6227be227b2227aa22786227762008e4275e2273e2273a2024a3272622722227162270e22702226f6226da226d2226ce226ba226ae2269e226922268a226862266e200226265a2264e226322261a2260e225fa225be225a22259a225822257e225722256a225662255e202363252e2251e224fa224f2224e6224e220232324be224a62248e224822246e224622245622452224462243e2243a2241a2022a323f6223ea223de223ce223ae223a22238a2

def part4 := decode 82 0x2dd622dca22dc222db622db222da622d9e22d8622d7a22d6a22d5e22d522000592d3e22d2e22d2622cea22cde22cda22cd222caa22c9e22c8a22c7a22c7222c6622c4a22c3622c3222c2a22c2622c1e2027a32c1222c0e22bee22bae22b9a22b8a22b8222b7622b6a2027232b3622b2e22b2222b1e22b0622afe22afa2026e32ad622ace22aca22abe22a9222a8622a8222a7a22a6e22a5622a5222a4a22a3e22a2e22a2222a1622a0a20266329ce2003e529c6229aa20092429962297a2296e22962229422293e229322291a2

def part5 := decode 68 0x32362322a231fa231ea231d6231ca231be231b2231ae231a22000e9318e2318223172231662315a2314e2313a231362311e2310a230fe230fa230ee230e2230ce2009e430aa2309a2309223086230762306e2306a202a23303a230262300e22ffe22fea22fe622fd222fc222faa22f9622f9222f7e22f7222f6622f4a22f3e22f3622f2a22f1a2029632ef622eee22ec622eba22e8222e6622e4e22e4622e1e22e1222df222dee22dda2

def part6 := decode 61 0x360a235fe235f6235e6200a6435c6235ae235aa2359e200266359223572235622355a235562354e23526202ce335122350e234fa234f6234d6234d2234a22349a2347e2346a2345e2345a23446234422342e234222340a23406233fa233da202c2333b62339e2338e2336a2336223356233522334620007033322332e2332623302232f2202ba332b6232a2232922328a202b633266232622

def part7 := decode 55 0x39f2239e6239c2202f6339922396e2396a2394a23946239322391a2391623902238e6238aa2389e238962388a2387a238662385a238562384e202ea338322382623812237ee237de237b2237ae237a22378a2377e2374e2373a2372223706236fe202de336e6236d6236ca236b2236aa2369e2000ab368e23682236762366e236622365e2364a236462

def part8 := decode 54 0x3d7623d5a23d4223d2a23d1e23d1223ce223cda23c9e23c9a23c9223c7a23c5e23c5623c4a23c2e23c2623c1623c0e23c0223bf22030a33bea23bc223bb623bae23b8a23b6e23b6623b4e23b4a23b3e23b3223b2a23b1223b0e23afa23af623aea23ae223ad223ac623aba23aa623a96202fe33a8223a7e23a7223a6a23a4623a4223a3623a122

def part9 := decode 55 0x40d2240ca240c6240be240a2203323409a2408e240662405a240522404e2403a240362402220005a3ffe23fe623fd623fce23fc223fa623f7623f6a23f5e23f4a23f3a23f3223f2e23f2223f0a23ef623eea23ece2032233ea223e9623e9223e7223e3623e1e23e1a23e0223dfa23dee2001a700b243dde2031a33dc623dba23d9623d8e23d8a23d822

def part10 := decode 45 0x43f6243ea243e2243d2243ca243ba243ae2438e243822034a3436a243662435e243422432e2432a2430a20346342fa242e6242be242b6242b22429e24292242822426a242262421a241fe241f6241de241da241ce241c62418a2418624172241622415624142241122004a540fa240ee2

def part11 := decode 45 0x46d6246c6246b2246a6246a22468a2466a24666203623465e246522464e246162461224606245ee2035e345da245ca245c2245b62457a2456e245462453e2453a245222450e2450a244fe244ea244e6244ce244c62449e244962447224462244562444a24442244362441e24412244062

def part12 := decode 46 0x49be249ba249b2249ae2499a249962498a200c2449762496a2495e24942249362490a248fe248fa248f220376348d6248ce248be2489a24886248822487a24852248322482e248162480a247f2247e6247de2036e347c6247ba247aa247922478a2477e247622475a2474e2472a2471e247062

def part13 := decode 42 0x4ca624c9624c7e24c7624c6a2039234c5224c4e24c2a24c1e24c1624c0a24bf224bee24bc224bb224b9e24b9a24b7a24b6224b5624b3e24b3a24b2e24b2624b1a24b0224ae624a9e24a9624a8624a7a24a622038234a4e24a3224a2624a0e24a02249f6249ee249ea2

def part14 := decode 40 0x4f5e24f4e24f3a24f3624f2a24efe24eee24ee624eda203a634ed624ebe24eaa24ea624e9a24e6e24e6a24e3224e2e24dea24dde2039e34dba24daa24d9624d9224d8624d6624d5a2039a34d3e24d3624d1e24d0624d0224cf624cde24cd224cca24cb22

def part15 := decode 38 0x51ee203be351da251be251b6251b2251aa251822517a251762513e2512e25102250ea250ce250c2250ba250b6250a2250922507e2507a25062250422503e25036250262501a2500e2500624fde24fc6200ca44fa224f8a24f8224f7224f662

def part16 := decode 35 0x545e2544a2543a254262005255402203ce353e6253da253d2253c6253ae253aa253862537e253562534e25342253362531e2530e25306252ea200ce452de252d2252ca252ba2528e2527e2524625242252222520a252062

def part17 := decode 34 0x56de256da256d2256aa2569e256962567e2567a25666256622564e25626255f6255e2255d6255c6255ba2559a2558a25576255722553a2552e255162551225506203d6354e6254da254d6254ca254be254aa2549e2

def part18 := decode 33 0x593e259262590e25902258ee258d220007158b2258ae25882258722586a2585e258462582e203ee3581e25812257fa257f2257e6257d6257ce2579a2577a257522574a25746257322572e2571a203e6356f62

def part19 := decode 33 0x5ba625b8e25b8a25b6a25b6625b5225b4225b3a25b1225ae225aca25ac225a9a25a9225a8620005b5a7625a3e25a3a25a0e259fe259de259d2259c6259c2203fa359b62599e25996200d64596e259662595a2

def part20 := decode 35 0x5dd625dce25da625d9a25d8625d822041635d6e25d6225d4a25d4625d3a25d2e25d2625d0a25cfe25cf22041235cde200da45cb625cae25c7e25c7225c6e25c6625c5a25c4a25c3e25c3225c1a25c0e25c0625c0225bbe2

def part21 := decode 33 0x601a2600225ff225fea25fda25fce25fba25fb625fa225f9e25f8625f6625f5625f4a2002e65f0625f0225efa25eea25ede2005655eae25ea225e9a25e9625e8a25e8225e5225e4e25e2225e1625e1225e0a2

def part22 := decode 31 0x6242262322621226206261fa261f6261de261ca261be261ae261a2261962618e2617e2617226152261462612a261222610a260fa260f2260e2260ce260b6260b2260aa260762606e26052260462

def part23 := decode 32 0x64522643a2642e2642a26412263fe20446363ee263da200e2463b6263aa2638e2638626362263522633e2633226322262fe262e6262da262ce262c2262ba262962628a26286262722625a2043a3624e2

def part24 := decode 29 0x666a2665e266562664a2660e265f2265e6265da265d2265a22659e26596265922656e265662655a2654e2653e265322651a264f6264ee264ea264de264d6264c6264ba264b22646a2

def part25 := decode 28 0x686e204663683626832268262681e26802267fa267e2267d6267a62679626782267722675a267462674226706266fe266f2266e6266d6266ce266be266b62045a3668e266822

def table : List (List (ℕ × ℕ)) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25]


def slice (j : ℕ) := table[j]?.getD []

def fromEvents (j : ℕ) :=
  PsiPowerEvents.events.filter (fun e => decide (beginEdge j < e.1 ∧ e.1 ≤ endEdge j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def slices_checked :
    (List.range 26).all (fun j => decide (slice j = fromEvents j)) = true := by decide +kernel

theorem slice_eq (j : ℕ) (hj : j < 26) : slice j = fromEvents j :=
  of_decide_eq_true ((List.all_eq_true.mp slices_checked) j (List.mem_range.mpr hj))

theorem slice_ready (j : ℕ) (hj : j < 26) :
    PsiReplay.EventReady (endEdge j) (slice j) (beginEdge j) := by
  rw [slice_eq j hj]
  constructor
  · have hs : PsiPowerEvents.events.Pairwise (fun u v => u.1 < v.1) :=
      List.pairwise_map.mp PsiPowerEvents.events_order
    exact hs.sublist (List.filter_sublist)
  · intro n p
    simp only [fromEvents, List.mem_filter, PsiPowerEvents.mem_events, decide_eq_true_eq]
    have hend : endEdge j ≤ PsiPowerEvents.limit := min_le_left _ _
    constructor
    · rintro ⟨⟨_,h₁,h₂,h₃⟩,ha,hb⟩
      exact ⟨ha,hb,h₁,h₂,h₃⟩
    · rintro ⟨ha,hb,h₁,h₂,h₃⟩
      exact ⟨⟨hb.trans hend,h₁,h₂,h₃⟩,ha,hb⟩

end PsiEventBlocks

namespace PsiClaim

open PsiReplay PsiReducedLog

def CountsCorrect (left n : ℕ) (words : ℕ × ℕ) : Prop :=
  ∀ k < n, PackedCounts.read words.1 words.2 k =
    (PsiBins.primes (left + 840*k) (left + 840*k + 840)).card

/-- One pair of bytes serves two adjacent cells. The last byte may serve only
    its even cell when the final block stops at an odd cell count. -/
theorem counts_of_bytes (start n : ℕ) (words : ℕ × ℕ) (hn : n ≤ 8192)
    (hb : ∀ i < 4096, let a := 210*(start+8*i)
      PackedCounts.byte words.1 i = (PsiBins.primes a (a+840)).card ∧
      PackedCounts.byte words.2 i = (PsiBins.primes (a+840) (a+1680)).card) :
    CountsCorrect (210*start) n words := by
  intro k hk
  have h := hb (k/2) (by omega)
  dsimp only at h
  unfold PackedCounts.read
  split
  · rename_i he
    change k % 2 = 0 at he
    rw [h.1, show 210*(start+8*(k/2)) = 210*start+840*k by omega]
  · rename_i ho
    change ¬k % 2 = 0 at ho
    rw [h.2, show 210*(start+8*(k/2))+840 = 210*start+840*k by omega,
      show 210*(start+8*(k/2))+1680 = 210*start+840*k+840 by omega]

def seed : State := ⟨33600, 144444045131776, 144452635066368⟩

theorem seed_valid : Valid seed := by
  rcases PsiBase.seed_psi with ⟨hlo,hhi⟩
  norm_num [seed, Valid, Q]
  constructor <;> linarith

/-- Prime counts and the independent power-event suffix certify the reader.
    The checked terminal state supplies the initial state for the next block. -/
theorem block_of_replay {weight : ℕ → Bounds} (hw : WeightCorrect weight)
    {s t : State} {words : ℕ × ℕ} {events : List Event}
    {n limit : ℕ} {audit : Bool}
    (hn : 0<n) (hl : s.edge+840*n ≤ limit) (counts : CountsCorrect s.edge n words)
    (pow : EventReady limit events s.edge) (hs : Valid s)
    (run_eq : (streamRun (packetNext 840 (PackedCounts.read words.1 words.2))
      weight audit 840 (s.edge+840*n) n s (0,events)).map Prod.fst = some t) :
    Valid t ∧ (audit = true → Covered s t) := by
  let next := packetNext 840 (PackedCounts.read words.1 words.2)
  have hr : StreamRefines next (PacketReady s.edge 840 limit) (s.edge+840*n) :=
    packetNext_refines hl (fun i hi => counts i (by omega))
  have ready : PacketReady s.edge 840 limit (0,events) s.edge := ⟨by simp,pow⟩
  change (streamRun next weight audit 840 (s.edge+840*n) n s (0,events)).map Prod.fst = some t at run_eq
  cases hrun : streamRun next weight audit 840 (s.edge+840*n) n s (0,events) with
  | none => simp [hrun] at run_eq
  | some z =>
    rcases z with ⟨t',c⟩
    have he : t'=t := by simpa only [hrun, Option.map_some, Option.some.injEq] using run_eq
    subst t'
    obtain ⟨_,valid,_,cover⟩ := streamRun_sound hr hw ready hs hrun
    exact ⟨valid, fun ha => cover ha (by omega)⟩

theorem join {s m t : State} (hleft : Covered s m) (hright : Covered m t) :
    Covered s t := by
  intro x hx hy
  by_cases h : x ≤ m.edge
  · exact hleft x hx h
  · exact hright x (le_of_not_ge h) hy

def Replayed (weight : ℕ → Bounds) (j : ℕ) (words : ℕ × ℕ)
    (s t : State) (n : ℕ) : Prop :=
  (streamRun (packetNext 840 (PackedCounts.read words.1 words.2)) weight
    (decide (14 ≤ j)) 840 (s.edge+840*n) n s (0,PsiEventBlocks.slice j)).map Prod.fst = some t

structure Layout (j : ℕ) (s : State) (n : ℕ) : Prop where
  begin_eq : s.edge = PsiEventBlocks.beginEdge j
  end_eq : s.edge + 840*n = PsiEventBlocks.endEdge j
  positive : 0 < n
  fits : n ≤ 8192

def point (bounds : ℕ → ℕ × ℕ) (j : ℕ) : State :=
  ⟨min PsiPowerEvents.limit (PsiEventBlocks.beginEdge j), (bounds j).1, (bounds j).2⟩

def cellsIn (j : ℕ) : ℕ := if j = 145 then 2597 else 8192

theorem point_layout (bounds : ℕ → ℕ × ℕ) (j : ℕ) (hj : j < 146) :
    Layout j (point bounds j) (cellsIn j) := by
  unfold point cellsIn
  constructor <;> try simp only [PsiEventBlocks.beginEdge, PsiEventBlocks.endEdge,
    PsiPowerEvents.limit]
  all_goals (try split_ifs) <;> omega

/-- Prefix blocks propagate the enclosure. Audited blocks share their endpoint
    with the preceding block and cover every real point in their union. -/
theorem chain {points : ℕ → State} {n : ℕ} (base : Valid (points 0))
    (step : ∀ j < n, Valid (points j) →
      Valid (points (j+1)) ∧ (14 ≤ j → Covered (points j) (points (j+1)))) :
    Valid (points n) ∧ (14 < n → Covered (points 14) (points n)) := by
  induction n with
  | zero => exact ⟨base, by omega⟩
  | succ n ih =>
    obtain ⟨v,c⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨v',c'⟩ := step n (by omega) v
    refine ⟨v', fun h => ?_⟩
    by_cases eq : n = 14
    · subst n
      exact c' le_rfl
    · exact join (c (by omega)) (c' (by omega))

end PsiClaim

open PsiReducedLog PsiReplay
namespace PsiNumeric

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def leaf (g : ℕ) : ℕ :=
  (if g < 32 then (if g < 16 then (if g < 8 then (if g < 4 then (if g < 2 then (if g < 1 then 0x3e853b503e8539c03d8914303d8912a03c8cddd03c8cdc403b9097b03b9096203a9442103a9440803997dcd03997db40389b6810389b6680379ee3d0379ee24036a24ff036a24e6035a5ac9035a5ab0034a8f97034a8f7e033ac36d033ac354032af649032af630031b282b031b2812030b5913030b58fa02fb890102fb88e802ebb7f702ebb7de02dbe5f302dbe5da02cc12f302cc12da02bc3ef702bc3ede02ac6a0102ac69e8029c9413029c93f8028cbd27028cbd0e027ce543027ce52a026d0c63026d0c4a025d3285025d326c024d57af024d5796023d7bdb023d7bc2022d9f0f022d9ef6021dc145021dc12c020de27f020de26601fe02bf01fe02a601ee21ff01ee21e601de404701de402e01ce5d8f01ce5d7601be79dd01be79c401ae952f01ae9516019eaf83019eaf6a018ec8db018ec8c2017ee135017ee11c016ef893016ef87a015f0ef3015f0eda014f2457014f243e013f38bd013f38a4012f4c25012f4c0c011f5e91011f5e78010f6ffd010f6fe400ff806b00ff805200ef8fdd00ef8fc400df9e5100df9e3800cfabc500cfabac00bfb83b00bfb82200afc3b300afc39a009fce2b009fce12008fd7a5008fd78c007fe021007fe008006fe79d006fe784005fee1b005fee02004ff399004ff380003ff819003ff800002ffb99002ffb80001ffe19001ffe00000fff99000fff800000000100000000 else 0x7d1227f07d1226607c19d3707c19d1e07b216fb07b216e207a28fcf07a28fb6079307b10793079807837ea307837e8a0773f4a10773f488076469b1076469980754ddcd0754ddb4074550f9074550e00735c3330735c31a07263479072634600716a4cf0716a4b6070714310707141806f782a306f7828a06e7f01f06e7f00606d85cab06d85c9206c8c84506c8c82c06b932eb06b932d206a99c9f06a99c86069a055f069a0546068a6d2b068a6d12067ad405067ad3ec066b39eb066b39d2065b9edd065b9ec4064c02dd064c02c4063c65eb063c65d2062cc803062cc7ea061d2925061d290c060d8957060d893e05fde89105fde87805ee46d705ee46be05dea42b05dea41205cf008b05cf007205bf5bf305bf5bda05afb66905afb65005a00fe905a00fd0059068750590685c0580c00b0580bff2057116ab0571169205616c5705616c3e0551c10d0551c0f4054214cd054214b4053267970532677e0522b96d0522b95405130a4b05130a3205035a3505035a1c04f3a92904f3a91004e3f72504e3f70c04d4442b04d4441204c4903904c4902004b4db5104b4db3804a5257504a5255c04956ea104956e880485b6d50485b6bc0475fe110475fdf80466445904664440045689a50456898c0446cdff0446cde60437115d04371144042753c5042753ac041795350417951c0407d5ad0407d59403f8152d03f81514) else (if g < 3 then 0xbaae3850baae36c0b9b998d0b9b99740b8c4eab0b8c4e920b7d02df0b7d02c60b6db62b0b6db6120b5e688b0b5e68720b4f1a030b4f19ea0b3fca8d0b3fca740b307a310b307a180b2128e70b2128ce0b11d6b50b11d69c0b0283930b02837a0af32f8b0af32f720ae3da970ae3da7e0ad484b70ad4849e0ac52def0ac52dd60ab5d6390ab5d6200aa67d970aa67d7e0a97240b0a9723f20a87c9910a87c9780a786e2d0a786e140a6911db0a6911c20a59b49f0a59b4860a4a56770a4a565e0a3af7630a3af74a0a2b97610a2b97480a1c36730a1c365a0a0cd49b0a0cd48209fd71d309fd71ba09ee0e1f09ee0e0609dea98109dea96809cf43f309cf43da09bfdd7909bfdd6009b0761109b075f809a10dbd09a10da40991a4790991a46009823a4909823a300972cf2b0972cf1209636321096363080953f6270953f60e0944883f094488260935196b093519520925a9a50925a98c091638f5091638dc0906c7550906c73c08f754c508f754ac08e7e14908e7e13008d86cdb08d86cc208c8f77f08c8f76608b9813508b9811c08aa09fb08aa09e2089a91d3089a91ba088b18bb088b18a2087b9eb3087b9e9a086c23bd086c23a4085ca7d3085ca7ba084d2afd084d2ae4083dad37083dad1e082e2e7f082e2e66081eaed9081eaec0080f2e41080f2e2807ffacb907ffaca007f02a4307f02a2a07e0a6d907e0a6c0 else 0xf7608f50f7608dc0f66f8930f66f87a0f57e74b0f57e7320f48d5230f48d50a0f39c2150f39c1fc0f2aae270f2aae0e0f1b99530f1b993a0f0c839b0f0c83820efd6d010efd6ce80eee55850eee556c0edf3d210edf3d080ed023db0ed023c20ec109b30ec1099a0eb1eea30eb1ee8a0ea2d2b30ea2d29a0e93b5db0e93b5c20e8498210e8498080e7579810e7579680e6659ff0e6659e60e5739930e57397a0e4818470e48182e0e38f6130e38f5fa0e29d2f90e29d2e00e1aaeff0e1aaee60e0b8a1b0e0b8a020dfc64550dfc643c0ded3da50ded3d8c0dde16150dde15fc0dceed9d0dceed840dbfc43b0dbfc4220db099f90db099e00da16ecd0da16eb40d9242bf0d9242a60d8315c70d8315ae0d73e7e90d73e7d00d64b9250d64b90c0d55897d0d5589640d4658ed0d4658d40d3727730d37275a0d27f5150d27f4fc0d18c1cf0d18c1b60d098da30d098d8a0cfa588f0cfa58760ceb22950ceb227c0cdbebb30cdbeb9a0cccb3e90cccb3d00cbd7b370cbd7b1e0cae419d0cae41840c9f071d0c9f07040c8fcbb30c8fcb9a0c808f610c808f480c7152270c71520e0c6214070c6213ee0c52d4fb0c52d4e20c4395090c4394f00c34542f0c3454160c25126b0c2512520c15cfbd0c15cfa40c068c270c068c0e0bf747a70bf7478e0be8023f0be802260bd8bbef0bd8bbd60bc974b50bc9749c0bba2c910bba2c78)) else (if g < 6 then (if g < 5 then 0x1333000f1332fff6132427931324277a13154e3b13154e2213067407130673ee12f798f712f798de12e8bd0912e8bcf012d9e03f12d9e02612cb029b12cb028212bc241712bc23fe12ad44b512ad449c129e6475129e645c128f835b128f83421280a1611280a1481271be8d1271be741262dad71262dabe1253f6451253f62c124510d5124510bc12362a8712362a6e1227435d1227434412185b5112185b38120972691209725011fa88a111fa888811eb9dfd11eb9de411dcb27b11dcb26211cdc61711cdc5fe11bed8d511bed8bc11afeab711afea9e11a0fbb711a0fb9e11920bd911920bc011831b1d11831b041174297f1174296611653703116536ea115643ab1156439211474f6f11474f5611385a5311385a3a1129645b11296442111a6d7f111a6d66110b75c5110b75ac10fc7d2d10fc7d1410ed83af10ed839610de895710de893e10cf8e1d10cf8e0410c0920110c091e810b1950310b194ea10a2972910a297101093986b10939852108498c9108498b01075984b10759832106696eb106696d2105794a910579490104891851048916c10398d8110398d68102a889b102a8882101b82d3101b82ba100c7c29100c7c100ffd749f0ffd74860fee6c310fee6c180fdf62e30fdf62ca0fd058b30fd0589a0fc14d9d0fc14d840fb241a90fb241900fa334cf0fa334b40f9427150f9426fc0f8518750f85185c else 0x16e2314b16e2313216d38f1f16d38f0616c4ec1f16c4ec0616b6484716b6482e16a7a39b16a7a3821698fe151698fdfc168a57bb168a57a2167bb087167bb06e166d0881166d0868165e5f9f165e5f86164fb5eb164fb5d216410b5b16410b4216325ff916325fe01623b3bd1623b3a4161506a916150690160658bf160658a615f7a9fd15f7a9e415e8fa6315e8fa4a15da49f115da49d815cb98a715cb988e15bce68915bce67015ae338d15ae3374159f7fbd159f7fa41590cb151590cafc158215931582157a15735f3715735f1e1564a8071564a7ee1555eff91555efe015473717154736fe15387d5715387d3e1529c2c31529c2aa151b0755151b073c150c4b0d150c4af414fd8ded14fd8dd414eecff114eecfd814e0111d14e0110414d1517314d1515a14c290eb14c290d214b3cf8914b3cf7014a50d5114a50d3814964a3d14964a241487864f148786361478c1871478c16e1469fbe51469fbcc145b3569145b3550144c6e11144c6df8143da5df143da5c6142edcd3142edcba142012ed142012d41411482f1411481614027c9114027c7813f3b01913f3b00013e4e2c713e4e2ae13d6149913d6148013c7459313c7457a13b875ad13b8759413a9a4ef13a9a4d6139ad355139ad33c138c00dd138c00c4137d2d8b137d2d72136e595f136e5946135f8455135f843c1350ae6d1350ae541341d7ab1341d792) else (if g < 7 then 0x1a8400bb1a8400a21a7593591a7593401a6725231a67250a1a58b6211a58b6081a4a464d1a4a46341a3bd5a91a3bd5901a2d64311a2d64181a1ef1ed1a1ef1d41a107ed71a107ebe1a020aef1a020ad619f3963719f3961e19e520ad19e5209419d6aa5119d6aa3819c8332519c8330c19b9bb2919b9bb1019ab425919ab4240199cc8bb199cc8a2198e4e4b198e4e32197fd307197fd2ee197156f3197156d81962da0b1962d9f219545c5319545c3a1945ddc71945ddae19375e6919375e501928de3d1928de24191a5d39191a5d20190bdb67190bdb4e18fd58bf18fd58a618eed54718eed52e18e050fb18e050e218d1cbdd18d1cbc418c345ed18c345d418b4bf2718b4bf0e18a6378f18a637761897af251897af0c188925e9188925d0187a9bd7187a9bbe186c10f3186c10da185d8539185d8520184ef8af184ef89618406b5118406b381831dd1b1831dd0218234e1518234dfc1814be391814be2018062d8b18062d7217f79c0717f79bee17e909b117e9099817da768317da766a17cbe28317cbe26a17bd4dad17bd4d9417aeb80517aeb7ec17a0218517a0216c17918a3117918a181782f2091782f1f01774590b177458f21765bf391765bf20175724911757247817488915174888fc1739ecc11739eca8172b4f9b172b4f82171cb19d171cb184170e12c9170e12b016ff731f16ff730616f0d2a116f0d288 else 0x1e18ce3b1e18ce221e0a94271e0a940e1dfc594b1dfc59321dee1da31dee1d8a1ddfe12f1ddfe1161dd1a3f31dd1a3da1dc365eb1dc365d21db527171db526fe1da6e7791da6e7601d98a7111d98a6f81d8a65dd1d8a65c41d7c23dd1d7c23c41d6de1111d6de0f81d5f9d7b1d5f9d621d5159171d5158fe1d4313eb1d4313d21d34cdf51d34cddc1d26872f1d2687161d183f9f1d183f861d09f7411d09f7281cfbae191cfbae001ced64231ced640a1cdf19631cdf194a1cd0cdd51cd0cdbc1cc2817b1cc281621cb434571cb4343e1ca5e6631ca5e64a1c9797a51c97978c1c8948171c8947fe1c7af7bf1c7af7a61c6ca6971c6ca67e1c5e54a51c5e548c1c5001e31c5001ca1c41ae571c41ae3e1c3359fd1c3359e41c2504d31c2504ba1c16aedd1c16aec41c08581b1c0858021bfa008b1bfa00721beba82d1beba8141bdd4f011bdd4ee81bcef5071bcef4ee1bc09a3d1bc09a241bb23ea71bb23e8e1ba3e2411ba3e2281b9585111b9584f61b8727111b8726f81b78c8411b78c8281b6a68a31b6a688a1b5c08371b5c081e1b4da6f91b4da6e01b3f44ef1b3f44d61b30e2171b30e1fe1b227e6f1b227e561b1419f51b1419dc1b05b4b11b05b4981af74e9b1af74e821ae8e7b51ae8e79c1ada80011ada7fe81acc177d1acc17641abdae2b1abdae121aaf44051aaf43ec1aa0d9131aa0d8fa1a926d4d1a926d34))) else (if g < 12 then (if g < 10 then (if g < 9 then 0x21a0f5a921a0f5902192ed812192ed682184e48f2184e4762176dadb2176dac22168d0632168d04a215ac521215ac508214cb91b214cb902213eac51213eac3821309ec321309eaa2122906f21229054211481552114813c210671752106715c20f860cd20f860b420ea4f6320ea4f4a20dc3d3320dc3d1a20ce2a3b20ce2a2220c0167d20c0166420b201f920b201e020a3ecaf20a3ec962095d69f2095d6862087bfc72087bfae2079a8292079a810206b8fc5206b8fac205d769b205d7682204f5ca7204f5c8e204141ef204141d6203326712033265820250a2b20250a122016ed1d2016ed042008cf492008cf301ffab0ad1ffab0941fec91471fec912e1fde711d1fde71041fd050291fd050101fc22e6f1fc22e561fb40beb1fb40bd21fa5e8a31fa5e88a1f97c4911f97c4781f899fb71f899f9e1f7b7a151f7b79fc1f6d53a91f6d53901f5f2c751f5f2c5c1f51047b1f5104621f42dbb91f42dba01f34b22d1f34b2141f2687d71f2687be1f185cbb1f185ca21f0a30d51f0a30bc1efc04251efc040c1eedd6ad1eedd6941edfa86d1edfa8541ed179631ed1794a1ec349911ec349781eb518f31eb518da1ea6e78d1ea6e7741e98b55d1e98b5441e8a82651e8a824c1e7c4ea31e7c4e8a1e6e1a151e6e19fc1e5fe4bf1e5fe4a61e51ae9f1e51ae861e4377b71e43779e1e3540011e353fe81e2707831e27076a else 0x251ccf27251ccf0e250ef78d250ef77425011f3325011f1a24f3461724f345fe24e56c3b24e56c2224d7919f24d7918624c9b64324c9b62a24bbda2b24bbda1224adfd4f24adfd3624a01fb324a01f9a249241572492413e2484623b2484622224768261247682482468a1c12468a1a8245ac065245ac04c244cde49244cde30243efb67243efb4e243117c9243117b0242333672423334e24154e4724154e2e240768612407684823f981bd23f981a423eb9a5b23eb9a4223ddb23323ddb21a23cfc94923cfc92e23c1df9f23c1df8623b3f53323b3f51a23a60a0523a609ec23981e1723981dfe238a3167238a314e237c43f5237c43dc236e55bf236e55a6236066c9236066b02352770f235276f6234486952344867c233695552336953c2328a3572328a33e231ab095231ab07c230cbd0f230cbcf622fec8c722fec8ae22f0d3bd22f0d3a222e2ddef22e2ddd622d4e75f22d4e74622c6f00d22c6eff422b8f7f522b8f7dc22aaff1b22aaff02229d057d229d0564228f0b1d228f0b0422810ff922810fe022731411227313f8226517672265174e225719fb225719e222491bc922491bb0223b1cd1223b1cb8222d1d17222d1cfe221f1c99221f1c8022111b5722111b3e220319512203193821f5168721f5166e21e712f721e712de21d90ea321d90e8a21cb098d21cb097421bd03b121bd039821aefd0f21aefcf6) else (if g < 11 then 0x288caf4f288caf36287f06f9287f06e028715de528715dcc2863b4172863b3fe285609912856097828485e4d28485e34283ab24f283ab236282d0595282d057c281f581d281f58042811a9f12811a9d82803fb052803faec27f64b5f27f64b4627e89aff27e89ae627dae9e327dae9ca27cd380b27cd37f227bf857727bf855e27b1d22927b1d21027a41e1d27a41e04279669552796693c2788b3d32788b3ba277afd93277afd7a276d4699276d4680275f8ee1275f8ec82751d6712751d65827441d3f27441d26273663552736633c2728a8ad2728a894271aed49271aed30270d3125270d310c26ff744726ff742e26f1b6ad26f1b69226e3f85526e3f83c26d6394126d6392826c8796f26c8795626bab8df26bab8c626acf79326acf77a269f358d269f3574269172c5269172ac2683af412683af282675eb012675eae826682603266825ea265a6047265a602e264c99cb264c99b2263ed293263ed27a26310a9d26310a84262341e7262341ce261578752615785c2607ae452607ae2c25f9e35725f9e33e25ec17ab25ec179225de4b4125de4b2825d07e1925d07e0025c2b03125c2b01825b4e18b25b4e17225a7122725a7120e25994201259941e8258b711f258b7106257d9f7d257d9f64256fcd1b256fcd022561f9fb2561f9e22554261d255426042546517f2546516625387c2125387c08252aa607252aa5ee else 0x2bf0e7592bf0e7402be36d052be36cec2bd5f1fb2bd5f1e22bc8763d2bc876242bbaf9c72bbaf9ae2bad7c9d2bad7c842b9ffebb2b9ffea22b9280232b92800a2b8500d72b8500be2b7780d52b7780bc2b6a001b2b6a00022b5c7ea92b5c7e902b4efc832b4efc6a2b4179a72b41798e2b33f6132b33f5fa2b2671c92b2671b02b18ecc72b18ecae2b0b670d2b0b66f42afde09f2afde0862af0597b2af059622ae2d19f2ae2d1862ad5490b2ad548f22ac7bfc12ac7bfa82aba35bf2aba35a62aacab032aacaaea2a9f1f932a9f1f7a2a9193692a9193502a8406892a8406702a7678f32a7678da2a68eaa52a68ea8c2a5b5b9d2a5b5b842a4dcbdb2a4dcbc22a403b652a403b4c2a32aa332a32aa1a2a25184f2a2518362a1785af2a1785962a09f2592a09f24029fc5e4729fc5e2e29eec97f29eec96429e133ff29e133e629d39dc529d39dac29c606d329c606ba29b86f2929b86f1029aad6c529aad6ac299d3da9299d3d90298fa3d5298fa3bc298209432982092a29746dfb29746de22966d1fb2966d1e22959354129593528294b97cf294b97b6293df9a1293df98829305abb29305aa22922bb1d2922bb0429151ac129151aa8290779af2907799628f9d7e128f9d7c828ec355b28ec354228de921b28de920228d0ee1f28d0ee0628c3496b28c3495228b5a3fd28b5a3e428a7fdd328a7fdba289a56ef289a56d6)) else (if g < 14 then (if g < 13 then 0x2f49c5492f49c5302f3c77c72f3c77ae2f2f29932f2f297a2f21dab12f21da962f148b1f2f148b062f073ad92f073ac02ef9e9e12ef9e9c82eec983b2eec98222edf45e12edf45c82ed1f2d52ed1f2bc2ec49f192ec49f002eb74aab2eb74a922ea9f58b2ea9f5722e9c9fbb2e9c9fa22e8f49332e8f491a2e81f1ff2e81f1e62e749a192e749a002e67417d2e6741642e59e8312e59e8182e4c8e332e4c8e1a2e3f33852e3f336c2e31d8212e31d8082e247c0d2e247bf42e171f432e171f2a2e09c1c92e09c1b02dfc639d2dfc63842def04bd2def04a42de1a52b2de1a5122dd444e52dd444cc2dc6e3ed2dc6e3d42db982412db982282dac1fe52dac1fcc2d9ebccf2d9ebcb62d91590d2d9158f42d83f4932d83f47a2d768f672d768f4e2d69298b2d6929722d5bc2f72d5bc2dc2d4e5bb12d4e5b982d40f3b72d40f39e2d338b092d338af02d2621a72d26218e2d18b7932d18b77a2d0b4cc92d0b4cb02cfde14d2cfde1342cf0751b2cf075002ce308332ce3081a2cd59a972cd59a7e2cc82c4b2cc82c322cbabd492cbabd302cad4d912cad4d782c9fdd252c9fdd0c2c926c052c926bec2c84fa2f2c84fa162c7787a52c77878c2c6a14672c6a144e2c5ca0732c5ca05a2c4f2bcb2c4f2bb02c41b6692c41b6502c3440572c34403e2c26c98f2c26c9762c1952132c1951fa2c0bd9df2c0bd9c62bfe60f52bfe60dc else 0x329794273297940e328a7251328a7238327d4fd1327d4fb832702ca532702c8c326308c7326308ae3255e4433255e42a3248bf0b3248bef2323b992d323b9914322e729f322e728632214b6332214b4a3214237d321423643206fae93206fad031f9d1a731f9d18e31eca7b931eca7a031df7d1b31df7d0231d251d131d251b831c525d931c525c031b7f93531b7f91c31aacbe331aacbca319d9de3319d9dca31906f3531906f1c31833fd931833fc031760fd131760fb83168df193168df00315badb3315bad9a314e7ba1314e7b88314148dd314148c43134156d313415543126e14f3126e1363119ac833119ac6a310c7707310c76ee30ff40df30ff40c630f20a0730f209ee30e4d28130e4d26830d79a4d30d79a3430ca616530ca614c30bd27d330bd27ba30afed9130afed7830a2b29f30a2b286309576ff309576e630883aaf30883a96307afdb1307afd98306dc003306dbfea306081a73060818e3053429b30534282304602dd304602c43038c2733038c25a302b8159302b8140301e3f8b301e3f723010fd113010fcf83003b9e73003b9ce2ff6760d2ff675f42fe931812fe931682fdbec472fdbec2e2fcea65d2fcea6442fc15fc12fc15fa82fb418752fb4185c2fa6d07b2fa6d0622f9987cd2f9987b42f8c3e6f2f8c3e562f7ef4652f7ef44c2f71a9a72f71a98e2f645e3b2f645e222f5712172f5711fe) else (if g < 15 then 0x35da9c1535da9bfc35cda4d135cda4b835c0ace735c0acce35b3b45335b3b43a35a6bb1535a6bafc3599c1333599c11a358cc6a3358cc68a357fcb6f357fcb563572cf933572cf7a3565d30b3565d2f23558d5db3558d5c2354bd805354bd7ec353ed983353ed96a3531da5b3531da423524da893524da703517da0d3517d9f4350ad8e9350ad8d034fdd71b34fdd70234f0d4a534f0d48c34e3d18534e3d16a34d6cdb934d6cda034c9c94934c9c93034bcc42934bcc41034afbe6334afbe4a34a2b7f334a2b7da3495b0db3495b0c23488a9193488a900347ba0ad347ba094346e9795346e977c34618dd334618dba345483673454834e344778533447783a343a6c95343a6c7c342d6029342d601034205317342052fe3413455b34134542340636f1340636d833f927df33f927c633ec182133ec180833df07b733df079e33d1f6a533d1f68c33c4e4e933c4e4d033b7d28133b7d26833aabf6b33aabf52339dabad339dab94339097453390972c338382313383821833766c7133766c5833695607336955ee335c3ef1335c3ed8334f272d334f271433420ec133420ea63334f5a93334f58e3327dbe53327dbcc331ac177331ac15e330da659330da63e33008a9333008a7a32f36e1f32f36e0632e650ff32e650e632d9333732d9331e32cc14bd32cc14a432bef59932bef58032b1d5c932b1d5b032a4b54d32a4b534 else 0x391322873913226e390654c3390654aa38f9865b38f9864238ecb75138ecb73838dfe7a138dfe78838d3174d38d3173438c6465938c6464038b974bf38b974a638aca27d38aca264389fcf99389fcf803892fc0f3892fbf6388627e5388627cc38795313387952fa386c7d9b386c7d82385fa77f385fa7663852d0bf3852d0a63845f95b3845f9423839214f38392136382c48a3382c488a381f6f4d381f6f34381295553812953c3805bab93805baa037f8df7537f8df5c37ec038d37ec037437df26fb37df26e237d249c937d249b037c56bed37c56bd437b88d6f37b88d5637abae4b37abae32379ece81379ece683791ee0f3791edf637850cfd37850ce437782b3f37782b26376b48dd376b48c4375e65d9375e65c0375182273751820e37449dd537449dbc3737b8db3737b8c2372ad339372ad320371decf5371decdc37110607371105ee37041e7337041e5a36f7363b36f7362236ea4d5736ea4d3e36dd63cf36dd63b636d079a336d0798a36c38ecb36c38eb236b6a35336b6a33836a9b72d36a9b714369cca63369cca4a368fdcf3368fdcda3682eed93682eec03676001b36760002366910b53669109c365c20a5365c208c364f2ff3364f2fda36423e9136423e7836354c8f36354c76362859e3362859ca361b668d361b6674360e7291360e727836017ded36017dd435f488a535f4888c35e792b135e79298)))) else (if g < 24 then (if g < 20 then (if g < 18 then (if g < 17 then 0x3c416a453c416a2c3c34c4ff3c34c4e63c281f173c281efe3c1b788f3c1b78763c0ed1673c0ed14e3c02299f3c0229863bf581353bf5811c3be8d82b3be8d8123bdc2e833bdc2e6a3bcf84393bcf84203bc2d94f3bc2d9363bb62dc53bb62dac3ba9819b3ba981823b9cd4d13b9cd4b83b9027633b90274a3b8379553b83793a3b76caa73b76ca8e3b6a1b593b6a1b403b5d6b693b5d6b503b50bad93b50bac03b4409a53b44098c3b3757d33b3757ba3b2aa55f3b2aa5463b1df2493b1df2303b113e933b113e7a3b048a393b048a203af7d5413af7d5283aeb1fa53aeb1f8c3ade69693ade69503ad1b28d3ad1b2743ac4fb0d3ac4faf43ab842eb3ab842d23aab8a273aab8a0e3a9ed0c13a9ed0a83a9216bb3a9216a03a855c113a855bf83a78a0c53a78a0ac3a6be4d73a6be4be3a5f28493a5f28303a526b173a526afe3a45ad453a45ad2c3a38eecd3a38eeb43a2c2fb53a2c2f9c3a1f6ff73a1f6fde3a12af993a12af803a05ee993a05ee8039f92cf739f92cde39ec6ab139ec6a9839dfa7c939dfa7b039d2e43d39d2e42439c6200b39c61ff239b95b3b39b95b2239ac95c739ac95ae399fcfad399fcf94399308f3399308da398641953986417c397979933979797a396cb0ed396cb0d4395fe7a5395fe78c39531db939531da03946532939465310393987f5393987dc392cbc1f392cbc06391fefa5391fef8c else 0x3f65b3c13f65b3a83f5935f53f5935dc3f4cb78f3f4cb7763f40388f3f4038763f33b8ef3f33b8d63f2738b13f2738983f1ab7d73f1ab7be3f0e36633f0e364a3f01b4553f01b43c3ef531a73ef5318e3ee8ae5d3ee8ae443edc2a793edc2a603ecfa5f53ecfa5dc3ec320d53ec320bc3eb69b1b3eb69b003eaa14bf3eaa14a63e9d8dcb3e9d8db23e9106373e91061e3e847e053e847dec3e77f5393e77f5203e6b6bd13e6b6bb83e5ee1c73e5ee1ae3e5257233e52570a3e45cbe33e45cbca3e3940013e393fe83e2cb3853e2cb36c3e20266b3e2026523e1398b53e13989c3e070a5f3e070a463dfa7b6b3dfa7b523dedebd93dedebc03de15bab3de15b923dd4cadf3dd4cac63dc839753dc8395c3dbba76b3dbba7523daf14c53daf14ac3da281833da281683d95ed9f3d95ed863d89591d3d8959043d7cc3ff3d7cc3e63d702e413d702e263d6397e33d6397ca3d5700eb3d5700d23d4a69513d4a69383d3dd1193d3dd1003d3138413d3138283d249ecd3d249eb43d1804b93d1804a03d0b6a073d0b69ee3cfeceb53cfece9c3cf232c53cf232ac3ce596353ce5961c3cd8f9073cd8f8ee3ccc5b393ccc5b203cbfbccd3cbfbcb43cb31dc13cb31da83ca67e173ca67dfe3c99ddc93c99ddb03c8d3cdf3c8d3cc63c809b573c809b3e3c73f92d3c73f9143c6756613c6756483c5ab2f93c5ab2e03c4e0eef3c4e0ed6) else (if g < 19 then 0x42803cf342803cda4273e5b54273e59c42678ddb42678dc2425b3567425b354e424edc5f424edc46424282bd424282a44236287f423628664229cdaf4229cd96421d7241421d72284211163d421116244204b99d4204b98441f85c6941f85c5041ebfe9741ebfe7e41dfa02f41dfa01641d3412f41d3411641c6e19341c6e17a41ba816141ba814841ae209141ae207841a1bf2d41a1bf1441955d2d41955d144188fa954188fa7c417c9761417c9748417033974170337e4163cf314163cf1841576a3141576a18414b0499414b0480413e9e67413e9e4e4132379b413237824125d0334125d01a411968354119681c410cff99410cff80410096674100964e40f42c9740f42c7e40e7c22f40e7c21640db572f40db571640ceeb9340ceeb7a40c27f5d40c27f4440b6128940b6127040a9a51f40a9a504409d3717409d36fe4090c8794090c85e4084593f408459264077e9694077e950406b78f9406b78e0405f07ed405f07d4405296494052962e40462407404623ee4039b12b4039b112402d3db3402d3d9a4020c9a34020c98a401454f5401454dc4007dfad4007df943ffb69c93ffb69b03feef34b3feef3323fe27c333fe27c1a3fd6047d3fd604643fc98c2b3fc98c123fbd133d3fbd13243fb099b73fb0999e3fa41f933fa41f7a3f97a4d13f97a4b83f8b29793f8b29603f7ead833f7ead6a3f7230ef3f7230d6 else 0x459141b74591419e4585101345850ffa4578dddb4578ddc2456cab11456caaf6456077b145607798455443b9455443a045480f3145480f18453bda11453bd9f8452fa45b452fa44245236e1545236dfc451737354517371c450affc1450affa844fec7b744fec79e44f28f1b44f28f0244e655e944e655d044da1c1d44da1c0444cde1c144cde1a844c1a6cb44c1a6b244b56b4344b56b2a44a92f2144a92f08449cf26d449cf2544490b5234490b50a4484774144847728447838cb447838b2446bf9bf446bf9a6445fba1d445fba04445379e3445379ca44473915444738fc443af7b1443af796442eb5b3442eb59a442273214422730844162ff944162fe04409ec3b4409ec2243fda7e743fda7ce43f162fd43f162e443e51d7943e51d6043d8d76343d8d74843cc90b343cc909a43c0496f43c0495643b4019143b4017843a7b91f43a7b906439b7015439b6ffc438f2673438f265a4382dc3b4382dc224376916b43769150436a4605436a45ec435dfa09435df9f04351ad734351ad5a434560474345602c433912834339126a432cc429432cc410432075354320751c431425ab431425924307d5894307d57042fb84cf42fb84b642ef338142ef336842e2e19942e2e18042d68f1742d68efe42ca3bff42ca3be642bde84d42bde83442b1940542b193ec42a53f2542a53f0c4298e9ad4298e994428c939d428c9384)) else (if g < 22 then (if g < 21 then 0x4898fbaf4898fb96488ceec9488ceeb04880e1514880e1384874d3494874d3304868c4b14868c498485cb585485cb56c4850a5c94850a5b04844957b484495604838849948388480482c7329482c7310482061274820610e48144e9148144e7848083b6b48083b5247fc27b347fc279a47f0136947f0135047e3fe8b47e3fe7247d7e91d47d7e90447cbd31f47cbd30647bfbc8d47bfbc7447b3a56947b3a55047a78db347a78d9a479b756b479b7552478f5c8f478f5c7647834321478343084777292147772908476b0e91476b0e76475ef367475ef34e4752d7b14752d7984746bb674746bb4e473a9e8b473a9e72472e8119472e81004722631b47226302471644834716446a470a255b470a254246fe05a146fe058846f1e55546f1e53a46e5c47146e5c45846d9a2ff46d9a2e646cd80f746cd80de46c15e5b46c15e4246b53b2f46b53b1646a9176b46a91752469cf319469cf3004690ce314690ce184684a8b54684a89c467882a34678828a466c5c01466c5be8466034cd466034b246540cff46540ce64647e4a14647e488463bbbb1463bbb98462f922b462f921246236813462367f846173d6346173d4a460b121f460b120645fee64d45fee63445f2b9e145f2b9c845e68ce545e68ccc45da5f5145da5f3645ce312b45ce311245c2026f45c2025645b5d31f45b5d30645a9a33d45a9a324459d72c1459d72a8 else 0x4b97a2874b97a26e4b8bb9834b8bb96a4b7fcff14b7fcfd84b73e5d14b73e5b84b67fb214b67fb084b5c0fe74b5c0fce4b50241f4b5024064b4437c54b4437ac4b384adf4b384ac64b2c5d6d4b2c5d524b206f674b206f4e4b1480d74b1480be4b0891b54b08919c4afca2074afca1ec4af0b1c94af0b1b04ae4c0ff4ae4c0e64ad8cfa34ad8cf8a4accddbb4accdda24ac0eb434ac0eb2a4ab4f83f4ab4f8264aa904a94aa904904a9d10874a9d106e4a911bd34a911bba4a8526914a8526784a7930c14a7930a64a6d3a5f4a6d3a464a6143714a6143584a554bf34a554bda4a4953e74a4953ce4a3d5b4b4a3d5b324a31621f4a3162064a2568634a25684a4a196e1b4a196e004a0d733d4a0d73244a0177d54a0177bc49f57bdd49f57bc449e97f5349e97f3a49dd823b49dd822049d1849149d1847849c5865949c5864049b9878f49b9877649ad883949ad881e49a1884f49a18836499587d7499587be498986cf498986b6497d8537497d851e4971830f497182f6496580554965803c49597d0d49597cf4494d7937494d791c494174cd494174b449356fcf49356fb649296a4749296a2e491d642b491d641249115d8149115d66490556434905562a48f94e7748f94e5e48ed461948ed460048e13d2b48e13d1248d533ab48d5339248c9299948c9298048bd1ef948bd1ee048b113c548b113ac48a5080348a507e8) else (if g < 23 then 0x4e8d6bfd4e8d6be44e81a6074e81a5ee4e75df874e75df6e4e6a187b4e6a18624e5e50e54e5e50cc4e5288c54e5288ac4e46c0194e46c0004e3af6e14e3af6c84e2f2d214e2f2d084e2362d34e2362ba4e1797fb4e1797e24e0bcc994e0bcc7e4e0000ab4e0000924df434314df434184de8672d4de867144ddc999f4ddc99864dd0cb834dd0cb6a4dc4fcdd4dc4fcc44db92daf4db92d964dad5def4dad5dd64da18da54da18d8c4d95bcd14d95bcb84d89eb714d89eb584d7e19874d7e196e4d72470d4d7246f44d6674094d6673f04d5aa07d4d5aa0644d4ecc634d4ecc4a4d42f7bb4d42f7a24d3722874d37226e4d2b4cc94d2b4cb04d1f767f4d1f76664d139fa54d139f8c4d07c8414d07c8284cfbf0534cfbf03a4cf017d74cf017be4ce43ed14ce43eb84cd8653d4cd865244ccc8b194ccc8b004cc0b06d4cc0b0544cb4d5314cb4d5184ca8f96d4ca8f9544c9d1d194c9d1d004c9140394c9140204c8562cb4c8562b24c7984d14c7984b84c6da64d4c6da6344c61c7394c61c7204c55e7994c55e7804c4a076b4c4a07524c3e26b14c3e26984c3245694c3245504c2663954c26637c4c1a81334c1a811a4c0e9e434c0e9e2a4c02bac54c02baac4bf6d6bd4bf6d6a44beaf2274beaf20e4bdf0d034bdf0ce84bd327514bd327384bc741114bc740f84bbb5a454bbb5a2c4baf72e74baf72ce4ba38afd4ba38ae4 else 0x517a8bef517a8bd6516ee839516ee820516343ff516343e651579f3d51579f24514bf9f1514bf9d85140541f514054065134adc75134adae512906e3512906ca511d5f79511d5f605111b78b5111b77251060f0f51060ef650fa660f50fa65f650eebc8550eebc6c50e3127750e3125e50d767dd50d767c450cbbcbb50cbbca250c0110f50c010f650b464e150b464c850a8b82350a8b80a509d0ae3509d0aca50915d1950915d005085aec75085aeae5079ffeb5079ffd2506e5087506e506e5062a09b5062a0825056f0235056f00a504b3f25504b3f0c503f8d9f503f8d865033db915033db78502828f9502828e0501c75d7501c75be5010c22d5010c21450050dfb50050de24ff9593f4ff959264feda3fb4feda3e04fe1ee2b4fe1ee104fd637d34fd637ba4fca80f54fca80da4fbec9874fbec96e4fb311974fb3117c4fa7591b4fa759024f9ba0154f9b9ffa4f8fe6854f8fe66c4f842c6f4f842c564f7871cd4f7871b44f6cb6a14f6cb6884f60faeb4f60fad24f553eab4f553e924f4981df4f4981c64f3dc48d4f3dc4744f3206b34f32069a4f26484b4f2648324f1a895b4f1a89424f0ec9e34f0ec9c84f0309df4f0309c44ef7494d4ef749344eeb88334eeb881a4edfc6934edfc67a4ed404654ed4044c4ec841b14ec841964ebc7e6d4ebc7e544eb0baa14eb0ba884ea4f6494ea4f6304e9931694e993150))) else (if g < 28 then (if g < 26 then (if g < 25 then 0x545f347f545f34665453b2475453b22e54482f8d54482f74543cac4b543cac32543128875431286e5425a43f5425a426541a1f6f541a1f56540e9a1d540e9a04540314475403142c53f78deb53f78dd253ec070953ec06f053e07fa553e07f8a53d4f7bb53d4f7a253c96f4b53c96f3253bde65553bde63c53b25cdb53b25cc253a6d2dd53a6d2c4539b4859539b4840538fbd53538fbd3a538431c3538431aa5378a5ad5378a594536d1915536d18fc53618bf553618bdc5355fe535355fe3a534a702b534a7012533ee17b533ee162533352455333522c5327c28b5327c272531c324d531c32325310a1855310a16c5305103b5305102252f97e6952f97e4e52edec1152edebf852e2593352e2591a52d6c5cf52d6c5b652cb31e752cb31ce52bf9d7952bf9d6052b4088552b4086c52a8730752a872ee529cdd05529cdcec5291467d529146645285af715285af58527a17df527a17c4526e7fc1526e7fa85262e71d5262e70452574df552574ddc524bb449524bb43052401a13524019fa52347f5752347f3e5228e4175228e3fc521d484d521d48345211abfd5211abe452060f2552060f0a51fa71c951fa71b051eed3e351eed3ca51e3357951e3356051d7968551d7966c51cbf70b51cbf6f251c0570d51c056f251b4b68351b4b66a51a9157351a9155a519d73df519d73c45191d1bf5191d1a651862f1d51862f04 else 0x573b9619573b9600573034a1573034885724d2a55724d28c5719702d57197014570e0d31570e0d165702a9b35702a99a56f745af56f7459656ebe12f56ebe11656e07c2d56e07c1456d516a556d5168a56c9b09d56c9b08456be4a1356be49fa56b2e30956b2e2f056a77b7756a77b5e569c1369569c13505690aad75690aabe568541c5568541aa5679d82d5679d814566e6e13566e6dfa56630379566303605657985d56579844564c2cbd564c2ca45640c09b5640c082563553f7563553de5629e6cd5629e6b4561e7925561e790c56130af956130ade56079c4956079c3055fc2d1955fc2d0055f0bd6355f0bd4a55e54d2b55e54d1255d9dc6f55d9dc5655ce6b3355ce6b1a55c2f97555c2f95c55b7873155b7871855ac146b55ac145255a0a12155a0a10855952d5555952d3c5589b9055589b8ec557e442f557e44165572cedd5572cec2556758ff556758e6555be2a3555be28a55506bc355506baa5544f4615544f44855397c7b55397c62552e040d552e03f455228b2155228b08551711b155171198550b97b9550b97a055001d4355001d2a54f4a24354f4a22a54e926c154e926a854ddaabf54ddaaa454d22e3354d22e1a54c6b12b54c6b11254bb339754bb337c54afb58354afb56a54a436e954a436d05498b7cd5498b7b4548d382d548d38145481b8075481b7ee5476375d54763744546ab62f546ab616) else (if g < 27 then 0x5a0fdf995a0fdf7e5a049e295a049e1059f95c3759f95c1e59ee19c959ee19b059e2d6d959e2d6c059d7936d59d7935459cc4f7f59cc4f6659c10b1359c10afa59b5c62b59b5c61259aa80c159aa80a8599f3ad9599f3ac05993f4735993f45a5988ad8d5988ad74597d6627597d660e59721e4559721e2c5966d5df5966d5c6595b8cfb595b8ce259504399595043805944f9b55944f99c5939af555939af3c592e6475592e645a59231915592318fc5917cd335917cd1a590c80d3590c80ba590133f5590133dc58f5e69558f5e67c58ea98b558ea989c58df4a5958df4a3e58d3fb7b58d3fb6258c8ac1b58c8ac0258bd5c3b58bd5c2258b20bdd58b20bc458a6bb0158a6bae8589b69a1589b6988589017c3589017aa5884c5675884c54e587972875879726e586e1f25586e1f0c5862cb455862cb2c585776e7585776ce584c2207584c21ee5840cca75840cc8e583576c5583576ac582a2065582a204c581ec97f581ec9665813721d5813720458081a3b58081a2257fcc1d757fcc1be57f168f157f168d857e60f8b57e60f7257dab5a557dab58c57cf5b3d57cf5b2457c4005357c4003a57b8a4ed57b8a4d457ad490357ad48ea57a1ec9757a1ec7e57968fab57968f92578b323d578b3224577fd44f577fd436577475dd577475c4576916eb576916d2575db779575db760575257855752576c5746f7135746f6f8 else 0x5cdc3e4b5cdc3e325cd11c2d5cd11c145cc5f9935cc5f97a5cbad67f5cbad6665cafb2ed5cafb2d45ca48edf5ca48ec65c996a535c996a3a5c8e454d5c8e45345c831fc95c831fb05c77f9cb5c77f9b25c6cd3515c6cd3385c61ac575c61ac3e5c5684e55c5684cc5c4b5cf55c4b5cdc5c4034875c40346e5c350b9f5c350b865c29e2355c29e21c5c1eb8535c1eb83a5c138df55c138ddc5c0863195c0863005bfd37c15bfd37a85bf20bed5bf20bd25be6df995be6df805bdbb2cb5bdbb2b25bd0857f5bd085665bc557b55bc5579a5bba296f5bba29565baefaad5baefa945ba3cb6d5ba3cb545b989baf5b989b965b8d6b735b8d6b5a5b823abd5b823aa45b7709875b77096e5b6bd7d75b6bd7be5b60a5a75b60a58e5b5572f95b5572e05b4a3fcf5b4a3fb65b3f0c275b3f0c0e5b33d8015b33d7e85b28a35f5b28a3465b1d6e3d5b1d6e245b1238a15b1238885b0702835b07026a5afbcbe95afbcbd05af094d35af094ba5ae55d3f5ae55d265ada252b5ada25105aceec9d5aceec845ac3b38d5ac3b3745ab879ff5ab879e65aad3ff55aad3fdc5aa2056d5aa205545a96ca655a96ca4a5a8b8ee15a8b8ec85a8052df5a8052c65a75165b5a7516425a69d95d5a69d9445a5e9bdf5a5e9bc65a535de55a535dca5a481f695a481f505a3ce06f5a3ce0565a31a0fb5a31a0e25a2661015a2660e65a1b208b5a1b2072)) else (if g < 30 then (if g < 29 then 0x5fa0de035fa0ddea5f95da8f5f95da765f8ad6a15f8ad6885f7fd2355f7fd21c5f74cd515f74cd385f69c7f35f69c7da5f5ec2215f5ec2085f53bbcf5f53bbb65f48b5095f48b4f05f3dadc35f3dadaa5f32a6095f32a5f05f279dd35f279dba5f1c95255f1c950c5f118bfb5f118be25f0682595f0682405efb783d5efb78245ef06da55ef06d8a5ee562955ee5627c5eda57095eda56f05ecf4b075ecf4aee5ec43e895ec43e705eb9318b5eb931725eae24195eae23fe5ea3162b5ea316125e9807c55e9807ac5e8cf8e55e8cf8ca5e81e9895e81e9705e76d9af5e76d9965e6bc9635e6bc94a5e60b8955e60b87c5e55a7535e55a73a5e4a95935e4a957a5e3f83575e3f833e5e3470a15e3470885e295d735e295d5a5e1e49c95e1e49b05e1335a35e13358a5e0821035e0820ea5dfd0beb5dfd0bd05df1f6515df1f6385de6e0435de6e02a5ddbc9b75ddbc99e5dd0b2b15dd0b2985dc59b315dc59b185dba83315dba83185daf6abb5daf6aa25da451c95da451b05d99385b5d9938425d8e1e755d8e1e5c5d83040f5d8303f65d77e9315d77e9185d6ccdd35d6ccdba5d61b1fd5d61b1e45d5695ad5d5695925d4b78dd5d4b78c45d405b975d405b7e5d353dd15d353db85d2a1f915d2a1f785d1f00d75d1f00be5d13e19f5d13e1845d08c1ed5d08c1d45cfda1bf5cfda1a65cf281135cf280fa5ce75fef5ce75fd4 else 0x625de92d625de914625303b76253039e62481dcd62481db4623d3767623d374e6232508b623250726227693b62276922621c8175621c815c621199356211991c6206b07d6206b06461fbc75161fbc73861f0ddab61f0dd9261e5f39361e5f37a61db08fd61db08e461d01df561d01ddc61c5327361c5325a61ba467b61ba466261af5a0d61af59f461a46d2361a46d0a61997fc761997fae618e91ef618e91d66183a3a56183a38c6178b4df6178b4c6616dc5a5616dc58a6162d5ef6162d5d66157e5c56157e5ac614cf523614cf50861420405614203ec613712736137125a612c2069612c205061212de561212dcc61163aeb61163ad2610b4779610b4760610053916100537860f55f3160f55f1860ea6a5560ea6a3a60df750560df74ea60d47f3960d47f1e60c988f960c988e060be923f60be922660b39b0b60b39af260a8a35f60a8a346609dab3f609dab246092b29f6092b2866087b98d6087b974607cbfff607cbfe66071c5fd6071c5e46066cb7f6066cb66605bd08b605bd0726050d5196050d5006045d9336045d91a603adcd3603adcba602fdffd602fdfe46024e2ab6024e2926019e4e16019e4c8600ee69f600ee6866003e7e16003e7c85ff8e8af5ff8e8965fede9015fede8e85fe2e8db5fe2e8c05fd7e83d5fd7e8245fcce7235fcce70a5fc1e58f5fc1e5765fb6e3855fb6e36c5fabe1035fabe0ea) else (if g < 31 then 0x651388e1651388c86508c0c56508c0ac64fdf83b64fdf82264f32f3d64f32f2464e865c764e865ae64dd9be164dd9bc864d2d18364d2d16864c806af64c8069664bd3b6b64bd3b5264b26fb164b26f9664a7a38164a7a368649cd6dd649cd6c4649209c5649209ac64873c3964873c1e647c6e35647c6e1c64719fc164719fa86466d0d56466d0bc645c0175645c015c6451319f64513186644661536446613a643b9093643b907a6430bf636430bf4a6425edbb6425eda2641b1b9b641b1b8264104909641048f064057601640575e863faa28163faa26863efce9363efce7863e4fa2763e4fa0e63da254b63da253263cf4ff963cf4fe063c47a3163c47a1663b9a3f363b9a3da63aecd3f63aecd2663a3f61763a3f5fe63991e7b63991e62638e4667638e464e63836ddd63836dc4637894df637894c6636dbb69636dbb506362e17f6362e1666358071d63580704634d2c47634d2c2e634250ff634250e66337753f63377522632c9903632c98ea6321bc576321bc3e6316df356316df1c630c019b630c01806301238b6301237262f6450562f644ec62eb660962eb65f062e0869762e0867e62d5a6af62d5a69662cac64f62cac63662bfe57b62bfe56262b5043162b5041862aa227162aa2258629f4039629f401e62945d8762945d6e62897a6362897a4a627e96cb627e96b06273b2b76273b29e6268ce2d6268ce14 else 0x67c1e4e367c1e4ca67b7398b67b7397267ac8dc567ac8dac67a1e18d67a1e172679734df679734c6678c87c3678c87a86781da356781da1c67772c3367772c1a676c7dbf676c7da66761ced96761cec067571f8567571f6c674c6fbd674c6fa46741bf816741bf6867370ed167370eb8672c5db1672c5d966721ac1d6721ac046716fa1b6716fa02670c47a1670c4788670194b76701949e66f6e15b66f6e14266ec2d8b66ec2d7266e1794d66e1793466d6c49766d6c47c66cc0f7166cc0f5866c159d966c159c066b6a3c966b6a3b066abed4f66abed3466a1365d66a1364266967ef766967edc668bc71d668bc70466810ed366810eb866765615667655fc666b9ce5666b9ccc6660e3436660e32a6656292d66562912664b6ea5664b6e8a6640b3a96640b3906635f8376635f81e662b3c55662b3c3c66207ffd66207fe46615c3376615c31e660b05f9660b05e0660048496600483065f58a2565f58a0c65eacb8f65eacb7665e00c8565e00c6c65d54d0765d54cee65ca8d1565ca8cfc65bfccb565bfcc9c65b50bdb65b50bc265aa4a8d65aa4a74659f88cd659f88b26594c69b6594c682658a03f3658a03da657f40d9657f40c065747d4965747d306569b9476569b92e655ef4d1655ef4b665542fe565542fcc65496a8765496a6c653ea4b5653ea49c6533de6d6533de54652917b165291798651e5083651e506a))))) else (if g < 48 then (if g < 40 then (if g < 36 then (if g < 34 then (if g < 33 then 0x6a6923c36a6923aa6a5e94956a5e947c6a5404fd6a5404e46a4974f16a4974d86a3ee4796a3ee45e6a34538f6a3453766a29c2356a29c21a6a1f306b6a1f30526a149e356a149e1c6a0a0b8b6a0a0b7269ff787369ff785a69f4e4e969f4e4d069ea50f369ea50da69dfbc8b69dfbc7269d527b169d5279869ca926b69ca925069bffcb569bffc9c69b5668d69b5667069aacff369aacfda69a038ed69a038d46995a1736995a15a698b098d698b097469807131698071186975d86b6975d852696b3f31696b3f186960a5876960a56e69560b6d69560b54694b70e5694b70ca6940d5e96940d5d069363a7f69363a66692b9ea5692b9e8a692102576921023e6916659b69166582690bc86b690bc85269012acf69012ab668f68cbf68f68ca668ebee3d68ebee2468e14f4d68e14f3468d6afed68d6afd468cc101968cc100068c16fd768c16fbe68b6cf2368b6cf0868ac2dfb68ac2de268a18c6768a18c4e6896ea616896ea48688c47e9688c47ce6881a5016881a4e8687701a76877018e686c5dd9686c5dc06861b99d6861b984685714ef685714d6684c6fcf684c6fb66841ca416841ca286837243d68372424682c7dcb682c7db26821d6e56821d6cc68172f9168172f78680c87c9680c87b06801df8d6801df7467f736e367f736ca67ec8dc567ec8dac67e1e43967e1e42067d73a3967d73a2067cc8fc767cc8fac else 0x6d096ad96d096ac06cfef7476cfef72e6cf483456cf4832c6cea0ed76cea0ebe6cdf99fb6cdf99e26cd524b16cd524966ccaaefb6ccaaee26cc038d56cc038bc6cb5c2456cb5c22c6cab4b456cab4b2c6ca0d3d96ca0d3c06c965bff6c965be66c8be3b56c8be39c6c816b016c816ae86c76f1dd6c76f1c46c6c784b6c6c78326c61fe4d6c61fe346c5783e16c5783c86c4d09076c4d08ee6c428dc16c428da86c3812096c3811f06c2d95e76c2d95ce6c2319556c23193a6c189c556c189c3c6c0e1ee96c0e1ed06c03a10b6c03a0f26bf922c16bf922a66beea4096beea3f06be424e36be424ca6bd9a54d6bd9a5346bcf254b6bcf25326bc4a4db6bc4a4c26bba23fd6bba23e46bafa2af6bafa2946ba520f16ba520d86b9a9ec56b9a9eac6b901c2d6b901c146b8599276b85990e6b7b15b36b7b159a6b7091cf6b7091b66b660d7b6b660d626b5b88bb6b5b88a26b5103896b5103706b467de96b467dd06b3bf7df6b3bf7c66b3171616b3171466b26ea756b26ea5c6b1c631d6b1c63046b11db536b11db3a6b07531b6b0753026afcca756afcca5c6af2415f6af241466ae7b7db6ae7b7c26add2de56add2dcc6ad2a3816ad2a3686ac818af6ac818966abd8d6f6abd8d566ab301bd6ab301a46aa875a16aa875866a9de9116a9de8f86a935c136a935bf86a88cea56a88ce8c6a7e40c96a7e40b06a73b27b6a73b262) else (if g < 35 then 0x6fa2de676fa2de4e6f9885dd6f9885c46f8e2ce56f8e2ccc6f83d3836f83d36a6f7979b76f79799e6f6f1f7d6f6f1f646f64c4db6f64c4c26f5a69cb6f5a69b26f500e536f500e3a6f45b26d6f45b2526f3b561d6f3b56046f30f9616f30f9486f269c396f269c206f1c3ea56f1c3e8a6f11e0a76f11e08e6f07823f6f0782246efd23696efd23506ef2c4276ef2c40e6ee8647b6ee864606ede04636ede044a6ed3a3e16ed3a3c86ec942f16ec942d86ebee1956ebee17c6eb47fcf6eb47fb66eaa1d9b6eaa1d826e9fbaff6e9fbae66e9557f36e9557da6e8af47f6e8af4666e80909d6e8090826e762c4d6e762c346e6bc7956e6bc77a6e61626d6e6162546e56fcd96e56fcc06e4c96dd6e4c96c46e4230716e4230586e37c9996e37c9806e2d62596e2d62406e22faa96e22fa906e18928d6e1892746e0e2a056e0e29ec6e03c10f6e03c0f66df957af6df957966deeede56deeedcc6de483ab6de483926dda19056dda18ec6dcfadf16dcfadd86dc542736dc5425a6dbad6896dbad66e6db06a2d6db06a146da5fd696da5fd506d9b90396d9b90206d91229d6d9122846d86b48f6d86b4766d7c46196d7c46006d71d7356d71d71c6d6767e36d6767ca6d5cf8216d5cf8086d5287f56d5287dc6d48175f6d4817466d3da65b6d3da6406d3334e76d3334cc6d28c3076d28c2ee6d1e50bd6d1e50a46d13de036d13ddea else 0x7235a18b7235a172722b637f722b636672212505722124ec7216e6257216e60c720ca6dd720ca6c47202672b7202671271f8270f71f826f671ede68b71ede67271e3a5a171e3a58671d9644971d9643071cf228b71cf227271c4e06171c4e04871ba9dcf71ba9db671b05ad571b05abc71a6177171a61758719bd39f719bd38671918f6971918f5071874ac771874aae717d05bf717d05a67172c04d7172c03271687a6f71687a56715e3427715e340e7153ed797153ed607149a65d7149a644713f5edd713f5ec4713516ed713516d4712ace95712ace7c712085d5712085bc71163ca971163c90710bf315710bf2fa7101a9197101a90070f75eaf70f75e9670ed13dd70ed13c470e2c8a370e2c88a70d87cfd70d87ce470ce30ed70ce30d470c3e47370c3e45a70b9979170b9977670af4a4370af4a2a70a4fc8b70a4fc72709aae65709aae4c70905fdb70905fc2708610e1708610c8707bc181707bc168707171b77071719e7067218170672168705cd0e1705cd0c870527fd570527fbc70482e6170482e48703ddc81703ddc6870338a3770338a1e702937837029376a701ee465701ee44c701490d9701490c0700a3ce7700a3ccc6fffe8856fffe86c6ff593bd6ff593a46feb3e876feb3e6e6fe0e8e96fe0e8d06fd692dd6fd692c46fcc3c696fcc3c506fc1e5876fc1e56e6fb78e3f6fb78e266fad36896fad366e)) else (if g < 38 then (if g < 37 then 0x74c1d65d74c1d64474b7b24574b7b22c74ad8dc774ad8dae74a368e174a368c87499439b74994382748f1de7748f1dce7484f7cd7484f7b4747ad14f747ad1367470aa677470aa4c7466831974668300745c5b63745c5b4a745233477452332e74480ac374480aa8743de1d9743de1c07433b8857433b86c74298ecf74298eb6741f64ad741f649474153a2374153a0a740b0f33740b0f1a7400e3dd7400e3c473f6b81f73f6b80673ec8bf773ec8bde73e25f6d73e25f5473d8327b73d8326273ce051f73ce050273c3d75773c3d73e73b9a92d73b9a91473af7a9b73af7a8273a54ba173a54b86739b1c3f739b1c247390ec737390ec5a7386bc437386bc2a737c8ba7737c8b8c73725aa573725a8c7368293b73682922735df769735df7507353c5317353c5187349928f73499276733f5f87733f5f6e73352c1773352bfe732af83b732af8227320c3f97320c3de73168f4f73168f34730c5a3d730c5a24730224c3730224aa72f7eedf72f7eec672edb89572edb87c72e381df72e381c672d94acb72d94ab072cf134372cf132a72c4db5572c4db3c72baa30572baa2ec72b06a4572b06a2c72a6312372a6310a729bf793729bf77a7291bd9b7291bd827287833b72878322727d4875727d485c72730d4572730d2c7268d1ad7268d194725e95a9725e95907254594172545928724a1c6d724a1c54723fdf31723fdf18 else 0x77479de977479dd0773d934b773d9330773388417733882677297cd777297cbe771f7105771f70ec771564cf771564b6770b5837770b581e77014b3977014b2076f73dd576f73dbc76ed300d76ed2ff476e321df76e321c676d9134b76d9133276cf045376cf043a76c4f4f576c4f4dc76bae53376bae51876b0d50b76b0d4f276a6c47f76a6c466769cb38d769cb3747692a2357692a21c768890757688905c767e7e53767e7e3876746bcb76746bb2766a58dd766a58c47660458b76604572765631d3765631b8764c1db5764c1d9c76420931764209187637f4477637f42e762ddef7762ddede7623c9437623c92a7619b32b7619b310760f9ca7760f9c8e760585c3760585aa75fb6e7575fb6e5c75f156c375f156aa75e73eaf75e73e9475dd263175dd261875d30d4d75d30d3475c8f40575c8f3ec75beda5575beda3c75b4c03d75b4c02475aaa5c175aaa5a875a08ae375a08aca75966f9b75966f82758c53ed758c53d4758237d9758237c075781b5f75781b46756dfe7d756dfe647563e1377563e11e7559c3877559c36e754fa575754fa55c754586fb754586e2753b681b753b6802753148d5753148bc7527292b75272910751d0915751d08fc7512e89b7512e8827508c7bb7508c7a074fea67374fea65a74f484c574f484ac74ea62b174ea629874e0403774e0401e74d61d5774d61d3e74cbfa0b74cbf9f2) else (if g < 39 then 0x79c7185379c7183a79bd26a779bd268e79b3349979b3348079a9422b79a94210799f4f55799f4f3c79955c1f79955c06798b6883798b686a798174877981746e797780277977800e796d8b65796d8b4c7963963f796396267959a0b77959a09e794faacb794faab27945b4797945b460793bbdc9793bbdb07931c6b17931c6987927cf397927cf20791dd75d791dd7427913df1d7913df047909e6797909e65e78ffed7378ffed5a78f5f40978f5f3f078ebfa3978ebfa2078e2000778e1ffee78d8057578d8055878ce0a7f78ce0a6678c40f2178c40f0878ba136378ba134878b0173b78b0172078a61ab378a61a9a789c1dc9789c1db07892207b78922062788822c9788822b0787e24b1787e24987874263978742620786a2759786a274078602817786027fe7856287378562858784c2867784c284e784227fb784227e27838272978382710782e25ef782e25d6782424577824243e781a2257781a223e78101ff778101fde78061d2f78061d1677fc1a0577fc19ec77f2167577f2165c77e8128377e8126a77de0e2b77de0e1277d4096d77d4095477ca044b77ca043277bffec977bffeb077b5f8dd77b5f8c477abf29177abf27877a1ebdd77a1ebc47797e4c97797e4b0778ddd4b778ddd327783d5697783d5507779cd277779cd0e776fc47f776fc4667765bb6f7765bb56775bb1fd775bb1e47751a8257751a80c else 0x7c4064c57c4064aa7c368b957c368b7c7c2cb2037c2cb1ea7c22d8117c22d7f87c18fdc17c18fda87c0f230d7c0f22f47c0547f77c0547de7bfb6c857bfb6c6c7bf190ab7bf190927be7b4757be7b45a7bddd7db7bddd7c07bd3fae57bd3faca7bca1d897bca1d6e7bc03fc97bc03fb07bb661ab7bb661927bac832b7bac83127ba2a44b7ba2a4327b98c5077b98c4ec7b8ee5637b8ee54a7b85055d7b8505427b7b24f57b7b24dc7b71442b7b7144127b6763037b6762ea7b5d81797b5d815e7b539f8d7b539f727b49bd3d7b49bd247b3fda897b3fda707b35f7797b35f7607b2c14037b2c13ea7b22302f7b2230167b184bf57b184bdc7b0e675b7b0e67427b0482617b0482487afa9d017afa9ce87af0b7437af0b7287ae6d1217ae6d1087adcea9f7adcea847ad303b77ad3039e7ac91c717ac91c587abf34c77abf34ae7ab54cb97ab54ca07aab644d7aab64347aa17b7d7aa17b647a9792497a9792307a8da8b37a8da89a7a83bebf7a83bea27a79d4657a79d44c7a6fe9a97a6fe9907a65fe8d7a65fe747a5c130b7a5c12f27a5227277a52270c7a483ae37a483aca7a3e4e3b7a3e4e227a3461317a3461187a2a73c37a2a73aa7a2085f37a2085da7a1697c77a1697ae7a0ca92d7a0ca9147a02ba377a02ba1e79f8cadd79f8cac479eedb2179eedb0879e4eb0379e4eaea79dafa8179dafa6879d1099779d1097e))) else (if g < 44 then (if g < 42 then (if g < 41 then 0x7eb3a1857eb3a16c7ea9e05b7ea9e0427ea01ed17ea01eb67e965ce77e965cce7e8c9a9f7e8c9a847e82d7f57e82d7dc7e7914f17e7914d67e6f518b7e6f51727e658dc57e658dac7e5bc99f7e5bc9867e52051f7e5205067e4840377e48401e7e3e7af77e3e7ade7e34b5517e34b5387e2aef4f7e2aef367e2128ef7e2128d67e17622f7e1762167e0d9b0d7e0d9af47e03d38d7e03d3747dfa0bad7dfa0b947df0436b7df043527de67acb7de67ab27ddcb1d17ddcb1b67dd2e86f7dd2e8567dc91eaf7dc91e967dbf54937dbf547a7db58a137db589fa7dabbf337dabbf1a7da1f3f57da1f3da7d9828577d98283e7d8e5c5b7d8e5c427d848ffb7d848fe27d7ac33f7d7ac3267d70f61d7d70f6047d6728a17d6728867d5d5ac57d5d5aac7d538c857d538c6c7d49bde57d49bdcc7d3feee77d3feece7d361f877d361f6c7d2c4fc77d2c4fae7d227fa77d227f8e7d18af297d18af107d0ede4b7d0ede327d050d077d050cee7cfb3b657cfb3b4c7cf169657cf1694c7ce797017ce796e87cddc4437cddc42a7cd3f11d7cd3f1047cca1d997cca1d807cc049b77cc0499e7cb675717cb675587caca0cd7caca0b47ca2cbc97ca2cbb07c98f65f7c98f6467c8f20997c8f207e7c854a737c854a587c7b73e97c7b73d07c719cff7c719ce67c67c5b57c67c59c7c5dee077c5dedee7c5415fb7c5415e27c4a3d917c4a3d76 else 0x8120ec038120ebea811742678117424e810d9871810d98568103ee1b8103ee0280fa436b80fa435080f0985780f0983e80e6ece980e6ecd080dd411d80dd410480d394f780d394de80c9e86f80c9e85680c03b8d80c03b7480b68e4980b68e3080ace0ab80ace09280a332ad80a33294809984538099843a808fd59b808fd582808626858086266c807c770f807c76f68072c7418072c7268069170f806916f6805f6681805f66688055b5978055b57e804c044d804c0432804252a58042528c8038a0a18038a088802eee3f802eee2680253b7d80253b64801b885d801b88428011d4e18011d4c880082107800820ec7ffe6ccb7ffe6cb27ff4b8337ff4b8187feb033b7feb03227fe14de97fe14dd07fd798357fd7981c7fcde2277fcde20c7fc42bb57fc42b9c7fba74e77fba74ce7fb0bdbb7fb0bda27fa706337fa7061a7f9d4e4b7f9d4e307f9395ff7f9395e67f89dd5b7f89dd427f8024597f8024407f766af97f766ade7f6cb1357f6cb11a7f62f7157f62f6fc7f593c977f593c7e7f4f81b97f4f81a07f45c67b7f45c6627f3c0ae37f3c0aca7f324ee97f324ed07f2892937f2892787f1ed5d97f1ed5c07f1518c57f1518ac7f0b5b4d7f0b5b347f019d7d7f019d647ef7df497ef7df307eee20b77eee209e7ee461c77ee461ac7edaa2797edaa2607ed0e2cb7ed0e2b27ec722bd7ec722a47ebd624f7ebd6236) else (if g < 43 then 0x838860d3838860ba837ece57837ece3e83753b8183753b68836ba84f836ba836836214c1836214a8835880d7835880be834eec93834eec7a834557ef834557d6833bc2f5833bc2dc83322d9b83322d82832897e7832897ce831f01d5831f01ba83156b6983156b50830bd49f830bd48683023d7b83023d6282f8a5fb82f8a5e282ef0e2182ef0e0682e575e582e575cc82dbdd4f82dbdd3682d2446182d2444882c8ab1382c8aafa82bf116982bf115082b5776382b5774a82abdd0382abdcea82a2424582a2422a8298a72b8298a712828f0bb5828f0b9c82856fe582856fcc827bd3b3827bd39a8272372b8272371082689a4582689a2a825efcfd825efce482555f5f82555f46824bc161824bc14882422307824222ee823884558238843c822ee53f822ee526822545cf822545b6821ba607821ba5ee821205dd821205c4820865598208654081fec47781fec45e81f5233781f5231e81eb819d81eb818281e1dfa581e1df8c81d83d4f81d83d3681ce9aa181ce9a8681c4f79181c4f77881bb542781bb540e81b1b05f81b1b04681a80c3981a80c20819e67b5819e679c8194c2d78194c2be818b1d9b818b1d8281817801818177e88177d2098177d1f0816e2bb7816e2b9e81648509816484ee815addfb815adde2815136918151367881478ec981478eae813de6a3813de68a81343e1f81343e04812a953f812a9526 else 0x85ea1bc385ea1baa85e09ffb85e09fe285d723d585d723bc85cda75b85cda74285c42a8585c42a6a85baad5385baad3885b12fc385b12faa85a7b1e385a7b1c8859e339f859e33868594b5098594b4f0858b3615858b35fc8581b6c78581b6ae8578371f85783706856eb71d856eb704856536bd856536a4855bb60b855bb5f0855234f5855234dc8548b38b8548b372853f31c7853f31ae8535afa78535af8c852c2d2b852c2d128522aa578522aa3e851927298519270e850fa39d850fa38485061fb585061f9c84fc9b7984fc9b6084f316dd84f316c484e991e984e991ce84e00c9b84e00c8284d686ed84d686d484cd00eb84cd00d084c37a8b84c37a7284b9f3d184b9f3b684b06cbb84b06ca284a6e54d84a6e534849d5d83849d5d6a8493d55d8493d544848a4ce1848a4cc68480c4018480c3e884773acd84773ab4846db13f846db1268464275184642738845a9d09845a9cf084511269845112508447876f84478756843dfc13843dfbf88434706184347048842ae455842ae43c842157eb842157d28417cb278417cb0e840e3e07840e3dee8404b08b8404b07283fb22b583fb229c83f1948383f1946a83e805f783e805dc83de770f83de76f683d4e7cb83d4e7b283cb582d83cb581483c1c83583c1c81a83b837df83b837c683aea72d83aea71483a5161f83a51604839b84b7839b849e8391f2f38391f2da)) else (if g < 46 then (if g < 45 then 0x884637db884637c0883cd257883cd23e88336c7b88336c62882a064b882a063288209fbf88209fa4881738db881738c2880dd1a1880dd18888046a09880469f087fb021d87fb020287f199d987f199c087e8313987e8311e87dec84787dec82c87d55ef587d55edc87cbf54f87cbf53687c28b4f87c28b3687b920f587b920dc87afb64387afb62a87a64b3b87a64b20879cdfd7879cdfbe8793741f87937406878a0807878a07ee87809b9b87809b8287772ed787772ebe876dc1b7876dc19e8764543f87645426875ae66f875ae656875178478751782e874809c1874809a8873e9ae7873e9ace87352bb787352b9c872bbc27872bbc0e87224c3f87224c268718dc018718dbe6870f6b67870f6b4e8705fa758705fa5c86fc892d86fc891486f3178786f3176e86e9a58b86e9a57286e0333386e0331a86d6c08386d6c06a86cd4d7d86cd4d6286c3da1986c3d9fe86ba665f86ba664686b0f24b86b0f23286a77dd986a77dc0869e0915869e08fc869493f1869493d8868b1e79868b1e608681a8a18681a888867832738678325a866ebbef866ebbd48665450f866544f6865bcdd3865bcdba86525641865256268648de538648de3a863f6609863f65f08635ed6b8635ed52862c746f862c74568622fb1d8622fb028619816d86198154861007658610074a86068d0386068cea85fd124b85fd123285f3973185f39718 else 0x8a9ccf5d8a9ccf448a937fbb8a937fa28a8a2fc38a8a2fa88a80df738a80df5a8a778ecb8a778eb28a6e3dcd8a6e3db48a64ec798a64ec5e8a5b9acd8a5b9ab48a5248c98a5248ae8a48f6718a48f6588a3fa3c18a3fa3a88a3650b98a3650a08a2cfd5d8a2cfd448a23a9a98a23a98e8a1a559d8a1a55848a1101398a1101208a07ac7f8a07ac6689fe576f89fe575689f5020789f501ee89ebac4989ebac2e89e2563389e2561a89d8ffc389d8ffaa89cfa8ff89cfa8e689c651e589c651cc89bcfa6f89bcfa5689b3a2a789b3a28c89aa4a8389aa4a6a89a0f20b89a0f1f28997993989979920898e4013898e3ffa8984e6958984e67c897b8cbf897b8ca6897232938972327a8968d80b8968d7f0895f7d2f895f7d16895621f9895621e0894cc66d894cc65489436a8789436a6e893a0e4b893a0e328930b1b98930b1a0892754cf892754b6891df78d891df774891499f3891499d8890b3c03890b3bea8901ddb58901dd9c88f87f1788f87efe88ef201d88ef200288e5c0cf88e5c0b688dc612588dc610c88d3012388d3010a88c9a0cd88c9a0b488c0401b88c0400288b6df1388b6defa88ad7db588ad7d9c88a41bfb88a41be2889ab9eb889ab9d288915781889157688887f4bf8887f4a6887e91a9887e919088752e3788752e1e886bca6f886bca568862664f88626636885901d5885901bc884f9d05884f9cea) else (if g < 47 then 0x8cedfbe18cedfbc88ce4c1b98ce4c1a08cdb873b8cdb87228cd24c698cd24c508cc911418cc911288cbfd5c78cbfd5ae8cb699f38cb699da8cad5dcd8cad5db48ca4214f8ca421368c9ae47f8c9ae4668c91a7538c91a73a8c8869db8c8869c28c7f2c058c7f2bec8c75ede18c75edc88c6caf638c6caf4a8c6370918c6370768c5a31698c5a31508c50f1e98c50f1d08c47b2178c47b1fe8c3e71f18c3e71d88c35316f8c3531568c2bf09f8c2bf0848c22af738c22af5a8c196df58c196ddc8c102c1f8c102c068c06e9f58c06e9dc8bfda7778bfda75e8bf464a18bf464888beb21758beb215a8be1ddf18be1ddd88bd89a1d8bd89a048bcf55f18bcf55d88bc6116d8bc611548bbccc918bbccc788bb387658bb3874c8baa41df8baa41c68ba0fc078ba0fbee8b97b5d58b97b5bc8b8e6f4f8b8e6f368b8528718b8528568b7be13f8b7be1268b7299b58b72999c8b6951d78b6951be8b60099f8b6009848b56c1158b56c0fc8b4d78338b4d781a8b442efd8b442ee48b3ae56d8b3ae5548b319b8b8b319b728b28514f8b2851348b1f06c18b1f06a88b15bbd78b15bbbc8b0c709b8b0c70828b0325058b0324ec8af9d9198af9d9008af08cd98af08cc08ae740438ae7402a8addf3578addf33e8ad4a6138ad4a5f88acb58798acb585e8ac20a858ac20a6c8ab8bc3f8ab8bc268aaf6d9b8aaf6d828aa61eab8aa61e92 else 0x8f39d64b8f39d6328f30b1398f30b11e8f278bd78f278bbc8f1e661d8f1e66048f1540158f153ffc8f0c19b38f0c199a8f02f3038f02f2e88ef9cbfb8ef9cbe28ef0a4a18ef0a4888ee77cf58ee77cdc8ede54f38ede54da8ed52c9d8ed52c828ecc03f58ecc03dc8ec2daf98ec2dae08eb9b1a98eb9b1908eb088038eb087e88ea75e098ea75df08e9e33c18e9e33a68e95091b8e9509028e8bde298e8bde108e82b2df8e82b2c68e7987438e79872a8e705b518e705b388e672f0f8e672ef68e5e02758e5e025a8e54d5858e54d56a8e4ba8458e4ba82c8e427aad8e427a948e394cc38e394caa8e301e878e301e6e8e26eff38e26efd88e1dc10b8e1dc0f08e1491d38e1491b88e0b62418e0b62288e02325d8e0232448df902258df9020c8defd1978defd17e8de6a0b78de6a09c8ddd6f7f8ddd6f668dd43df38dd43dda8dcb0c158dcb0bfc8dc1d9e38dc1d9ca8db8a7598db8a7408daf747b8daf74628da6414f8da641348d9d0dc98d9d0dae8d93d9eb8d93d9d28d8aa5bd8d8aa5a48d8171378d81711e8d783c618d783c488d6f07318d6f07188d65d1ad8d65d1948d5c9bd78d5c9bbe8d5365ab8d5365928d4a2f2b8d4a2f128d40f8538d40f83a8d37c1298d37c1108d2e89ad8d2e89948d2551d58d2551bc8d1c19ab8d1c19928d12e12f8d12e1148d09a8598d09a8408d006f318d006f188cf735b38cf7359a)))) else (if g < 56 then (if g < 52 then (if g < 50 then (if g < 49 then 0x918076cb918076b2917766759177665c916e55cb916e55b2916544cf916544b6915c3383915c336a915321e1915321c8914a0ff1914a0fd89140fdaf9140fd949137eb159137eafa912ed82b912ed8109125c4ef9125c4d6911cb165911cb14c91139d8191139d68910a8951910a8938910174cf910174b690f85ff790f85fdc90ef4acd90ef4ab090e6354d90e6353490dd1f7f90dd1f6690d4095f90d4094690caf2e990caf2d090c1dc2590c1dc0c90b8c50d90b8c4f490afad9f90afad8690a695e390a695c6909d7dd1909d7db69094656d90946554908b4cb7908b4c9e908233a99082339090791a4d90791a349070009f907000849066e69d9066e684905dcc49905dcc309054b1a39054b184904b96a5904b968c90427b5b90427b4090395fbb90395fa2903043c9903043b09027278190272768901e0ae5901e0acc9014edfb9014ede2900bd0bd900bd0a49002b32b9002b30e8ff995458ff9952a8ff0770d8ff076f28fe758818fe758688fde39a18fde39868fd51a718fd51a588fcbfae78fcbface8fc2db0f8fc2daf68fb9bae38fb9bac88fb09a658fb09a4c8fa779918fa779788f9e586b8f9e58528f9536f38f9536da8f8c15258f8c150c8f82f3058f82f2ec8f79d0958f79d07a8f70adcd8f70adb28f678aad8f678a948f5e67438f5e672a8f5543818f5543688f4c1f6d8f4c1f548f42fb058f42faec else 0x93c1f4fb93c1f4e293b8f90193b8f8e693affcb393affc9a93a7001993a6fffe939e0329939e0310939505ed939505d4938c0859938c084093830a7993830a60937a0c4d937a0c3493710dc793710dae93680ef593680edc935f0fd1935f0fb89356105f93561046934d1099934d107e934410859344106a933b101d933b100293320f6193320f4693290e5993290e3e93200cfd93200ce493170b5393170b3a930e0957930e093c93050705930506ec92fc046592fc044c92f3017792f3015e92e9fe3592e9fe1c92e0faa392e0fa8a92d7f6bf92d7f6a692cef28992cef27092c5ee0392c5edea92bce92b92bce91092b3e40192b3e3e892aade8992aade7092a1d8b992a1d89e9298d29d9298d282928fcc2d928fcc149286c56d9286c554927dbe59927dbe409274b6f99274b6de926baf41926baf269262a73b9262a72092599ee592599ec8925096399250962092478d3d92478d24923e83f1923e83d892357a5392357a3a922c7061922c70489223662192236608921a5b89921a5b70921150a59211508c920845719208455891ff39e591ff39cc91f62e0b91f62df291ed21dd91ed21c491e4156191e4154691db088f91db087691d1fb6991d1fb5091c8edf591c8eddc91bfe02f91bfe01691b6d21591b6d1fc91adc3ab91adc39291a4b4ef91a4b4d6919ba5e1919ba5c89192968191929668918986cd918986b4) else (if g < 51 then 0x95fe67cd95fe67b495f57fd595f57fbc95ec978b95ec977295e3aeef95e3aed695dac60995dac5f095d1dcd395d1dcba95c8f34b95c8f33295c0097595c0095c95b71f4f95b71f3695ae34db95ae34c295a54a1395a549fa959c5efb959c5ee29593739995937380958a87e9958a87d095819be595819bcc9578af939578af78956fc2f1956fc2d69566d5fd9566d5e4955de8bb955de8a29554fb2b9554fb12954c0d47954c0d2e95431f1795431efe953a3095953a307c953141cb953141b2952852a59528528c951f6337951f631e951673759516735a950d8365950d834c95049305950492ec94fba25594fba23c94f2b15594f2b13c94e9c00794e9bfec94e0ce6594e0ce4c94d7dc7b94d7dc5e94ceea3994ceea1e94c5f7a994c5f78e94bd04c794bd04ae94b4119b94b4118294ab1e1b94ab1e0094a22a4b94a22a32949936279499360e949041b79490419e94874cf994874cde947e57e5947e57cc947562839475626a946c6cd3946c6cba946376d3946376ba945a807f945a8064945189df945189c6944892eb944892d2943f9bad943f9b929436a4179436a3fc942dac31942dac189424b3fd9424b3e4941bbb77941bbb5c9412c2a59412c28c9409c97d9409c9649400d0079400cfee93f7d63f93f7d62693eedc2993eedc1093e5e1bf93e5e1a693dce70b93dce6f293d3ebff93d3ebe693caf0a393caf08a else 0x9835e5ab9835e590982d1159982d114098243cb798243c9c981b67c7981b67ae9812928d981292729809bd059809bcec9800e72b9800e71297f8110597f810ec97ef3a9597ef3a7c97e663d397e663ba97dd8cbf97dd8ca697d4b56597d4b54a97cbddb797cbdd9c97c305bb97c305a297ba2d7197ba2d5897b154db97b154c297a87bf797a87bdc979fa2c1979fa2a89796c93f9796c926978def71978def58978515539785153a977c3ae7977c3ace9773602b97736010976a851f976a85069761a9c79761a9ae9758ce1f9758ce06974ff22d974ff212974715e7974715cc973e3957973e393e97355c7597355c5c972c7f47972c7f2e9723a1c99723a1b0971ac3ff971ac3e69711e5e19711e5c89709077997090760970028c1970028a896f749bb96f749a296ee6a6596ee6a4a96e58abd96e58aa496dcaacb96dcaab296d3ca8b96d3ca7296cae9f796cae9dc96c2091996c208fc96b927e996b927d096b0466d96b0465496a7649f96a76486969e8285969e826c9695a01b9695a000968cbd61968cbd489683da599683da40967af701967af6e89672135b9672134096692f6596692f4c96604b2396604b089657668d96576674964e81ad964e819296459c7d96459c64963cb6f9963cb6e09633d12b9633d112962aeb0f962aeaf6962204a39622048896191de596191dcc961036d7961036bc96074f7996074f60)) else (if g < 54 then (if g < 53 then 0x9a68844b9a6884329a5fc34d9a5fc3349a5702039a5701e89a4e40699a4e40509a457e819a457e689a3cbc519a3cbc389a33f9d19a33f9b89a2b37079a2b36ee9a2273ed9a2273d49a19b08b9a19b0709a10ecd99a10ecc09a0828dd9a0828c299ff649399ff647a99f69ff999f69fe099eddb1399eddaf899e515df99e515c699dc506599dc504c99d38a9799d38a7c99cac47f99cac46699c1fe1b99c1fdfe99b9376799b9374e99b0706999b0705099a7a91b99a7a902999ee181999ee168999619979996197e998d5165998d514c998488e3998488c8997bc015997bbffc9972f6fb9972f6e0996a2d91996a2d78996163dd996163c2995899d9995899c0994fcf89994fcf70994704eb994704d0993e39fd993e39e499356ec599356eac992ca341992ca3289923d7719923d758991b0b4f991b0b3699123ee199123ec8990972259909720c9900a51d9900a50498f7d7c998f7d7b098ef0a2598ef0a0c98e63c3198e63c1698dd6df398dd6dda98d49f6998d49f4e98cbd08f98cbd07698c3016998c3015098ba31ef98ba31d698b1622f98b1621698a8921d98a89204989fc1bf989fc1a69896f1139896f0fa988e201f988e200698854ed598854ebc987c7d43987c7d2a9873ab5f9873ab46986ad92f986ad914986206af98620694985933e3985933ca985060c7985060ac98478d6198478d48983eb9ab983eb992 else 0x9c9658f99c9658e09c8daaf59c8daadc9c84fcad9c84fc949c7c4e159c7c4dfa9c739f339c739f189c6af0039c6aefea9c62408b9c6240709c5990c79c5990ae9c50e0b79c50e09e9c48305b9c4830429c3f7fb39c3f7f9a9c36cec39c36ceaa9c2e1d859c2e1d6a9c256bf99c256be09c1cba259c1cba0c9c1408019c1407e89c0b55999c0b55809c02a2e19c02a2c89bf9efdb9bf9efc29bf13c8b9bf13c729be888f39be888d89bdfd5099bdfd4f09bd720d59bd720bc9bce6c5b9bce6c429bc5b7919bc5b7789bbd02799bbd02609bb44d179bb44cfe9bab976b9bab97529ba2e16d9ba2e1549b9a2b2b9b9a2b109b9174999b9174809b88bdbb9b88bd9e9b8006919b8006789b774f1f9b774f069b6e975b9b6e97429b65df4d9b65df349b5d26f79b5d26de9b546e519b546e389b4bb55f9b4bb5469b42fc239b42fc0a9b3a42999b3a427c9b3188c39b3188aa9b28ce9f9b28ce849b2014339b20141a9b1759779b17595e9b0e9e759b0e9e5a9b05e31d9b05e3049afd27839afd27669af46b959af46b7a9aebaf5d9aebaf429ae2f2d59ae2f2bc9ada36099ada35f09ad178eb9ad178d29ac8bb819ac8bb689abffdcb9abffdb29ab73fcb9ab73fb29aae817f9aae81669aa5c2e59aa5c2cc9a9d03f79a9d03de9a9444c79a9444ae9a8b85479a8b852e9a82c57b9a82c5629a7a05639a7a054a9a7144fd9a7144e4) else (if g < 55 then 0x9ebf785d9ebf78429eb6dd079eb6dcee9eae416d9eae41549ea5a5859ea5a56c9e9d09539e9d093a9e946cd99e946cbe9e8bd0119e8bcff69e8333039e8332ea9e7a95a59e7a958c9e71f8019e71f7e89e695a119e6959f89e60bbdf9e60bbc29e581d599e581d409e4f7e8d9e4f7e749e46df719e46df589e3e40139e3e3ff89e35a0639e35a04a9e2d006d9e2d00529e24602d9e2460129e1bbfa19e1bbf889e131ec99e131eb09e0a7da79e0a7d8e9e01dc3d9e01dc229df93a879df93a6e9df098859df0986c9de7f63f9de7f6249ddf53a99ddf53909dd6b0c99dd6b0b09dce0da19dce0d889dc56a279dc56a0e9dbcc66b9dbcc6529db4225f9db422469dab7e0b9dab7df29da2d96b9da2d9529d9a34839d9a346a9d918f4d9d918f349d88e9cb9d88e9b29d8044059d8043ea9d779ded9d779dd49d6ef78f9d6ef7749d6650e39d6650c69d5da9ef9d5da9d69d5502ad9d5502929d4c5b1f9d4c5b049d43b3499d43b3309d3b0b259d3b0b0c9d3262bb9d3262a09d29ba059d29b9ec9d2111039d2110ea9d1867b79d18679e9d0fbe1d9d0fbe029d07143b9d0714229cfe6a099cfe69f09cf5bf919cf5bf769ced14cb9ced14b29ce469bb9ce469a29cdbbe639cdbbe4a9cd312bb9cd312a29cca66cd9cca66b49cc1ba919cc1ba789cb90e059cb90dea9cb061359cb0611c9ca7b4159ca7b3fa9c9f06ab9c9f0690 else 0xa0e3f6a9a0e3f68ea0db6db1a0db6d98a0d2e473a0d2e45aa0ca5ae9a0ca5acea0c1d119a0c1d0fea0b94701a0b946e8a0b0bca1a0b0bc86a0a831f3a0a831daa09fa6fba09fa6e2a0971bc3a0971baaa08e9039a08e9020a086046ba0860452a07d7855a07d783ca074ebf1a074ebd8a06c5f49a06c5f30a063d251a063d238a05b4515a05b44fca052b78fa052b776a04a29c1a04a29a8a0419baba0419b92a0390d4ba0390d32a0307e9fa0307e86a027efa9a027ef90a01f606da01f6054a016d0e7a016d0cca00e4119a00e4100a005b0ffa005b0e69ffd209d9ffd20829ff48ff19ff48fd89febfefb9febfee09fe36dbf9fe36da49fdadc399fdadc209fd24a679fd24a4e9fc9b84d9fc9b8329fc125e79fc125ce9fb893379fb8931e9fb000439fb0002a9fa76d039fa76ce89f9ed9799f9ed9609f9645a59f96458c9f8db1879f8db16e9f851d219f851d089f7c886f9f7c88549f73f3759f73f35c9f6b5e339f6b5e189f62c8a19f62c8889f5a32d19f5a32b69f519cab9f519c929f4906439f4906289f406f8b9f406f709f37d88f9f37d8769f2f41479f2f412e9f26a9b39f26a99a9f1e11db9f1e11c29f1579b39f15799a9f0ce1479f0ce12c9f04488b9f0448729efbaf899efbaf709ef3163d9ef316229eea7ca39eea7c8a9ee1e2c39ee1e2aa9ed948999ed948809ed0ae259ed0ae0c9ec813659ec8134a))) else (if g < 60 then (if g < 58 then (if g < 57 then 0xa303e781a303e768a2fb709da2fb7084a2f2f96fa2f2f956a2ea81f9a2ea81dea2e20a3ba2e20a22a2d99239a2d99220a2d119eda2d119d4a2c8a157a2c8a13ea2c02877a2c0285ea2b7af55a2b7af3ca2af35eba2af35d2a2a6bc35a2a6bc1ca29e4239a29e4220a295c7f7a295c7dea28d4d6da28d4d52a284d299a284d27ea27c577fa27c5766a273dc1da273dc02a26b6071a26b6058a262e47ba262e462a25a6843a25a682aa251ebbfa251eba6a2496ef5a2496edaa240f1e1a240f1c8a2387489a2387470a22ff6e5a22ff6caa22778f9a22778e0a21efac7a21efaaca2167c4ba2167c32a20dfd87a20dfd6ca2057e7ba2057e62a1fcff27a1fcff0ea1f47f8ba1f47f72a1ebffa7a1ebff8ea1e37f7ba1e37f62a1daff07a1dafeeea1d27e49a1d27e30a1c9fd43a1c9fd2aa1c17bf5a1c17bdca1b8fa5fa1b8fa44a1b0787fa1b07866a1a7f65ba1a7f642a19f73e7a19f73cea196f131a196f118a18e6e33a18e6e1aa185eae9a185ead0a17d675ba17d6742a174e37fa174e366a16c5f59a16c5f40a163daf1a163dad8a15b563fa15b5626a152d143a152d12aa14a4bfda14a4be4a141c673a141c65aa139409ba1394082a130ba81a130ba68a1283419a1283400a11fad69a11fad4ea117266fa1172656a10e9f2fa10e9f16a10617a3a106178aa0fd8fd3a0fd8fb8a0f507b7a0f5079ea0ec7f51a0ec7f38 else 0xa51f5e21a51f5e08a516f8ffa516f8e6a50e9395a50e937ca5062de7a5062dcea4fdc7f3a4fdc7daa4f561b3a4f5619aa4ecfb33a4ecfb18a4e49469a4e49450a4dc2d5ba4dc2d42a4d3c601a4d3c5e6a4cb5e65a4cb5e4aa4c2f67fa4c2f666a4ba8e59a4ba8e3ea4b225e5a4b225cca4a9bd2ba4a9bd12a4a1542da4a15414a498eae7a498eacca490815da4908144a488178ba488176ea47fad6ba47fad52a477430da47742f2a46ed863a46ed84aa4666d79a4666d5ea45e0241a45e0228a45596c3a45596aaa44d2b01a44d2ae6a444befba444bee2a43c52a7a43c528ea433e611a433e5f8a42b7931a42b7918a4230c0ba4230bf2a41a9e9fa41a9e86a41230eda41230d4a409c2f3a409c2daa40154afa4015496a3f8e623a3f8e608a3f07755a3f0773ca3e8083ba3e80822a3df98dfa3df98c6a3d72939a3d72920a3ceb94da3ceb934a3c64919a3c648fea3bdd89da3bdd884a3b567dda3b567c4a3acf6d1a3acf6b8a3a48583a3a4856aa39c13e7a39c13cea393a209a393a1eea38b2fe1a38b2fc8a382bd73a382bd5aa37a4abfa37a4aa6a371d7c1a371d7a8a369647da3696464a360f0f3a360f0daa3587d21a3587d08a3500905a35008eca34794a3a347948aa33f1ff9a33f1fdea336ab09a336aaf0a32e35cda32e35b4a325c051a325c036a31d4a87a31d4a6ea314d477a314d45ea30c5e21a30c5e08) else (if g < 59 then 0xa7366d39a7366d20a72e198fa72e1976a725c5a1a725c588a71d716fa71d7156a7151cf7a7151cdea70cc839a70cc81ea7047335a704731ca6fc1deda6fc1dd4a6f3c85fa6f3c844a6eb728ba6eb7272a6e31c71a6e31c56a6dac613a6dac5faa6d26f71a6d26f58a6ca1887a6ca186ea6c1c157a6c1c13ca6b969e1a6b969c8a6b11227a6b1120ca6a8ba29a6a8ba10a6a061dfa6a061c6a6980955a698093aa68fb085a68fb06ca6875771a6875756a67efe13a67efdf8a676a46fa676a456a66e4a89a66e4a70a665f05ba665f040a65d95e7a65d95cea6553b2da6553b12a64ce031a64ce018a64484eba64484d2a63c2961a63c2946a633cd8fa633cd76a62b7177a62b715ea623151ba6231502a61ab877a61ab85ea6125b91a6125b78a609fe5fa609fe46a601a0eda601a0d4a5f94337a5f9431ea5f0e535a5f0e51ca5e886f1a5e886d6a5e02861a5e02846a5d7c991a5d7c978a5cf6a79a5cf6a5ea5c70b1ba5c70b02a5beab75a5beab5ca5b64b89a5b64b70a5adeb5da5adeb40a5a58ae3a5a58acaa59d2a25a59d2a0ca594c923a594c90aa58c67dba58c67c0a584064ba5840632a57ba477a57ba45ea5734257a573423ea56adff3a56adfdaa5627d4da5627d32a55a1a5fa55a1a44a551b72ba551b712a54953afa5495394a540efe9a540efd0a5388be3a5388bcaa5302793a530277aa527c301a527c2e8 else 0xa949270fa94926f6a940e499a940e480a938a1dda938a1c4a9305edda9305ec4a9281b9ba9281b82a91fd813a91fd7faa9179449a917942ea90f5035a90f501ca9070be5a9070bcaa8fec749a8fec730a8f6826da8f68254a8ee3d47a8ee3d2ea8e5f7e5a8e5f7caa8ddb237a8ddb21ea8d56c49a8d56c2ea8cd2613a8cd25faa8c4df9ba8c4df80a8bc98dfa8bc98c6a8b451dfa8b451c6a8ac0a99a8ac0a80a8a3c311a8a3c2f8a89b7b41a89b7b28a893332ba8933312a88aead5a88aeabca882a239a882a220a87a5957a87a593ea8721031a8721018a869c6c9a869c6b0a8617d1ba8617d02a8593325a859330aa850e8eda850e8d4a8489e71a8489e56a84053ada8405394a83808a7a838088ca82fbd5ba82fbd40a82771cda82771b2a81f25f7a81f25dea816d9dba816d9c2a80e8d7da80e8d64a80640d9a80640c0a7fdf3efa7fdf3d6a7f5a6c1a7f5a6a6a7ed5953a7ed5938a7e50b99a7e50b80a7dcbd9da7dcbd82a7d46f5da7d46f44a7cc20d7a7cc20bea7c3d20ba7c3d1f2a7bb82fba7bb82e2a7b333a5a7b3338ca7aae40ba7aae3f2a7a2942fa7a29414a79a4407a79a43eea791f399a791f380a789a2eba789a2d0a78151f9a78151e0a77900c1a77900a8a770af3da770af24a7685d7ba7685d62a7600b73a7600b5aa757b929a757b90ea74f668fa74f6676a74713bba74713a2a73ec09da73ec084)) else (if g < 62 then (if g < 61 then 0xab579d77ab579d5cab4f6bebab4f6bd0ab473a1bab473a02ab3f0807ab3f07eeab36d5b3ab36d59aab2ea31fab2ea306ab267045ab26702aab1e3d25ab1e3d0cab1609c1ab1609a8ab0dd61bab0dd602ab05a231ab05a218aafd6e07aafd6decaaf53997aaf5397eaaed04e7aaed04ccaae4cfebaae4cfd2aadc9ab5aadc9a9caad4653daad46524aacc2f77aacc2f5eaac3f975aac3f95caabbc331aabbc318aab38ca5aab38c8caaab55d7aaab55beaaa31ecbaaa31eb2aa9ae775aa9ae758aa92afdbaa92afc2aa8a77ffaa8a77e6aa823fdfaa823fc6aa7a077baa7a0762aa71ced7aa71cebeaa6995edaa6995d4aa615cbfaa615ca6aa59234daa592334aa50e999aa50e980aa48afa3aa48af88aa407565aa40754caa383ae7aa383aceaa30001faa300006aa27c519aa27c4feaa1f89cfaa1f89b6aa174e41aa174e28aa0f1271aa0f1256aa06d655aa06d63aa9fe99f9a9fe99dea9f65d5da9f65d40a9ee2079a9ee205ea9e5e353a9e5e33aa9dda5e9a9dda5d0a9d5683da9d56824a9cd2a4ba9cd2a32a9c4ec13a9c4ebfaa9bcad9da9bcad82a9b46edfa9b46ec6a9ac2fdda9ac2fc4a9a3f09ba9a3f080a99bb10fa99bb0f6a9937141a9937126a98b312fa98b3116a982f0dba982f0c0a97ab041a97ab028a9726f61a9726f48a96a2e41a96a2e28a961ecdda961ecc2a959ab33a959ab18a9516941a9516928 else 0xad61e1cfad61e1b4ad59c0ebad59c0d2ad519fc5ad519faaad497e59ad497e40ad415cadad415c92ad393ac1ad393aa8ad311891ad311876ad28f623ad28f606ad20d36bad20d352ad18b075ad18b05cad108d3dad108d24ad0869c5ad0869aaad004607ad0045eeacf82205acf821ecaceffdc5aceffdaaace7d93face7d926acdfb47bacdfb462acd78f73acd78f5aaccf6a27accf6a0eacc7449dacc74480acbf1ecbacbf1eb2acb6f8b5acb6f89cacaed263acaed24aaca6abcfaca6abb6ac9e84f5ac9e84dcac965ddbac965dc2ac8e367fac8e3666ac860ed9ac860ec0ac7de6f7ac7de6deac75bed3ac75bebaac6d9669ac6d9650ac656dbdac656da4ac5d44d3ac5d44baac551ba3ac551b88ac4cf233ac4cf218ac44c87dac44c862ac3c9e85ac3c9e6cac347449ac347430ac2c49cdac2c49b4ac241f0bac241ef2ac1bf409ac1bf3f0ac13c8c3ac13c8aaac0b9d39ac0b9d20ac037171ac037158abfb4561abfb4548abf31911abf318f6abeaec7fabeaec64abe2bfa9abe2bf90abda9291abda9278abd26537abd2651cabca3799abca377eabc209b5abc2099cabb9db93abb9db7aabb1ad2dabb1ad14aba97e81aba97e68aba14f95aba14f7cab992063ab99204aab90f0f3ab90f0daab88c139ab88c120ab809143ab809128ab786103ab7860eaab703085ab70306cab67ffc5ab67ffacab5fcebfab5fcea6) else (if g < 63 then 0xaf680517af6804fcaf5ff491af5ff478af57e3d3af57e3baaf4fd2cfaf4fd2b6af47c18baf47c170af3fb003af3fafeaaf379e3faf379e26af2f8c33af2f8c1aaf2779ebaf2779d2af1f675faf1f6746af175495af17547aaf0f418baf0f4172af072e3baf072e1eaeff1aadaeff1a92aef706d9aef706c0aeeef2c9aeeef2aeaee6de77aee6de5caedec9e1aedec9c8aed6b50baed6b4f2aece9ff7aece9fdeaec68a9baec68a82aebe7503aebe74eaaeb65f27aeb65f0eaeae4909aeae48f0aea632adaea63294ae9e1c0bae9e1bf2ae96052dae960514ae8dee09ae8dedf0ae85d6a7ae85d68eae7dbf03ae7dbeeaae75a719ae75a700ae6d8ef3ae6d8edaae657689ae65766eae5d5ddfae5d5dc6ae5544f1ae5544d6ae4d2bc3ae4d2baaae451253ae45123aae3cf8a1ae3cf888ae34deb1ae34de98ae2cc479ae2cc460ae24aa05ae24a9ecae1c8f4bae1c8f32ae147453ae14743aae0c5919ae0c58feae043d99ae043d80adfc21dbadfc21c2adf405ddadf405c4adebe995adebe97cade3cd13ade3ccf8addbb04daddbb034add39343add3932aadcb75f9adcb75deadc3586fadc35854adbb3aa1adbb3a88adb31c95adb31c7aadaafe41adaafe28ada2dfabada2df92ad9ac0d9ad9ac0bead92a1c3ad92a1aaad8a826bad8a8250ad8262cdad8262b4ad7a42f1ad7a42d6ad7222d3ad7222b8ad6a0271ad6a0258 else 0xb16a17e7b16a17ccb1621787b162176eb15a16e5b15a16ccb1521607b15215eeb14a14e7b14a14ceb1421385b142136ab13a11e5b13a11ccb1321005b1320feab12a0de5b12a0dccb1220b85b1220b6ab11a08e3b11a08cab1120603b11205eab10a02e1b10a02c8b101ff7fb101ff66b0f9fbe1b0f9fbc8b0f1f7ffb0f1f7e4b0e9f3dbb0e9f3c0b0e1ef7bb0e1ef62b0d9ead7b0d9eabeb0d1e5f3b0d1e5d8b0c9e0cfb0c9e0b6b0c1db69b0c1db50b0b9d5c7b0b9d5aab0b1cfe1b0b1cfc8b0a9c9bdb0a9c9a4b0a1c35bb0a1c342b099bcafb099bc96b091b5cdb091b5b4b089aea7b089ae8eb081a741b081a728b0799f9bb0799f80b07197b3b071979ab0698f8bb0698f70b0618721b0618708b0597e77b0597e5eb051758db0517574b0496c65b0496c4cb04162fbb04162e2b039594db0395934b0314f5fb0314f46b0294531b0294518b0213ac5b0213aaab0193019b0193000b0112525b011250cb00919fbb00919e0b0010e87b0010e6eaff902d7aff902beaff0f6e7aff0f6ccafe8eab1afe8ea98afe0de3fafe0de26afd8d189afd8d170afd0c497afd0c47eafc8b761afc8b748afc0a9ebafc0a9d2afb89c33afb89c1aafb08e3bafb08e20afa88001afa87fe8afa07189afa0716eaf9862cdaf9862b4af9053d1af9053b8af884493af884478af803517af8034fcaf782557af78253eaf70155baf70153e))))))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def fastBucket (k : ℕ) : Bounds :=
  let i := k - 4096
  let v := leaf (i / 64) >>> (64 * (i % 64))
  ⟨v % Q, (v >>> 32) % Q⟩
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def fastWeight (p : ℕ) : Bounds :=
  if p = 0 then logBounds 0 else
    let e := p.log2
    let scale := 2^e
    let scaled := p*4096
    let k := scaled / scale
    let den := k * scale
    let num := Q * (scaled % scale)
    let w := fastBucket k
    ⟨e * 2977044462 + w.lo + (num / den - 128),
     e * 2977044487 + w.hi + PsiLogInterpolation.ceilDiv num den⟩


set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def scan (audit : Bool) (count : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List Event → Option State
  | 0, a, lo, hi, _, _ => some ⟨a, lo, hi⟩
  | n+1, a, lo, hi, i, xs =>
    let b := a+840
    let c := count i
    let g := takePowerBinWith fastWeight c b xs
    let l := lo + c * (fastWeight (a+1)).lo + g.1.powerLo
    let h := hi + c * (fastWeight b).hi + g.1.powerHi
    if audit && decide ((100 * max (h-Q*a) (Q*b-lo))^2 > (94*Q)^2*a) then none
    else scan audit count n b l h (i+1) g.2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def runBlock (j : ℕ) (word : ℕ × ℕ) (events : List Event) (old : State) (n : ℕ) :
    Option State :=
  scan (decide (14 ≤ j)) (PackedCounts.read word.1 word.2) n old.edge old.lo old.hi 0 events

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem scan_eq_stream (audit : Bool) (count : ℕ → ℕ) (n a lo hi i : ℕ) (xs : List Event) :
    scan audit count n a lo hi i xs =
    (streamRun (packetNextWith fastWeight 840 count) fastWeight audit 840 (a+840*n) n
      ⟨a, lo, hi⟩ (i,xs)).map Prod.fst := by
  induction n generalizing a lo hi i xs with
  | zero => simp [scan, streamRun]
  | succ n ih =>
    have hn : a ≠ a+840*(n+1) := by omega
    have hm : min (a+840*(n+1)) (a+840) = a+840 := min_eq_right (by omega)
    have hs : a+840*(n+1) = (a+840)+840*n := by omega
    let g := takePowerBinWith fastWeight (count i) (a+840) xs
    let l := lo + count i*(fastWeight (a+1)).lo + g.1.powerLo
    let h := hi + count i*(fastWeight (a+840)).hi + g.1.powerHi
    have en : advanceWith fastWeight ⟨a,lo,hi⟩ (a+840) g.1 = ⟨a+840,l,h⟩ := rfl
    have pos : a < a+840 := by omega
    rw [scan, streamRun]
    simp only [hn, ite_false, hm, packetNextWith, ite_true]
    change (if audit && decide ((100 * max (h-Q*a) (Q*(a+840)-lo))^2 > (94*Q)^2*a)
      then none else scan audit count n (a+840) l h (i+1) g.2) =
      (if a<a+840 ∧ (audit = true → cellCheck ⟨a,lo,hi⟩ (advanceWith fastWeight ⟨a,lo,hi⟩ (a+840) g.1)) then
        streamRun (packetNextWith fastWeight 840 count) fastWeight audit 840 (a+840*(n+1)) n
          (advanceWith fastWeight ⟨a,lo,hi⟩ (a+840) g.1) (i+1,g.2)
       else none).map Prod.fst
    rw [en, hs]
    cases audit
    · simpa only [Bool.false_and, Bool.false_eq_true, false_implies, and_true, pos, ite_true, ite_false]
        using ih (a+840) l h (i+1) g.2
    · by_cases hc : (100 * max (h-Q*a) (Q*(a+840)-lo))^2 ≤ (94*Q)^2*a
      · simpa only [Bool.true_and, decide_eq_true_eq, not_lt_of_ge hc, ite_false,
          true_implies, cellCheck, PsiGrid.errorUnits, hc, pos, and_self, ite_true]
          using ih (a+840) l h (i+1) g.2
      · simp [cellCheck, PsiGrid.errorUnits, hc, Nat.lt_of_not_ge hc]

end PsiNumeric

open PsiReducedLog PsiReplay

namespace PsiNumeric

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private abbrev Row (g : ℕ) := ∀ i : Fin 64,
  fastBucket (4096 + 64*g + i.val) = reducedLog (4096 + 64*g + i.val) 4096
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row0 : Row 0 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row1 : Row 1 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row2 : Row 2 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row3 : Row 3 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row4 : Row 4 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row5 : Row 5 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row6 : Row 6 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row7 : Row 7 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row8 : Row 8 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row9 : Row 9 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row10 : Row 10 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row11 : Row 11 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row12 : Row 12 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row13 : Row 13 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row14 : Row 14 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row15 : Row 15 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row16 : Row 16 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row17 : Row 17 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row18 : Row 18 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row19 : Row 19 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row20 : Row 20 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row21 : Row 21 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row22 : Row 22 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row23 : Row 23 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row24 : Row 24 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row25 : Row 25 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row26 : Row 26 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row27 : Row 27 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row28 : Row 28 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row29 : Row 29 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row30 : Row 30 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row31 : Row 31 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row32 : Row 32 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row33 : Row 33 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row34 : Row 34 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row35 : Row 35 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row36 : Row 36 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row37 : Row 37 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row38 : Row 38 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row39 : Row 39 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row40 : Row 40 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row41 : Row 41 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row42 : Row 42 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row43 : Row 43 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row44 : Row 44 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row45 : Row 45 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row46 : Row 46 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row47 : Row 47 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row48 : Row 48 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row49 : Row 49 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row50 : Row 50 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row51 : Row 51 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row52 : Row 52 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row53 : Row 53 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row54 : Row 54 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row55 : Row 55 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row56 : Row 56 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row57 : Row 57 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row58 : Row 58 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row59 : Row 59 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row60 : Row 60 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row61 : Row 61 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row62 : Row 62 := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def row63 : Row 63 := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem allRows (g : Fin 64) : Row g.val := by
  fin_cases g
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem fastBucket_eq {k : ℕ} (hl : 4096 ≤ k) (hu : k < 8192) :
    fastBucket k = reducedLog k 4096 := by
  have h := allRows ⟨(k-4096)/64, by omega⟩ ⟨(k-4096)%64, by omega⟩
  have e : 4096 + 64*((k-4096)/64) + (k-4096)%64 = k := by omega
  change fastBucket (4096 + 64*((k-4096)/64) + (k-4096)%64) =
    reducedLog (4096 + 64*((k-4096)/64) + (k-4096)%64) 4096 at h
  rwa [e] at h

end PsiNumeric

open PsiReducedLog PsiReplay
namespace PsiNumeric
set_option maxRecDepth 131072 in
theorem fastWeight_eq : fastWeight = logBounds := by
  funext p
  unfold fastWeight
  split
  · rename_i hz
    subst p
    rfl
  · rename_i hz
    have hp : 0 < p := Nat.pos_of_ne_zero hz
    have hs := PsiLogInterpolation.bucket_bounds p hp
    have hk : fastBucket (PsiLogInterpolation.bucket p) = reducedLog (PsiLogInterpolation.bucket p) 4096 :=
      fastBucket_eq hs.1 hs.2
    have ht : reducedLog 2 1 = ⟨2977044462,2977044487⟩ := by decide +kernel
    rw [Nat.log2_eq_log_two]
    change (⟨PsiLogInterpolation.exponent p * 2977044462 +
      (fastBucket (PsiLogInterpolation.bucket p)).lo + (PsiLogInterpolation.zLower p - 128),
      PsiLogInterpolation.exponent p * 2977044487 + (fastBucket (PsiLogInterpolation.bucket p)).hi +
        PsiLogInterpolation.zUpper p⟩ : Bounds) = _
    rw [hk]
    unfold logBounds
    rw [ht]

set_option maxRecDepth 131072 in
theorem fastWeight_correct : WeightCorrect fastWeight := by
  rw [fastWeight_eq]
  exact bounds

set_option maxRecDepth 131072 in
theorem runBlock_eq (j : ℕ) (word : ℕ × ℕ) (events : List Event) (old : State) (n : ℕ) :
    runBlock j word events old n =
    (streamRun (packetNext 840 (PackedCounts.read word.1 word.2))
      fastWeight (decide (14 ≤ j)) 840 (old.edge + 840*n) n old (0,events)).map Prod.fst := by
  unfold runBlock
  rw [scan_eq_stream]
  rw [fastWeight_eq]
  rfl

end PsiNumeric

namespace PsiAffine

open PsiReducedLog

/-- The derivative of the logarithm on an integer block lies between the
    reciprocals of its two endpoints. Rounding the slopes preserves enclosure. -/
theorem log_weights {A N i p l u d e : ℕ} (hA : 0 < A) (hi : i < N)
    (hp : A + 840*i < p) (hp' : p ≤ A + 840*(i+1))
    (hlog : Covers (Real.log A) ⟨l,u⟩)
    (hd : d*(A+840*N) ≤ Q*840) (he : Q*840 ≤ e*A) :
    ((l+d*i : ℕ) : ℝ) ≤ Q*Real.log p ∧
      (Q : ℝ)*Real.log p ≤ (u+e*(i+1) : ℕ) := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hma : (A : ℝ) + 840*i ≤ p := by exact_mod_cast hp.le
  have hmb : (p : ℝ) ≤ A + 840*(i+1) := by exact_mod_cast hp'
  have hmc : (p : ℝ) ≤ A + 840*N := by exact_mod_cast (by omega : p ≤ A+840*N)
  have hd' : (d : ℝ)*(A+840*N) ≤ Q*840 := by exact_mod_cast hd
  have he' : (Q : ℝ)*840 ≤ e*A := by exact_mod_cast he
  have hL := Real.log_le_sub_one_of_pos (div_pos ha hp0)
  have hU := Real.log_le_sub_one_of_pos (div_pos hp0 ha)
  rw [Real.log_div ha.ne' hp0.ne'] at hL
  rw [Real.log_div hp0.ne' ha.ne'] at hU
  have hL' : ((p : ℝ)-A)/p ≤ Real.log p - Real.log A := by
    rw [sub_div, div_self hp0.ne']
    linarith
  have hU' : Real.log p - Real.log A ≤ ((p : ℝ)-A)/A := by
    rw [sub_div, div_self ha.ne']
    exact hU
  have hdi : (d : ℝ)*p ≤ Q*840 :=
    (mul_le_mul_of_nonneg_left hmc (Nat.cast_nonneg _)).trans hd'
  have hdip := mul_le_mul_of_nonneg_right hdi (Nat.cast_nonneg i (α := ℝ))
  have heip := mul_le_mul_of_nonneg_right he' (show 0 ≤ (i:ℝ)+1 by positivity)
  have hlo : (d : ℝ)*i ≤ Q*(((p : ℝ)-A)/p) := by
    rw [← mul_div_assoc, le_div_iff₀ hp0]
    linarith only [hdip, mul_le_mul_of_nonneg_left hma hq,
      (by ring : (d:ℝ)*p*i = d*i*p), (by ring : (Q:ℝ)*(A+840*i) = Q*A + Q*840*i),
      (by ring : (Q:ℝ)*(p-A) = Q*p-Q*A)]
  have hhi : (Q : ℝ)*(((p : ℝ)-A)/A) ≤ e*((i:ℝ)+1) := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith only [heip, mul_le_mul_of_nonneg_left hmb hq,
      (by ring : (e:ℝ)*A*(i+1) = e*(i+1)*A), (by ring : (Q:ℝ)*(A+840*(i+1)) = Q*A+Q*840*(i+1)),
      (by ring : (Q:ℝ)*(p-A) = Q*p-Q*A)]
  rcases hlog with ⟨hlogL,hlogU⟩
  change (l:ℝ) ≤ _ at hlogL
  change _ ≤ (u:ℝ) at hlogU
  push_cast
  constructor
  · linarith only [hlogL, hlo, mul_le_mul_of_nonneg_left hL' hq,
      (by ring : (Q:ℝ)*(Real.log p-Real.log A) = Q*Real.log p-Q*Real.log A)]
  · linarith only [hlogU, hhi, mul_le_mul_of_nonneg_left hU' hq,
      (by ring : (Q:ℝ)*(Real.log p-Real.log A) = Q*Real.log p-Q*Real.log A)]

open Finset

def bound (l d j count moment : ℕ) := (l+d*j)*count + d*moment

theorem affine_sum (l d j n : ℕ) (c : ℕ → ℕ) :
    ∑ i ∈ range n, c i * (l + d*(j+i)) =
    bound l d j (∑ i ∈ range n, c i) (∑ i ∈ range n, i*c i) := by
  unfold bound
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem theta_window {A N j n l u d e : ℕ} (hA : 0 < A) (hn : j+n ≤ N)
    (hlog : Covers (Real.log A) ⟨l,u⟩)
    (hd : d*(A+840*N) ≤ Q*840) (he : Q*840 ≤ e*A)
    (c : ℕ → ℕ) (hc : ∀ i < n, c i = (PsiBins.primes
      (A+840*(j+i)) (A+840*(j+(i+1)))).card) :
    let S := ∑ i ∈ range n, c i
    let M := ∑ i ∈ range n, i*c i
    let changeTheta := (Q:ℝ)*(Chebyshev.theta (A+840*(j+n) : ℕ)-Chebyshev.theta (A+840*j : ℕ))
    (bound l d j S M : ℝ) ≤ changeTheta ∧ changeTheta ≤ (bound u e (j+1) S M : ℝ) := by
  dsimp only
  let f (i : ℕ) := (Q:ℝ) * Chebyshev.theta (A+840*(j+i) : ℕ)
  have cell (i : ℕ) (hi : i < n) :
      (c i*(l+d*(j+i)) : ℕ) ≤ f (i+1)-f i ∧
      f (i+1)-f i ≤ (c i*(u+e*((j+1)+i)) : ℕ) := by
    let a := A+840*(j+i)
    let b := A+840*(j+(i+1))
    have h p (hm : p ∈ PsiBins.primes a b) :=
      log_weights (i := j+i) hA (by omega) (mem_Ioc.mp (mem_filter.mp hm).1).1
        (by simpa [b, Nat.add_assoc] using (mem_Ioc.mp (mem_filter.mp hm).1).2) hlog hd he
    have h' := PsiBins.prime_sum_bounds a b (fun p => (Q:ℝ)*Real.log p)
      (l+d*(j+i) : ℕ) (u+e*(j+i+1) : ℕ) (fun p hm => (h p hm).1) (fun p hm => (h p hm).2)
    rw [← mul_sum, ← PsiBins.theta_increment a b (by dsimp [a,b]; omega),
      show (PsiBins.primes a b).card = c i from (hc i hi).symm, mul_sub] at h'
    simpa only [f, a, b, Nat.cast_mul, Nat.add_right_comm j i 1] using h'
  have lhs := sum_le_sum (fun i (hi : i ∈ range n) => (cell i (mem_range.mp hi)).1)
  have rhs := sum_le_sum (fun i (hi : i ∈ range n) => (cell i (mem_range.mp hi)).2)
  rw [sum_range_sub, ← Nat.cast_sum, affine_sum] at lhs
  rw [sum_range_sub, ← Nat.cast_sum, affine_sum] at rhs
  simp only [mul_sub, f, Nat.add_zero] at lhs rhs ⊢
  exact ⟨lhs,rhs⟩

end PsiAffine

namespace PsiDigitMoment

open Finset

private abbrev D : ℕ := 4294967296
private abbrev B : ℕ := 4294967295

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => D * pack n (fun i => f (i+1)) + f 0

private theorem byte_bit (v i j : ℕ) :
    (PackedCounts.byte v i).testBit j = (decide (j < 8) && v.testBit (8*i+j)) := by
  change ((v >>> (8*i)) % (2^8)).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem pack_bit (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i<D) (j : ℕ) :
    (pack n f).testBit j = if j/32<n then (f (j/32)).testBit (j % 32) else false := by
  induction n generalizing f j with
  | zero => simp [pack]
  | succ n ih =>
    change ((2^32) * pack n (fun i => f (i+1)) + f 0).testBit j = _
    rw [Nat.testBit_two_pow_mul_add _ (i:=32) (h 0 (by omega)) j]
    by_cases hj : j<32
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, ↓reduceIte]
      rw [ih _ (fun i hi => h _ (by omega))]
      simp only [show (j-32)/32+1=j/32 by omega, show (j-32)%32=j % 32 by omega]
      by_cases k : j/32<n+1
      · simp [k, show (j-32)/32<n by omega]
      · simp [k, show ¬(j-32)/32<n by omega]

private def mask (m : ℕ) : ℕ := 255 * ((2^(32*m)-1)/B)

private theorem mask_pack (m : ℕ) : mask m = pack m (fun _ => 255) := by
  have h (n : ℕ) : B * pack n (fun _ => 1) + 1 = D^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih => simp only [pack, pow_succ, B, D] at *; omega
  have h' (n : ℕ) : 255 * pack n (fun _ => 1) = pack n (fun _ => 255) := by
    induction n with
    | zero => simp [pack]
    | succ n ih => simp only [pack, D] at *; omega
  unfold mask
  rw [pow_mul, show (2^32 : ℕ) = D by decide, ← h m]
  simpa using h' m

private def lane (z m r : ℕ) : ℕ := (z >>> (8*r)) &&& mask m

private theorem lane_pack (z m r : ℕ) :
    lane z m r = pack m (fun i => PackedCounts.byte z (4*i+r)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hb (i : ℕ) : PackedCounts.byte z i < 256 := Nat.mod_lt _ (by decide)
  unfold lane
  rw [mask_pack, Nat.testBit_and, Nat.testBit_shiftRight,
    pack_bit _ _ (fun _ _ => (by decide : 255 < D)),
    pack_bit _ _ (fun i _ => (hb (4*i+r)).trans (by decide))]
  by_cases h : j/32 < m
  · simp only [h, ite_true, byte_bit]
    have hm (t : ℕ) : (255 : ℕ).testBit t = decide (t<8) := by
      change (2^8-1 : ℕ).testBit t = _
      exact Nat.testBit_two_pow_sub_one _ _
    rw [hm, Bool.and_comm, show 8*(4*(j/32)+r)+j % 32=8*r+j by omega]
  · simp [h]

private def totals (n : ℕ) (f : ℕ → ℕ) : ℕ × ℕ :=
  (∑ i ∈ range n, f i, ∑ i ∈ range n, i*f i)

/-- Evaluating in base B+1 preserves the constant and linear coefficients
    at 1 modulo B². Both coefficients fit in one base-B digit. -/
private theorem expansion (n : ℕ) (f : ℕ → ℕ) :
    ∃ c, pack n f = c*B^2 + (totals n f).2*B + (totals n f).1 := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp [pack, totals]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (fun i => f (i+1))
    refine ⟨D*c + (totals n (fun i => f (i+1))).2, ?_⟩
    simp only [pack, totals, Finset.sum_range_succ' (f := f), Finset.sum_range_succ' (f := fun i => i*f i),
      Nat.add_mul, Nat.one_mul, Finset.sum_add_distrib, Nat.zero_mul, Nat.add_zero, B, D, Nat.reducePow] at *
    omega

private def unpack (v : ℕ) : ℕ × ℕ :=
  let s := v % B
  (s, ((v-s)/B)%B)

private theorem unpack_pack (n : ℕ) (f : ℕ → ℕ)
    (hn : n ≤ 4096) (hf : ∀ i < n, f i < 256) :
    unpack (pack n f) = totals n f := by
  have hs : (totals n f).1 ≤ n*255 := by
    simpa [totals] using Finset.sum_le_sum (s := range n) (g := fun _ => 255)
      (fun i hi => Nat.le_of_lt_succ (hf i (mem_range.mp hi)))
  have hm : (totals n f).2 ≤ n*(4096*255) := by
    simpa [totals] using Finset.sum_le_sum (s := range n) (g := fun _ => 4096*255)
      (fun i hi => Nat.mul_le_mul (show i≤4096 by have := mem_range.mp hi; omega)
        (Nat.le_of_lt_succ (hf i (mem_range.mp hi))))
  obtain ⟨c,h⟩ := expansion n f
  apply Prod.ext <;> dsimp only [unpack] <;> simp only [B, Nat.reducePow] at * <;> omega

private def slice (v k n : ℕ) := (v >>> (8*k)) % (2^(8*n))

private theorem slice_byte (v k n i : ℕ) : PackedCounts.byte (slice v k n) i =
    if i < n then PackedCounts.byte v (k+i) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [byte_bit, slice, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < n
  · simp only [h, ite_true, byte_bit]
    by_cases hj : j < 8
    · simp [hj, show 8*i+j < 8*n by omega, show 8*k+(8*i+j)=8*(k+i)+j by omega]
    · simp [hj]
  · simp [h, show ¬8*i+j<8*n by omega]

private theorem groups (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (4*n), f i =
    (∑ i ∈ range n, f (4*i)) + (∑ i ∈ range n, f (4*i+1)) +
    (∑ i ∈ range n, f (4*i+2)) + (∑ i ∈ range n, f (4*i+3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1)=(((4*n+1)+1)+1)+1 by omega]
    simp only [Finset.sum_range_succ, ih]
    omega

/-- Four byte lanes fit into 32-bit slots. Reducing twice modulo 2³²−1
    extracts the count and its first moment from each lane. -/
def moments (v k n : ℕ) : ℕ × ℕ :=
  let z := slice v k n
  let m := (n+3)/4
  let a := unpack (lane z m 0)
  let b := unpack (lane z m 1)
  let c := unpack (lane z m 2)
  let d := unpack (lane z m 3)
  (a.1+b.1+c.1+d.1, 4*(a.2+b.2+c.2+d.2)+b.1+2*c.1+3*d.1)

theorem moments_eq (v k n : ℕ) (hn : n ≤ 4096) : moments v k n =
    (∑ i ∈ range n, PackedCounts.byte v (k+i),
      ∑ i ∈ range n, i*PackedCounts.byte v (k+i)) := by
  let m := (n+3)/4
  let z := slice v k n
  let f := PackedCounts.byte z
  have len : n ≤ 4*m := by dsimp [m]; omega
  have lane_eq (r : ℕ) : unpack (lane z m r) = totals m (fun i => f (4*i+r)) := by
    rw [lane_pack]
    exact unpack_pack _ _ (by dsimp [m]; omega) (fun i _ => Nat.mod_lt _ (by decide))
  have trunc (g : ℕ → ℕ → ℕ) (zero : ∀ i, g i 0 = 0) :
      ∑ i ∈ range (4*m), g i (f i) = ∑ i ∈ range n, g i (PackedCounts.byte v (k+i)) := by
    calc
      _ = ∑ i ∈ range n, g i (f i) := by
        symm
        apply Finset.sum_subset (Finset.range_mono len)
        intro i _ hi
        simp [f, z, slice_byte, show ¬i<n by simpa using hi, zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, z, slice_byte, mem_range.mp hi]
  unfold moments
  apply Prod.ext
  · change (unpack (lane z m 0)).1 + (unpack (lane z m 1)).1 +
        (unpack (lane z m 2)).1 + (unpack (lane z m 3)).1 = _
    simp only [lane_eq, totals, Nat.add_zero]
    exact (groups f m).symm.trans (trunc (fun _ v => v) (by simp))
  · change 4*((unpack (lane z m 0)).2 + (unpack (lane z m 1)).2 +
        (unpack (lane z m 2)).2 + (unpack (lane z m 3)).2) +
        (unpack (lane z m 1)).1 + 2*(unpack (lane z m 2)).1 + 3*(unpack (lane z m 3)).1 = _
    rw [← trunc (fun i v => i*v) (by simp), groups]
    simp only [lane_eq, totals, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, Nat.one_mul]
    omega

end PsiDigitMoment

namespace PsiWindow

open Finset PsiReducedLog

theorem parity_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i =
      (∑ i ∈ range ((n+1)/2), f (2*i)) + ∑ i ∈ range (n/2), f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega, show (n+1+1)/2 = n/2+1 by omega,
        sum_range_succ, show 2*(n/2) = n by omega]
      omega
    · rw [show (n+1+1)/2 = (n+1)/2 by omega,
        show (n+1)/2 = n/2+1 by omega]
      simp only [sum_range_succ, show 2*(n/2)+1 = n by omega]
      omega

def sides (even odd k : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if k % 2 = 0 then ((even,k/2),(odd,k/2)) else ((odd,k/2),(even,k/2+1))

theorem sides_read (e o k i : ℕ) :
    PackedCounts.read e o (k+2*i) =
      PackedCounts.byte (sides e o k).1.1 ((sides e o k).1.2+i) ∧
    PackedCounts.read e o (k+(2*i+1)) =
      PackedCounts.byte (sides e o k).2.1 ((sides e o k).2.2+i) := by
  by_cases h : k % 2 = 0
  · have h0 : Nat.mod (k+2*i) 2 = 0 := by change (k+2*i) % 2 = 0; omega
    have h1 : Nat.mod (k+(2*i+1)) 2 ≠ 0 := by change (k+(2*i+1)) % 2 ≠ 0; omega
    simp only [PackedCounts.read, sides, h, h0, h1, ite_true, ite_false]
    constructor <;> congr 1 <;> omega
  · have h0 : Nat.mod (k+2*i) 2 ≠ 0 := by change (k+2*i) % 2 ≠ 0; omega
    have h1 : Nat.mod (k+(2*i+1)) 2 = 0 := by change (k+(2*i+1)) % 2 = 0; omega
    simp only [PackedCounts.read, sides, h, h0, h1, ite_true, ite_false]
    constructor <;> congr 1 <;> omega

def moments (e o k n : ℕ) : ℕ × ℕ :=
  let (a,b) := sides e o k
  let x := PsiDigitMoment.moments a.1 a.2 ((n+1)/2)
  let y := PsiDigitMoment.moments b.1 b.2 (n/2)
  (x.1+y.1, 2*x.2+2*y.2+y.1)

theorem moments_eq (e o k n : ℕ) (hn : n ≤ 8192) :
    moments e o k n = ((∑ i ∈ range n, PackedCounts.read e o (k+i)),
      ∑ i ∈ range n, i * PackedCounts.read e o (k+i)) := by
  unfold moments
  simp only [PsiDigitMoment.moments_eq _ _ _ (show (n+1)/2 ≤ 4096 by omega),
    PsiDigitMoment.moments_eq _ _ _ (show n/2 ≤ 4096 by omega)]
  rw [parity_sum (fun i => PackedCounts.read e o (k+i)),
    parity_sum (fun i => i*PackedCounts.read e o (k+i))]
  simp only [(sides_read e o k _).1, (sides_read e o k _).2, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_assoc]

structure Band where
  a : ℕ
  n : ℕ
  l : ℕ
  u : ℕ
  d : ℕ
  e : ℕ

def Band.Valid (b : Band) : Prop :=
  0 < b.a ∧ Covers (Real.log b.a) ⟨b.l,b.u⟩ ∧
    b.d*(b.a+840*b.n) ≤ Q*840 ∧ Q*840 ≤ b.e*b.a

def buildBand (weight : ℕ → Bounds) (a n : ℕ) : Band :=
  ⟨a,n,(weight a).lo,(weight a).hi,Q*840/(a+840*n),PsiLogInterpolation.ceilDiv (Q*840) a⟩

theorem buildBand_valid {weight : ℕ → Bounds} (hw : PsiReplay.WeightCorrect weight)
    (a n : ℕ) (ha : 0 < a) : (buildBand weight a n).Valid := by
  refine ⟨ha,hw a ha,Nat.div_mul_le_self _ _,?_⟩
  exact (PsiLogInterpolation.rounded_bounds (Q*840) a ha).2

def applyWindow (g : Band) (j k n : ℕ) (words : ℕ × ℕ)
    (s : PsiReplay.State) (xs : List PsiReplay.Event) : PsiReplay.State × List PsiReplay.Event :=
  let b := s.edge+840*n
  let m := moments words.1 words.2 k n
  let (v,ys) := PsiReplay.takePowerBin 0 b xs
  (⟨b,s.lo + PsiAffine.bound g.l g.d j m.1 m.2 + v.powerLo,
       s.hi + PsiAffine.bound g.u g.e (j+1) m.1 m.2 + v.powerHi⟩,ys)

theorem applyWindow_valid {g : Band} (hg : g.Valid) {j k n limit : ℕ}
    (hj : j+n ≤ g.n) (hn : n ≤ 8192) {words : ℕ × ℕ} {s : PsiReplay.State}
    (ha : s.edge = g.a+840*j) (hb : s.edge+840*n ≤ limit)
    (hc : ∀ i < n, PackedCounts.read words.1 words.2 (k+i) =
      (PsiBins.primes (g.a+840*(j+i)) (g.a+840*(j+(i+1)))).card)
    {xs : List PsiReplay.Event} (hr : PsiReplay.EventReady limit xs s.edge)
    (hs : PsiReplay.Valid s) :
    PsiReplay.Valid (applyWindow g j k n words s xs).1 ∧
    PsiReplay.EventReady limit (applyWindow g j k n words s xs).2 (s.edge+840*n) := by
  let b := s.edge+840*n
  let m := moments words.1 words.2 k n
  let c := (PsiBins.primes s.edge b).card
  have hab : s.edge ≤ b := Nat.le_add_right _ _
  obtain ⟨hpc,hready⟩ := PsiReplay.takePowerBin_spec (count := c) hr hab hb rfl
  obtain ⟨_,hpl,hpu⟩ := hpc
  have hz : (PsiReplay.takePowerBin 0 b xs).1.powerLo =
      (PsiReplay.takePowerBin c b xs).1.powerLo := rfl
  have hz' : (PsiReplay.takePowerBin 0 b xs).1.powerHi =
      (PsiReplay.takePowerBin c b xs).1.powerHi := rfl
  have hq := PsiAffine.theta_window hg.1 hj hg.2.1 hg.2.2.1 hg.2.2.2 _ hc
  dsimp only at hq
  have mS := congrArg (fun p : ℕ × ℕ => p.1) (moments_eq words.1 words.2 k n hn)
  have mM := congrArg (fun p : ℕ × ℕ => p.2) (moments_eq words.1 words.2 k n hn)
  dsimp only at mS mM
  rw [← mS, ← mM] at hq
  have he : g.a+840*(j+n) = b := by dsimp [b]; omega
  rcases hs with ⟨hl,hu⟩
  rw [he, ← ha] at hq
  have hidentity : (Q:ℝ)*(Chebyshev.psi b-Chebyshev.psi s.edge) =
      (Q:ℝ)*(Chebyshev.theta b-Chebyshev.theta s.edge) + Q*PsiBins.higherIncrement s.edge b := by
    unfold PsiBins.higherIncrement
    ring
  refine ⟨?_,hready⟩
  change ((s.lo+PsiAffine.bound g.l g.d j m.1 m.2+(PsiReplay.takePowerBin 0 b xs).1.powerLo : ℕ):ℝ)
      ≤ Q*Chebyshev.psi b ∧ (Q:ℝ)*Chebyshev.psi b ≤
        (s.hi+PsiAffine.bound g.u g.e (j+1) m.1 m.2+(PsiReplay.takePowerBin 0 b xs).1.powerHi : ℕ)
  rw [hz,hz']
  push_cast
  rw [mul_sub] at hidentity
  constructor <;> linarith only [hl,hu,hpl,hpu,hq.1,hq.2,hidentity]

abbrev Result := PsiReplay.State × List PsiReplay.Event

def windowHints : ℕ → ℕ
  | 14 => 0x1871c71c71c71c71c71c71c71c71c71c71c71c61c71c71c71c71c71c71c71c61830c61861871c71c71c71c71c71c71c61c71c71861861861871c71c71c71c71c71c71c71c71c71c71c71c71c71871871871c61c61861c6186186186186186186
  | 15 => 0x410430c30c30c30c30c31830c30c31830c30c30c30c30c30c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c7
  | 16 => 0x2082082082082082082082082082082082082082082082082082082082082082082082082072082082082082081c71c41041041041031041071041071071c71041041041041c71c71c71c81c81c70c41c31031031030c31030c30c30c30c30c1
  | 17 => 0x1882041081041c41041041041041c41041041041041072072082041c71081c42082081082082082071041042082082082082082082082082071c71c82082071c71c7208208208208208208208208208208208208208208208208208208208208
  | 18 => 0x1c7189249249249249249248204104204104108208209249208208209249249249249249249249249249249249249249249249209249249249249249249249209249249249209208209248209209209209208248208208208208208208208208
  | 19 => 0x189249249249249249249249249249249249108249209249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249208109249248209249248249249249
  | 20 => 0x14514924924928a28a28a28a28a28a28a28a28a28a28a28a28a28a24a28a28924914914514514514514514514514514514514514924924924924a28928a28a28a24a249249249249105105249249249104144244249244109244249249249249
  | 21 => 0x24924928a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24924528924524a28a28a24924924a24a28924914514a28924914514524a28a28a28a28a28a28928a28a28a28a28a28a28a28a28a28a28a28a28a289249149
  | 22 => 0x2492492cb2cb2cb2cb2cb2cb2ca2cb28b2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb28b28a28a28a28514514a14514a14514514528b28a28a14514514528528b28a14514514514514514a14514514514514514514514514514528a28a28a28a28a28a
  | 23 => 0x28924924b2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2ca14514514514514514514514514514514514514514514528a28a14a2cb2cb2cb2cb2cb2cb2cb2cb2cb14a28b28a28a28528514514514514514514528514514514514514b2ca2ca
  | 24 => 0x28b28514a2cb1861861861862cc30c30c30c30c30c2cc2cb2cb2cb2cc30c30c30c30b2cb30c30c2cb30c30b2cb2cb30b18b2cb2cb2cb2c62cb2cb2cb18b2c52cb1462c51861461851451862c6145185146145185145145145145145145145145
  | 25 => 0x1861861861861861861831451461861861861861861861861861861861861861861861861861861861861861861861861861862cc30c2cb30c30c30c2c618618618618618618618618618618618618b2c61862cc2c6186186186186186186186
  | _ => 0

def windowLimit (g : Band) (j : ℕ) : ℕ :=
  let i := g.a / 840 - 40 + j
  let q := windowHints (i / 8192)
  (q >>> (6*(i / 64 % 128))) % 64 + 1

def walk (g : Band) (words : ℕ × ℕ) (audit : Bool) :
    ℕ → ℕ → ℕ → ℕ → Result → Option Result
  | 0, j, k, n, (s,xs) =>
    let z := applyWindow g j k n words s xs
    if audit = true → PsiReplay.cellCheck s z.1 then some z else none
  | depth+1, j, k, n, (s,xs) =>
    let z := applyWindow g j k n words s xs
    if (audit = false ∨ n ≤ windowLimit g j) ∧ (audit = true → PsiReplay.cellCheck s z.1) then some z else do
      let x ← walk g words audit depth j k (n/2) (s,xs)
      walk g words audit depth (j+n/2) (k+n/2) (n-n/2) x

private theorem walk_one {g : Band} (hg : g.Valid) {words : ℕ × ℕ} {audit : Bool}
    (j k n limit : ℕ) (hj : j+n ≤ g.n) (hn : n ≤ 8192)
    {s : PsiReplay.State} (ha : s.edge = g.a+840*j) (hb : s.edge+840*n ≤ limit)
    (hc : ∀ i < n, PackedCounts.read words.1 words.2 (k+i) =
      (PsiBins.primes (g.a+840*(j+i)) (g.a+840*(j+(i+1)))).card)
    {xs : List PsiReplay.Event} (hr : PsiReplay.EventReady limit xs s.edge)
    (hs : PsiReplay.Valid s) {z : Result}
    (he : z = applyWindow g j k n words s xs)
    (chk : audit = true → PsiReplay.cellCheck s z.1) :
    z.1.edge = s.edge+840*n ∧ PsiReplay.Valid z.1 ∧
      PsiReplay.EventReady limit z.2 z.1.edge ∧ (audit = true → PsiReplay.Covered s z.1) := by
  subst z
  obtain ⟨v,ev⟩ := applyWindow_valid hg hj hn ha hb hc hr hs
  exact ⟨rfl, v, ev, fun aud x hx hy => PsiGrid.cell (by decide : 0<Q) hs.1 v.2 (chk aud) hx hy⟩

theorem walk_sound {g : Band} (hg : g.Valid) {words : ℕ × ℕ} {audit : Bool}
    (depth j k n limit : ℕ) (hj : j+n ≤ g.n) (hn : n ≤ 8192)
    {s : PsiReplay.State} (ha : s.edge = g.a+840*j) (hb : s.edge+840*n ≤ limit)
    (hc : ∀ i < n, PackedCounts.read words.1 words.2 (k+i) =
      (PsiBins.primes (g.a+840*(j+i)) (g.a+840*(j+(i+1)))).card)
    {xs : List PsiReplay.Event} (hr : PsiReplay.EventReady limit xs s.edge)
    (hs : PsiReplay.Valid s) {z : Result}
    (h : walk g words audit depth j k n (s,xs) = some z) :
    z.1.edge = s.edge+840*n ∧ PsiReplay.Valid z.1 ∧
      PsiReplay.EventReady limit z.2 z.1.edge ∧ (audit = true → PsiReplay.Covered s z.1) := by
  induction depth generalizing j k n s xs z with
  | zero =>
    simp only [walk] at h
    split at h
    · cases h
      exact walk_one hg j k n limit hj hn ha hb hc hr hs rfl (by assumption)
    · contradiction
  | succ depth ih =>
    simp only [walk] at h
    split at h
    · rename_i hpass
      cases h
      exact walk_one hg j k n limit hj hn ha hb hc hr hs rfl hpass.2
    · cases hleft : walk g words audit depth j k (n/2) (s,xs) with
      | none => simp [hleft] at h
      | some m =>
        simp only [hleft] at h
        obtain ⟨em,vm,evm,cm⟩ := ih j k (n/2) (by omega) (by omega)
          ha (by omega) (fun i hi => hc i (by omega)) hr hs hleft
        have hct i (hi : i < n-n/2) := hc (n/2+i) (by omega)
        obtain ⟨ez,vz,evz,cz⟩ := ih (j+n/2) (k+n/2) (n-n/2) (by omega) (by omega)
          (by omega) (by omega) (fun i hi => by simpa only [Nat.add_assoc] using hct i hi) evm vm h
        refine ⟨by omega,vz,evz,fun aud x hx hy => ?_⟩
        by_cases hm : x ≤ m.1.edge
        · exact cm aud x hx hm
        · exact cz aud x (le_of_not_ge hm) hy

def chunks (weight : ℕ → Bounds) (words : ℕ × ℕ) (audit : Bool) :
    ℕ → ℕ → ℕ → Result → Option Result
  | _, _, 0, z => some z
  | 0, _, _+1, _ => none
  | fuel+1, k, n+1, z => do
      let len := min (n+1) (max 1 (z.1.edge / 430080))
      let g := buildBand weight z.1.edge len
      let t ← walk g words audit 13 0 k len z
      chunks weight words audit fuel (k+len) (n+1-len) t

theorem chunks_sound {weight : ℕ → Bounds} (hw : PsiReplay.WeightCorrect weight)
    {words : ℕ × ℕ} {audit : Bool} (fuel k n start total limit : ℕ)
    (hn : k+n ≤ total) (ht : total ≤ 8192) (hstart : 0 < start) (hlimit : start+840*total ≤ limit)
    (hc : ∀ i < total, PackedCounts.read words.1 words.2 i =
      (PsiBins.primes (start+840*i) (start+840*(i+1))).card)
    {s : PsiReplay.State} (he : s.edge = start+840*k) {xs : List PsiReplay.Event}
    (hr : PsiReplay.EventReady limit xs s.edge) (hs : PsiReplay.Valid s)
    {z : Result} (h : chunks weight words audit fuel k n (s,xs) = some z) :
    z.1.edge = s.edge+840*n ∧ PsiReplay.Valid z.1 ∧
      (audit = true → 0 < n → PsiReplay.Covered s z.1) := by
  induction fuel generalizing k n s xs with
  | zero =>
    cases n with
    | zero =>
      cases h
      exact ⟨by simp, hs, by omega⟩
    | succ n => contradiction
  | succ fuel ih =>
    cases n with
    | zero =>
      cases h
      exact ⟨by simp, hs, by omega⟩
    | succ n =>
      let len := min (n+1) (max 1 (s.edge / 430080))
      let g := buildBand weight s.edge len
      have hl : 0<len ∧ len≤n+1 := ⟨Nat.lt_min.mpr ⟨by omega,by omega⟩,Nat.min_le_left ..⟩
      have hg : g.Valid := buildBand_valid hw _ _ (by omega)
      cases hwalk : walk g words audit 13 0 k len (s,xs) with
      | none =>
        change ((walk g words audit 13 0 k len (s,xs)).bind _) = some z at h
        simp [hwalk] at h
      | some m =>
        change ((walk g words audit 13 0 k len (s,xs)).bind _) = some z at h
        rw [hwalk] at h
        have hcs (i : ℕ) (hi : i < len) := hc (k+i) (by omega)
        obtain ⟨em,vm,evm,cm⟩ := walk_sound hg 13 0 k len limit (by simp [g,buildBand])
          (by omega) (by simp [g,buildBand]) (by omega)
          (fun i hi => by
            have h0 : g.a+840*(0+i) = start+840*(k+i) := by dsimp [g,buildBand]; omega
            have h1 : g.a+840*(0+(i+1)) = start+840*(k+i+1) := by dsimp [g,buildBand]; omega
            rw [h0,h1]
            exact hcs i hi) hr hs hwalk
        obtain ⟨ez,vz,cz⟩ := ih (k+len) (n+1-len) (by omega) (by omega) evm vm h
        refine ⟨by omega,vz,fun aud _ x hx hy => ?_⟩
        by_cases hm : x ≤ m.1.edge
        · exact cm aud x hx hm
        · have hpos : 0 < n+1-len := by
            by_contra! heq
            have hez : z.1.edge=m.1.edge := by omega
            rw [hez] at hy
            exact hm hy
          exact cz aud hpos x (le_of_not_ge hm) hy

end PsiWindow

namespace PsiWindowClaim

open PsiClaim PsiWindow PsiReplay PsiReducedLog

def run (j : ℕ) (words : ℕ × ℕ) (s : State) (n : ℕ) : Option State :=
  (chunks PsiNumeric.fastWeight words (decide (14 ≤ j)) n 0 n
    (s,PsiEventBlocks.slice j)).map Prod.fst

theorem block {j n : ℕ} (hj : j < 26) {s t : State} (ly : Layout j s n)
    (hs : Valid s) (hr : run j (WheelCounts.cells j) s n = some t) :
    Valid t ∧ (14 ≤ j → Covered s t) := by
  let w := WheelCounts.cells j
  have counts := counts_of_bytes (WheelCounts.start j) n w ly.fits
    (fun i hi => WheelCounts.cells_prime_cells j i hj hi)
  have hs0 : 210*WheelCounts.start j = s.edge := by
    rw [ly.begin_eq]
    unfold WheelCounts.start WheelCounts.width PsiEventBlocks.beginEdge
    omega
  rw [hs0] at counts
  obtain ⟨hstart,events⟩ : 0 < s.edge ∧ EventReady (PsiEventBlocks.endEdge j)
      (PsiEventBlocks.slice j) s.edge := by
    rw [ly.begin_eq]
    exact ⟨by unfold PsiEventBlocks.beginEdge; omega, PsiEventBlocks.slice_ready j hj⟩
  unfold run at hr
  cases hc : chunks PsiNumeric.fastWeight w (decide (14 ≤ j)) n 0 n (s,PsiEventBlocks.slice j) with
  | none =>
    change (chunks PsiNumeric.fastWeight w _ n 0 n _).map Prod.fst = some t at hr
    simp [hc] at hr
  | some z =>
    have hzt : z.1 = t := by
      change (chunks PsiNumeric.fastWeight w _ n 0 n _).map Prod.fst = some t at hr
      simpa only [hc, Option.map_some, Option.some.injEq] using hr
    obtain ⟨_,v,c⟩ := chunks_sound PsiNumeric.fastWeight_correct n 0 n s.edge n
      (PsiEventBlocks.endEdge j) (by omega) ly.fits hstart ly.end_eq.le
      (fun i hi => by simpa only [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] using counts i hi)
      (by simp) events hs hc
    rw [← hzt]
    exact ⟨v,fun ha => c (decide_eq_true ha) ly.positive⟩

end PsiWindowClaim

namespace PsiWindowClaim
open PsiClaim PsiReplay

def limits : ℕ → ℕ × ℕ
  | 0 => (144444045131776,144452635066368)
  | 1 => (29699059724611196,29700562839071374)
  | 2 => (59253461074562768,59255122666975734)
  | 3 => (88807100152346615,88808853064305347)
  | 4 => (118360971741676456,118362789213357993)
  | 5 => (147909205763657128,147911073393758260)
  | 6 => (177478354168714671,177480262990739233)
  | 7 => (207025722519762595,207027666357290423)
  | 8 => (236578291714818995,236580266106508558)
  | 9 => (266128780156905813,266130781717695712)
  | 10 => (295693320372766615,295695346478275106)
  | 11 => (325256342967073397,325258391497263044)
  | 12 => (354805614271680166,354807683442936392)
  | 13 => (384352291300764224,384354379663606051)
  | 14 => (413904724329024893,413906830648688200)
  | 15 => (443462682856491280,443464806042859516)
  | 16 => (473054108264568069,473056247431856001)
  | 17 => (502582661897350264,502584816197834466)
  | 18 => (532122416689033343,532124585390063908)
  | 19 => (561690401327890663,561692583803885089)
  | 20 => (591244140701571706,591246336385021028)
  | 21 => (620808887782575553,620811096197643364)
  | 22 => (650342856928075848,650345077577225252)
  | 23 => (679896987705803223,679899220161534840)
  | 24 => (709451391510581798,709453635393485134)
  | 25 => (739025324418728236,739027579400246928)
  | 26 => (768595676818919864,768597942576284935)
  | _ => (0,0)

abbrev state := point limits

end PsiWindowClaim

namespace PsiWindowClaim

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit0 : run 0 WheelCounts.cells0 ⟨33600,144444045131776,144452635066368⟩ 8192 =
    some ⟨6914880,29699059724611196,29700562839071374⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit1 : run 1 WheelCounts.cells1 ⟨6914880,29699059724611196,29700562839071374⟩ 8192 =
    some ⟨13796160,59253461074562768,59255122666975734⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit2 : run 2 WheelCounts.cells2 ⟨13796160,59253461074562768,59255122666975734⟩ 8192 =
    some ⟨20677440,88807100152346615,88808853064305347⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit3 : run 3 WheelCounts.cells3 ⟨20677440,88807100152346615,88808853064305347⟩ 8192 =
    some ⟨27558720,118360971741676456,118362789213357993⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit4 : run 4 WheelCounts.cells4 ⟨27558720,118360971741676456,118362789213357993⟩ 8192 =
    some ⟨34440000,147909205763657128,147911073393758260⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit5 : run 5 WheelCounts.cells5 ⟨34440000,147909205763657128,147911073393758260⟩ 8192 =
    some ⟨41321280,177478354168714671,177480262990739233⟩ := by decide +kernel

end PsiWindowClaim

namespace PsiWindowClaim

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit6 : run 6 WheelCounts.cells6 ⟨41321280,177478354168714671,177480262990739233⟩ 8192 =
    some ⟨48202560,207025722519762595,207027666357290423⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit7 : run 7 WheelCounts.cells7 ⟨48202560,207025722519762595,207027666357290423⟩ 8192 =
    some ⟨55083840,236578291714818995,236580266106508558⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit8 : run 8 WheelCounts.cells8 ⟨55083840,236578291714818995,236580266106508558⟩ 8192 =
    some ⟨61965120,266128780156905813,266130781717695712⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit9 : run 9 WheelCounts.cells9 ⟨61965120,266128780156905813,266130781717695712⟩ 8192 =
    some ⟨68846400,295693320372766615,295695346478275106⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit10 : run 10 WheelCounts.cells10 ⟨68846400,295693320372766615,295695346478275106⟩ 8192 =
    some ⟨75727680,325256342967073397,325258391497263044⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit11 : run 11 WheelCounts.cells11 ⟨75727680,325256342967073397,325258391497263044⟩ 8192 =
    some ⟨82608960,354805614271680166,354807683442936392⟩ := by decide +kernel

end PsiWindowClaim

namespace PsiWindowClaim

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit12 : run 12 WheelCounts.cells12 ⟨82608960,354805614271680166,354807683442936392⟩ 8192 =
    some ⟨89490240,384352291300764224,384354379663606051⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit13 : run 13 WheelCounts.cells13 ⟨89490240,384352291300764224,384354379663606051⟩ 8192 =
    some ⟨96371520,413904724329024893,413906830648688200⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit14 : run 14 WheelCounts.cells14 ⟨96371520,413904724329024893,413906830648688200⟩ 8192 =
    some ⟨103252800,443462682856491280,443464806042859516⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit15 : run 15 WheelCounts.cells15 ⟨103252800,443462682856491280,443464806042859516⟩ 8192 =
    some ⟨110134080,473054108264568069,473056247431856001⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit16 : run 16 WheelCounts.cells16 ⟨110134080,473054108264568069,473056247431856001⟩ 8192 =
    some ⟨117015360,502582661897350264,502584816197834466⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit17 : run 17 WheelCounts.cells17 ⟨117015360,502582661897350264,502584816197834466⟩ 8192 =
    some ⟨123896640,532122416689033343,532124585390063908⟩ := by decide +kernel

end PsiWindowClaim

namespace PsiWindowClaim

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit18 : run 18 WheelCounts.cells18 ⟨123896640,532122416689033343,532124585390063908⟩ 8192 =
    some ⟨130777920,561690401327890663,561692583803885089⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit19 : run 19 WheelCounts.cells19 ⟨130777920,561690401327890663,561692583803885089⟩ 8192 =
    some ⟨137659200,591244140701571706,591246336385021028⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit20 : run 20 WheelCounts.cells20 ⟨137659200,591244140701571706,591246336385021028⟩ 8192 =
    some ⟨144540480,620808887782575553,620811096197643364⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit21 : run 21 WheelCounts.cells21 ⟨144540480,620808887782575553,620811096197643364⟩ 8192 =
    some ⟨151421760,650342856928075848,650345077577225252⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit22 : run 22 WheelCounts.cells22 ⟨151421760,650342856928075848,650345077577225252⟩ 8192 =
    some ⟨158303040,679896987705803223,679899220161534840⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit23 : run 23 WheelCounts.cells23 ⟨158303040,679896987705803223,679899220161534840⟩ 8192 =
    some ⟨165184320,709451391510581798,709453635393485134⟩ := by decide +kernel

end PsiWindowClaim

namespace PsiWindowClaim

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit24 : run 24 WheelCounts.cells24 ⟨165184320,709451391510581798,709453635393485134⟩ 8192 =
    some ⟨172065600,739025324418728236,739027579400246928⟩ := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def audit25 : run 25 WheelCounts.cells25 ⟨172065600,739025324418728236,739027579400246928⟩ 8192 =
    some ⟨178946880,768595676818919864,768597942576284935⟩ := by decide +kernel





end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim







end PsiWindowClaim

namespace PsiWindowClaim



end PsiWindowClaim

namespace PsiWindowClaim

open PsiClaim PsiReplay

theorem checked : ∀ j<26, run j (WheelCounts.cells j) (state j) (cellsIn j) = some (state (j+1))
  | 0, _ => audit0
  | 1, _ => audit1
  | 2, _ => audit2
  | 3, _ => audit3
  | 4, _ => audit4
  | 5, _ => audit5
  | 6, _ => audit6
  | 7, _ => audit7
  | 8, _ => audit8
  | 9, _ => audit9
  | 10, _ => audit10
  | 11, _ => audit11
  | 12, _ => audit12
  | 13, _ => audit13
  | 14, _ => audit14
  | 15, _ => audit15
  | 16, _ => audit16
  | 17, _ => audit17
  | 18, _ => audit18
  | 19, _ => audit19
  | 20, _ => audit20
  | 21, _ => audit21
  | 22, _ => audit22
  | 23, _ => audit23
  | 24, _ => audit24
  | 25, _ => audit25
  | _+26, h => by omega

theorem covered : Covered (state 14) (state 26) := by
  have h := chain (points := state) (n := 26) seed_valid fun j hj hs =>
    block hj (point_layout limits j (by omega)) hs (checked j hj)
  exact h.2 (by decide)

end PsiWindowClaim

theorem Conjectures.Cuts.Taskd82cb4f27d701345250919a6 : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ √((10 : ℝ) ^ (8 : ℕ) * ((3 : ℝ) * (10 : ℝ) ^ (8 : ℕ))) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hy
  apply PsiWindowClaim.covered x
  · refine le_trans ?_ hx
    have hl : (PsiWindowClaim.state 14).edge ≤ 100000000 := by decide
    norm_num
    exact_mod_cast hl
  · refine hy.trans ?_
    have hu : Real.sqrt ((10 : ℝ)^8 * (3 * (10 : ℝ)^8)) ≤ (178946880 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    refine hu.trans ?_
    exact_mod_cast (show 178946880 ≤ (PsiWindowClaim.state 26).edge by decide)
