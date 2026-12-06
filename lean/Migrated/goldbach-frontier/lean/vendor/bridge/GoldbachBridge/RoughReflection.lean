import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mark a removed integer by its least prime factor. All gates are used on
integers greater than one in the number-theoretic application. -/
namespace GoldbachBridge.RoughReflection

open Finset

def gate (y n : ℕ) : ℤ := if y ≤ n.minFac then 1 else 0

def primeHit (z n : ℕ) : ℤ := if z ≤ n.minFac ∧ n.Prime then 1 else 0

def compHit (z n : ℕ) : ℤ := if z ≤ n.minFac ∧ ¬n.Prime then 1 else 0

def signAt (z n : ℕ) : ℤ := primeHit z n - compHit z n

def excess (s : Finset ℕ) (N z y : ℕ) : ℤ :=
  ∑ m ∈ s, signAt z m * gate y (N - m)

def loss (s : Finset ℕ) (N z a b : ℕ) : ℤ :=
  ∑ m ∈ s, if a ≤ (N - m).minFac ∧ (N - m).minFac < b then signAt z m else 0

private theorem gate_split (z n : ℕ) : gate z n = primeHit z n + compHit z n := by
  by_cases h : z ≤ n.minFac <;> by_cases h' : n.Prime <;>
    simp [gate, primeHit, compHit, h, h']

/-- A surviving composite strictly below the cube is a semiprime; squares qualify. -/
theorem prime_or_two {z n : ℕ} (hn : 1 < n) (hc : n < z ^ 3) (hr : z ≤ n.minFac) :
    n.Prime ∨ ∃ p q, p.Prime ∧ q.Prime ∧ z ≤ p ∧ z ≤ q ∧ p * q = n := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  right
  have hp := Nat.minFac_prime (n := n) (by omega)
  obtain ⟨q, he⟩ := Nat.minFac_dvd n
  have hq : 1 < q := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · simp [h] at he
      omega
    · have hn' : n = n.minFac := by simpa [h] using he
      exact hprime (hn' ▸ hp)
  have hqn : q ∣ n := ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩
  have hqmin := Nat.minFac_prime (n := q) (by omega)
  have hqrough := hr.trans (Nat.minFac_le_of_dvd hqmin.two_le ((Nat.minFac_dvd q).trans hqn))
  have hqp : q.Prime := by
    by_contra h
    have hs : z ^ 2 ≤ q := (Nat.pow_le_pow_left hqrough 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    have hh := Nat.mul_le_mul hr hs
    have hcube : z * z ^ 2 = z ^ 3 := by ring
    rw [hcube, ← he] at hh
    omega
  exact ⟨n.minFac, q, hp, hqp, hr, hr.trans (Nat.minFac_le_of_dvd hqp.two_le hqn), he.symm⟩

/-- A least factor below the upper cutoff explicitly exhibits the composite.
Its cofactor has no prime factor smaller than the mark. -/
theorem marked_composite {a b n : ℕ} (hn : 1 < n) (hb : b ≤ n)
    (hlo : a ≤ n.minFac) (hhi : n.minFac < b) :
    ∃ r k, r.Prime ∧ a ≤ r ∧ r < b ∧ 1 < k ∧ r ≤ k.minFac ∧ r * k = n := by
  have hp := Nat.minFac_prime (n := n) (by omega)
  obtain ⟨k, he⟩ := Nat.minFac_dvd n
  have hk : 1 < k := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h] at he <;> omega
  have hkn : k ∣ n := ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩
  have hpk := Nat.minFac_prime (n := k) (by omega)
  exact ⟨n.minFac, k, hp, hlo, hhi, hk,
    Nat.minFac_le_of_dvd hpk.two_le ((Nat.minFac_dvd k).trans hkn), he.symm⟩

/-- Exact least-factor partition, with both cutoffs rounded upwards by the caller. -/
theorem excess_sub (s : Finset ℕ) (N z a b : ℕ) (hab : a ≤ b) :
    excess s N z a - excess s N z b = loss s N z a b := by
  rw [excess, excess, loss, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases ha : a ≤ (N - m).minFac <;> by_cases hb : b ≤ (N - m).minFac <;>
    simp_all [gate]
  omega

theorem loss_add (s : Finset ℕ) (N z a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    loss s N z a c = loss s N z a b + loss s N z b c := by
  rw [← excess_sub s N z a c (hab.trans hbc), ← excess_sub s N z a b hab,
    ← excess_sub s N z b c hbc]
  ring

private theorem mixed_cancel (s : Finset ℕ) (N z : ℕ)
    (hs : ∀ m ∈ s, m ≤ N ∧ N - m ∈ s) :
    (∑ m ∈ s, primeHit z m * compHit z (N - m)) =
    ∑ m ∈ s, compHit z m * primeHit z (N - m) := by
  have inv : ∀ m ∈ s, N - (N - m) = m := by
    intro m hm
    have := (hs m hm).1
    omega
  apply Finset.sum_nbij' (fun m ↦ N - m) (fun m ↦ N - m)
      (fun m hm ↦ (hs m hm).2) (fun m hm ↦ (hs m hm).2) inv inv
  intro m hm
  rw [inv m hm, mul_comm]

/-- The mixed prime/composite orientations cancel under the same reflection. -/
theorem endpoint (s : Finset ℕ) (N z : ℕ) (hs : ∀ m ∈ s, m ≤ N ∧ N - m ∈ s) :
    excess s N z z = (∑ m ∈ s, primeHit z m * primeHit z (N - m)) -
      ∑ m ∈ s, compHit z m * compHit z (N - m) := by
  unfold excess signAt
  simp_rw [gate_split, sub_mul, mul_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [mixed_cancel s N z hs]
  ring

/-- Strict domination of the composite-only loss gives actual primality witnesses. -/
theorem goldbach_of_loss_lt (s : Finset ℕ) (N z y : ℕ)
    (hs : ∀ m ∈ s, m ≤ N ∧ N - m ∈ s) (hy : y ≤ z)
    (h : loss s N z y z < excess s N z y) :
    ∃ p q : ℕ, p ∈ s ∧ q ∈ s ∧ p.Prime ∧ q.Prime ∧ p + q = N := by
  have hdiff := excess_sub s N z y z hy
  have hpos : 0 < excess s N z z := by omega
  rw [endpoint s N z hs] at hpos
  have hnn : 0 ≤ ∑ m ∈ s, compHit z m * compHit z (N - m) := by
    apply Finset.sum_nonneg
    intro m _
    unfold compHit
    split <;> split <;> decide
  by_contra! hnone
  have hzero : (∑ m ∈ s, primeHit z m * primeHit z (N - m)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hmem := (hs m hm).2
    have heq := Nat.add_sub_of_le (hs m hm).1
    by_cases hp : m.Prime
    · have hq : ¬ (N - m).Prime := by
        intro hq
        exact hnone m (N - m) hm hmem hp hq heq
      simp [primeHit, hq]
    · simp [primeHit, hp]
  omega

/-- Central third, inclusive at both endpoints. -/
def central (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun m ↦ N ≤ 3 * m ∧ 3 * m ≤ 2 * N)

theorem central_reflect (N m : ℕ) (h : m ∈ central N) :
    m ≤ N ∧ N - m ∈ central N := by
  simp only [central, Finset.mem_filter, Finset.mem_range] at h ⊢
  omega

/-- Check the actual real-valued budgets on three consecutive least-factor
bands. The output is a pair of primes in the central third. -/
theorem three_band_goldbach {N y v w z : ℕ} {U : ℝ} (hU : 0 < U)
    (hyv : y ≤ v) (hvw : v ≤ w) (hwz : w ≤ z)
    (hstart : (6 / 5 : ℝ) * U ≤ (excess (central N) N z y : ℝ))
    (hfirst : (loss (central N) N z y v : ℝ) ≤ (7 / 16 : ℝ) * U)
    (hmid : (loss (central N) N z v w : ℝ) ≤ (7 / 16 : ℝ) * U)
    (hlast : (loss (central N) N z w z : ℝ) ≤ (9 / 40 : ℝ) * U) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p + q = N := by
  apply goldbach_of_loss_lt (central N) N z y (central_reflect N) (hyv.trans (hvw.trans hwz))
  rw [loss_add _ _ _ _ v _ hyv (hvw.trans hwz), loss_add _ _ _ _ w _ hvw hwz]
  exact_mod_cast (show (loss (central N) N z y v : ℝ) +
    ((loss (central N) N z v w : ℝ) + (loss (central N) N z w z : ℝ))
      < (excess (central N) N z y : ℝ) by linarith)

/-- The contribution left for a pointwise estimate after bounding high multiplicities. -/
def kept (s : Finset ℕ) (N z a b k : ℕ) : ℤ :=
  ∑ m ∈ s, if a ≤ (N - m).minFac ∧ (N - m).minFac < b ∧
    (N - m).primeFactorsList.length ≤ k then signAt z m else 0

def discarded (s : Finset ℕ) (N z a b k : ℕ) : ℤ :=
  ∑ m ∈ s, if a ≤ (N - m).minFac ∧ (N - m).minFac < b ∧
    k < (N - m).primeFactorsList.length then |signAt z m| else 0

theorem loss_le_kept_add (s : Finset ℕ) (N z a b k : ℕ) :
    loss s N z a b ≤ kept s N z a b k + discarded s N z a b k := by
  rw [loss, kept, discarded, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  by_cases ha : a ≤ (N - m).minFac <;> by_cases hb : (N - m).minFac < b <;>
    by_cases hk : (N - m).primeFactorsList.length ≤ k <;>
    simp [ha, hb, hk, Nat.lt_of_not_ge, le_abs_self]
  split <;> simp [abs_nonneg]

/-- The mass and chamber estimate used after taking logarithms of the factors. -/
theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := ht a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ t i := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg hs
    rw [Finset.sum_insert has, Finset.prod_insert has]
    calc
      _ ≤ (1 + t a) * (1 + ∑ i ∈ s, t i) := by nlinarith [mul_nonneg ha hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by linarith)

/-- A denominator bound uniform on the ordered simplex of prime-factor exponents. -/
theorem chamber_denominator {ι : Type*} (s : Finset ι) (t : ι → ℝ) (u c : ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hmax : ∀ i ∈ s, t i ≤ c) (hu : 0 ≤ u)
    (hsum : ∑ i ∈ s, t i = u - s.card) :
    u * (1 + (u - s.card)) ≤ (s.card * (1 + c)) * ∏ i ∈ s, (1 + t i) := by
  have htotal := Finset.sum_nonneg ht
  have hle := Finset.sum_le_sum hmax
  simp only [Finset.sum_const, nsmul_eq_mul] at hle
  have hfirst : u ≤ (s.card : ℝ) * (1 + c) := by nlinarith
  have hsecond := one_add_sum_le_prod s t ht
  rw [hsum] at hsecond htotal
  exact mul_le_mul hfirst hsecond (by linarith) (hu.trans hfirst)

/-- Numerical part of the analytic shell bound, with no floating-point arithmetic. -/
noncomputable def shellBound (j : ℕ) (u : ℝ) : ℝ :=
  8 * u * j / (1 + u - j) * (u - j) ^ (j - 1) /
    (((j-1).factorial : ℝ) * (j.factorial : ℝ))

theorem discarded_budget :
    shellBound 6 8 = 32/675 ∧ shellBound 7 8 = 1/16200 ∧ shellBound 5 6 = 1/24 ∧
    shellBound 6 8 + shellBound 7 8 + shellBound 5 6 = 361/4050 ∧
    (361/4050 : ℝ) < 9/100 := by
  norm_num [shellBound, Nat.factorial]

theorem terminal_budget :
    18 / (999 : ℝ) + shellBound 3 (1000/333) < 19/1000 := by
  norm_num [shellBound, Nat.factorial]

private theorem pow_length_le_prod (z : ℕ) (l : List ℕ) (h : ∀ p ∈ l, z ≤ p) :
    z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simpa [pow_succ, Nat.mul_comm] using
      Nat.mul_le_mul (h p (by simp)) (ih (fun q hq ↦ h q (by simp [hq])))

theorem rough_factor_length_lt {n z j : ℕ} (hz : 0 < z) (hn : n ≠ 0)
    (hrough : z ≤ n.minFac) (hsize : n < z ^ j) : n.primeFactorsList.length < j := by
  have hh := pow_length_le_prod z n.primeFactorsList (fun p hp ↦
    hrough.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)))
  rw [Nat.prod_primeFactorsList hn] at hh
  by_contra! h
  exact (Nat.not_le_of_gt hsize) ((Nat.pow_le_pow_right hz h).trans hh)

/-- The interval removed at the top gives a fixed exponent saving for a
cube-root divisor test in the GRH progression estimate. -/
theorem cube_root_row_exponent :
    (1 + 333/1000 : ℝ) / 2 + 1/3 = 1 - 1/6000 ∧
    ((1 : ℝ) - 333/1000) / 2 = 667/2000 := by norm_num

/-- Finite summation step for tests of residues. Each row may use its own
coefficient of absolute value at most one in each residue class. -/
theorem periodic_test_bound {ι κ : Type*} (r : Finset ι) (c : Finset κ)
    (f e : ι → κ → ℝ) (B : ι → ℝ)
    (hf : ∀ i ∈ r, ∀ a ∈ c, |f i a| ≤ 1)
    (he : ∀ i ∈ r, ∀ a ∈ c, |e i a| ≤ B i) :
    |∑ i ∈ r, ∑ a ∈ c, f i a * e i a| ≤ ∑ i ∈ r, c.card * B i := by
  calc
    _ ≤ ∑ i ∈ r, |∑ a ∈ c, f i a * e i a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ a ∈ c, |f i a * e i a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ c, B i := by
          apply Finset.sum_le_sum
          intro a ha
          rw [abs_mul]
          calc
            _ ≤ 1 * |e i a| := mul_le_mul_of_nonneg_right (hf i hi a ha) (abs_nonneg _)
            _ ≤ _ := by simpa using he i hi a ha
        _ = _ := by simp [nsmul_eq_mul]

/-- Three bounds on the surviving factor counts give central Goldbach witnesses.
The last two inequalities are obtained in the note by upper-bound sieving. -/
theorem goldbach_of_trimmed_bands {N y v w t z : ℕ} {U : ℝ} (hU : 0 < U)
    (hyv : y ≤ v) (hvw : v ≤ w) (hwt : w ≤ t) (htz : t ≤ z)
    (hstart : (6 / 5 : ℝ) * U ≤ (excess (central N) N z y : ℝ))
    (hfirst : (kept (central N) N z y v 5 : ℝ) ≤ (7 / 16 : ℝ) * U)
    (hmid : (kept (central N) N z v w 4 : ℝ) ≤ (7 / 16 : ℝ) * U)
    (hlast : (kept (central N) N z w t 3 : ℝ) ≤ (1 / 5 : ℝ) * U)
    (htail : ((discarded (central N) N z y v 5 + discarded (central N) N z v w 4 +
      discarded (central N) N z w t 3 : ℤ) : ℝ) ≤ (9 / 100 : ℝ) * U)
    (hend : (loss (central N) N z t z : ℝ) ≤ (1 / 50 : ℝ) * U) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p + q = N := by
  have hwz := hwt.trans htz
  apply goldbach_of_loss_lt (central N) N z y (central_reflect N) (hyv.trans (hvw.trans hwz))
  rw [loss_add _ _ _ _ v _ hyv (hvw.trans hwz), loss_add _ _ _ _ w _ hvw hwz,
    loss_add _ _ _ _ t _ hwt htz]
  have hr (a b k : ℕ) : (loss (central N) N z a b : ℝ) ≤
      (kept (central N) N z a b k : ℝ) + (discarded (central N) N z a b k : ℝ) := by
    exact_mod_cast loss_le_kept_add (central N) N z a b k
  push_cast at htail
  exact_mod_cast (show (loss (central N) N z y v : ℝ) +
    ((loss (central N) N z v w : ℝ) + ((loss (central N) N z w t : ℝ) +
      (loss (central N) N z t z : ℝ))) < (excess (central N) N z y : ℝ) by
    linarith [hr y v 5, hr v w 4, hr w t 3])

end GoldbachBridge.RoughReflection
