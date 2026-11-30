import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Cut7cd38d360e73421f73a4bbfb :
    (∀ X : ℕ, Odd X → ∀ w : ℕ → ℕ → ℝ,
      let I := Finset.Ioc X (2 * X)
      let primes := (Nat.primesLE ((2 * X) ^ 2 + 1)).filter (fun p => X < p)
      let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
      let ok := fun n p : ℕ => p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23
      (∑ n ∈ I, ∑ p ∈ (n ^ 2 + 1).primeFactors with X < p ∧ ok n p, w n p) =
        ∑ p ∈ primes, ∑ r ∈ roots p, ∑ n ∈ I with n % p = r ∧ ok n p, w n p) →
    (∃ T : ℕ, ∀ X ≥ T, Odd X →
      let I := Finset.Ioc X (2 * X)
      let primes := (Nat.primesLE ((2 * X) ^ 2 + 1)).filter (fun p => X < p)
      let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
      let ok := fun n p : ℕ => p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23
      let liftRoot := fun p r : ℕ => if X < r then r else r + p
      let w := fun n p : ℕ => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)
      (∑ p ∈ primes, ∑ r ∈ roots p,
        if liftRoot p r ∈ I ∧ ok (liftRoot p r) p then w (liftRoot p r) p else 0) ≤ (46 / 100 : ℝ) * (X : ℝ) * Real.log (X : ℝ)) →
    have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => ↑((x1 ^ (2 : ℕ) + (1 : ℕ)).factorization x2) * Real.log ↑x2; have x2 : ℕ → Bool → ℝ := fun (x2 : ℕ) (x3 : Bool) => ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), {x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ if x3 = Bool.true then x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ) else x4 ^ (23 : ℕ) < x5 ^ (20 : ℕ)}.sum (x1 x4); ∃ (x3 : ℕ), ∀ x4 ≥ x3, Odd x4 → x2 x4 Bool.true ≤ (46 / 100 : ℝ) * ↑x4 * Real.log ↑x4 := by
  intro regroup estimate
  obtain ⟨T, bound⟩ := estimate
  refine ⟨T, ?_⟩
  intro X hX hodd
  let I := Finset.Ioc X (2 * X)
  let primes := (Nat.primesLE ((2 * X) ^ 2 + 1)).filter (fun p => X < p)
  let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
  let ok := fun n p : ℕ => p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23
  let liftRoot := fun p r : ℕ => if X < r then r else r + p
  let w := fun n p : ℕ => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)
  have turn (p r : ℕ) (hr : r < p) : (r + p) % p = r := by
    simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hr]
  have remainder (p r : ℕ) (hr : r < p) : liftRoot p r % p = r := by
    by_cases h : X < r
    · simpa only [liftRoot, if_pos h] using (Nat.mod_eq_of_lt hr)
    · simpa only [liftRoot, if_neg h] using (turn p r hr)
  have uniqueLift (p r n : ℕ) (hp : X < p) (hn : n ∈ I) (he : n % p = r) :
      n = liftRoot p r := by
    have nh : X < n ∧ n ≤ 2 * X := Finset.mem_Ioc.mp hn
    obtain ⟨hl, hu⟩ := nh
    by_cases h : n < p
    · have e : n = r := (Nat.mod_eq_of_lt h).symm.trans he
      have hxr : X < r := by omega
      simpa only [liftRoot, if_pos hxr] using e
    · have sm : n - p < p := by omega
      have er : n % p = n - p := calc
        n % p = (n - p + p) % p := congrArg (fun a : ℕ => a % p) (show n = n - p + p by omega)
        _ = n - p := turn p (n - p) sm
      have hxr : ¬ X < r := by omega
      simp only [liftRoot, if_neg hxr]
      omega
  have fiber (p r : ℕ) (hp : X < p) (hr : r < p) :
      (∑ n ∈ I with n % p = r ∧ ok n p, w n p) =
        if liftRoot p r ∈ I ∧ ok (liftRoot p r) p then w (liftRoot p r) p else 0 := by
    by_cases h : liftRoot p r ∈ I ∧ ok (liftRoot p r) p
    · have single : (I.filter fun n => n % p = r ∧ ok n p) = {liftRoot p r} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hn, he, _⟩
          exact uniqueLift p r n hp hn he
        · rintro rfl
          exact ⟨h.1, remainder p r hr, h.2⟩
      simp only [if_pos h, single, Finset.sum_singleton]
    · have empty : (I.filter fun n => n % p = r ∧ ok n p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hin, he, hok⟩ := Finset.mem_filter.mp hn
        have e := uniqueLift p r n hp hin he
        exact h ⟨e ▸ hin, e ▸ hok⟩
      simp only [if_neg h, empty, Finset.sum_empty]
  change (∑ n ∈ I, ∑ p ∈ (n ^ 2 + 1).primeFactors with X < p ∧ ok n p, w n p) ≤ (46 / 100 : ℝ) * (X : ℝ) * Real.log (X : ℝ)
  calc
    _ = ∑ p ∈ primes, ∑ r ∈ roots p, ∑ n ∈ I with n % p = r ∧ ok n p, w n p := regroup X hodd w
    _ = ∑ p ∈ primes, ∑ r ∈ roots p,
      if liftRoot p r ∈ I ∧ ok (liftRoot p r) p then w (liftRoot p r) p else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro r hr
        exact fiber p r (Finset.mem_filter.mp hp).2 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ ≤ _ := bound X hX hodd
