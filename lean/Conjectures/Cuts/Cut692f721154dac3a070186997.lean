import Mathlib

-- child 1 zh: 模 4 余 3 的素数 p 满足 r^2 + 1 模 p 无解。
-- child 1 en: Primes p congruent to 3 mod 4 have no roots for r^2 + 1 modulo p.
-- child 2 zh: 在 p ≡ 1 (mod 4) 的分裂素数上控制 p^5 ≤ x^6 段的带符号低频和。
-- child 2 en: Bound the signed low-mode sum over split primes p ≡ 1 (mod 4) with p^5 ≤ x^6.

theorem Conjectures.Cuts.Cut692f721154dac3a070186997
    (h₁ : ∀ (p : ℕ), Nat.Prime p → p % 4 = 3 →
      (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1) = ∅)
    (h₂ : let block := fun x : ℕ => Finset.Ioc x (2 * x);
      let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ);
      let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r ^ 2 + a);
      let primes := fun x : ℕ => (Finset.Ioc x ((2 * x) ^ 2 + 1)).filter
        (fun p => Nat.Prime p ∧ p ^ 100000 ≤ (2 * x) ^ 132301);
      let window := fun x p : ℕ => (block x).filter (fun n => p ^ 100000 ≤ n ^ 132301);
      let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p;
      let coef := fun a x p k : ℕ =>
        (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p;
      let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter
        (fun k => if low then min k (p - k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p - k));
      let part := fun (a x p : ℕ) (low : Bool) =>
        (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ);
      ∃ X : ℕ, ∀ x ≥ X,
        (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6 ∧ p % 4 = 1), part 1 x p true) ≤
          (3 / 25 : ℝ) * budget x) :
    (let block := fun x : ℕ => Finset.Ioc x (2*x); let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ); let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a); let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301); let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301); let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p; let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p; let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k)); let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ); ∃ X : ℕ, ∀ x ≥ X, (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3/25 : ℝ)*budget x) := by
  dsimp only
  dsimp only at h₂
  obtain ⟨X, hX⟩ := h₂
  refine ⟨max 2 X, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left 2 X) hx
  have hxX : X ≤ x := le_trans (le_max_right 2 X) hx
  let primes := fun x : ℕ => (Finset.Ioc x ((2 * x) ^ 2 + 1)).filter
    (fun p => Nat.Prime p ∧ p ^ 100000 ≤ (2 * x) ^ 132301)
  let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r ^ 2 + a)
  let block := fun x : ℕ => Finset.Ioc x (2 * x)
  let window := fun x p : ℕ => (block x).filter (fun n => p ^ 100000 ≤ n ^ 132301)
  let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p
  let coef := fun a x p k : ℕ =>
    (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p
  let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter
    (fun k => if low then min k (p - k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p - k))
  let part := fun (a x p : ℕ) (low : Bool) =>
    (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ)
  have hsplit :
      (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6), part 1 x p true) =
      (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6 ∧ p % 4 = 1), part 1 x p true) +
      (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6 ∧ p % 4 ≠ 1), part 1 x p true) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((primes x).filter (fun p => p ^ 5 ≤ x ^ 6))
      (fun p => p % 4 = 1)]
    congr 1
    · congr 1
      ext p
      simp only [Finset.mem_filter, and_assoc]
    · congr 1
      ext p
      simp only [Finset.mem_filter, and_assoc]
  have hzero : (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6 ∧ p % 4 ≠ 1),
      part 1 x p true) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpMem : p ∈ primes x := (Finset.mem_filter.mp hp).1
    have hpIoc := (Finset.mem_filter.mp hpMem).1
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpMem).2.1
    have hpNot1 : p % 4 ≠ 1 := (Finset.mem_filter.mp hp).2.2
    have hpgt2 : 2 < p := lt_of_le_of_lt hx2 (Finset.mem_Ioc.mp hpIoc).1
    have hpOdd : p % 2 = 1 := hpPrime.eq_two_or_odd.resolve_left (by omega)
    have hpMod4 : p % 4 = 3 := by omega
    have hroots : roots 1 p = ∅ := h₁ p hpPrime hpMod4
    simp [part, coef, hroots]
  have hmain := hX x hxX
  change (∑ p ∈ (primes x).filter (fun p => p ^ 5 ≤ x ^ 6), part 1 x p true) ≤
    (3 / 25 : ℝ) * ((x : ℝ) * Real.log (x : ℝ))
  rw [hsplit, hzero, add_zero]
  exact hmain
