import Mathlib
import Conjectures.QuadraticPrimes.ResidueInvariance
import Conjectures.QuadraticPrimes.LeventRootPhaseReality
import Conjectures.QuadraticPrimes.LeventLowModeEnergy
import Conjectures.QuadraticPrimes.LeventIncompletePhaseBound

-- child 1 zh: 偶尺度情形。存在阈值 X，使每个不小于 X 的偶数 x 上，p 的五次方不超过 x 的六次方的低频和不超过预算的 3/25。
-- child 1 en: Even-scale case. There is a threshold X such that for every even x at least X the low-mode sum over primes with p to the fifth at most x to the sixth is at most three twenty-fifths of the budget.
-- child 2 zh: 奇尺度情形。存在阈值 X，使每个不小于 X 的奇数 x 上，同一低频和不超过预算的 3/25。
-- child 2 en: Odd-scale case. There is a threshold X such that for every odd x at least X the same low-mode sum is at most three twenty-fifths of the budget.
-- 组合理由：两个前提按尺度 x 的奇偶划分，互斥且覆盖全部自然数；取两个阈值中的较大者即可。
-- Composition: the two premises split the scale x by parity, are exclusive and cover every natural number; the larger of the two thresholds works.

theorem Conjectures.Cuts.Cut9e18f503540e983af96609f6
    (h₁ : let block := fun x : ℕ => Finset.Ioc x (2*x); let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ); let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a); let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301); let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301); let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p; let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p; let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k)); let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ); ∃ X : ℕ, ∀ x ≥ X, Even x → (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3/25 : ℝ)*budget x)
    (h₂ : let block := fun x : ℕ => Finset.Ioc x (2*x); let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ); let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a); let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301); let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301); let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p; let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p; let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k)); let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ); ∃ X : ℕ, ∀ x ≥ X, Odd x → (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3/25 : ℝ)*budget x) :
    (let block := fun x : ℕ => Finset.Ioc x (2*x); let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ); let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a); let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301); let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301); let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p; let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p; let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k)); let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ); ∃ X : ℕ, ∀ x ≥ X, (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3/25 : ℝ)*budget x) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨X1, h1⟩ := h₁
  obtain ⟨X2, h2⟩ := h₂
  refine ⟨max X1 X2, ?_⟩
  intro x hx
  rcases Nat.even_or_odd x with hxe | hxo
  · exact h1 x (le_trans (le_max_left _ _) hx) hxe
  · exact h2 x (le_trans (le_max_right _ _) hx) hxo
