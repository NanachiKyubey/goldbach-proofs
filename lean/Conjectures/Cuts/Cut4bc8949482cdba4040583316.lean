import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic

-- child 1 zh: 内带（p^5 ≤ x^6）中小于等于 x 的素数部分：低频模质量至多为 3/50 的预算。
-- child 1 en: Inner band (p^5 <= x^6), primes at most x: the low-frequency mode mass is at most 3/50 of the budget.
-- child 2 zh: 内带（p^5 ≤ x^6）中大于 x 的素数部分：低频模质量至多为 3/50 的预算。
-- child 2 en: Inner band (p^5 <= x^6), primes above x: the low-frequency mode mass is at most 3/50 of the budget.

theorem Conjectures.Cuts.Cut4bc8949482cdba4040583316
    (h₁ :       let block := fun x : ℕ => Finset.Ioc x (2*x);
      let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ);
      let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a);
      let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301);
      let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301);
      let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p;
      let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p;
      let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k));
      let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ);
      ∃ X : ℕ, ∀ x ≥ X,
        (∑ p ∈ primes x, (if p^5 ≤ x^6 ∧ p ≤ x then part 1 x p true else 0)) ≤ (3 / 50 : ℝ) * budget x)
    (h₂ :       let block := fun x : ℕ => Finset.Ioc x (2*x);
      let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ);
      let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a);
      let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301);
      let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301);
      let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p;
      let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p;
      let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k));
      let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ);
      ∃ X : ℕ, ∀ x ≥ X,
        (∑ p ∈ primes x, (if p^5 ≤ x^6 ∧ x < p then part 1 x p true else 0)) ≤ (3 / 50 : ℝ) * budget x) :
    (      let block := fun x : ℕ => Finset.Ioc x (2*x);
      let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ);
      let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a);
      let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301);
      let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301);
      let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p;
      let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p;
      let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k));
      let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ);
      ∃ X : ℕ, ∀ x ≥ X, (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3 / 25 : ℝ) * budget x)  := by
  intro block budget roots primes window angle coef freqs part
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx
  have h₁' := hX₁ x (le_trans (le_max_left X₁ X₂) hx)
  have h₂' := hX₂ x (le_trans (le_max_right X₁ X₂) hx)
  calc (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true)
      = ∑ p ∈ primes x, (if p^5 ≤ x^6 then part 1 x p true else 0) := by
        rw [Finset.sum_filter (p := fun p : ℕ => p^5 ≤ x^6) (f := fun p => part 1 x p true)]
    _ = (∑ p ∈ primes x, (if p^5 ≤ x^6 ∧ p ≤ x then part 1 x p true else 0)) +
        (∑ p ∈ primes x, (if p^5 ≤ x^6 ∧ x < p then part 1 x p true else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by
        by_cases h1 : p^5 ≤ x^6
        · by_cases h2 : p ≤ x
          · have h3 : ¬ (x < p) := by omega
            simp [h1, h2, h3]
          · have h3 : x < p := by omega
            simp [h1, h2, h3]
        · simp [h1])
    _ ≤ (3 / 50 : ℝ) * budget x + (3 / 50 : ℝ) * budget x := add_le_add h₁' h₂'
    _ = (3 / 25 : ℝ) * budget x := by ring
