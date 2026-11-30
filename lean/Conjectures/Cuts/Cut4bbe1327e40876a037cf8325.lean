import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic

-- child 1 zh: 外带（x^6 < p^5）中 p ≤ 2*x 的一半：低频模质量至多为 1/25 的预算。
-- child 1 en: Lower half of the outer band (x^6 < p^5) with p <= 2*x: the low-frequency mode mass is at most 1/25 of the budget.
-- child 2 zh: 外带（x^6 < p^5）中 2*x < p 的一半：低频模质量至多为 1/25 的预算。
-- child 2 en: Upper half of the outer band (x^6 < p^5) with 2*x < p: the low-frequency mode mass is at most 1/25 of the budget.

theorem Conjectures.Cuts.Cut4bbe1327e40876a037cf8325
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
        (∑ p ∈ primes x, (if x^6 < p^5 ∧ p ≤ 2*x then part 1 x p true else 0)) ≤ (1 / 25 : ℝ) * budget x)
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
        (∑ p ∈ primes x, (if x^6 < p^5 ∧ 2*x < p then part 1 x p true else 0)) ≤ (1 / 25 : ℝ) * budget x) :
    (      let block := fun x : ℕ => Finset.Ioc x (2*x);
      let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ);
      let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a);
      let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301);
      let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301);
      let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p;
      let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p;
      let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k));
      let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ);
      ∃ X : ℕ, ∀ x ≥ X,
        (∑ p ∈ (primes x).filter (fun p => x^6 < p^5), part 1 x p true) ≤ (2 / 25 : ℝ) * budget x) := by
  intro block budget roots primes window angle coef freqs part
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx
  have h₁' := hX₁ x (le_trans (le_max_left X₁ X₂) hx)
  have h₂' := hX₂ x (le_trans (le_max_right X₁ X₂) hx)
  calc (∑ p ∈ (primes x).filter (fun p => x^6 < p^5), part 1 x p true)
      = ∑ p ∈ primes x, (if x^6 < p^5 then part 1 x p true else 0) := by
        rw [Finset.sum_filter (p := fun p : ℕ => x^6 < p^5) (f := fun p => part 1 x p true)]
    _ = (∑ p ∈ primes x, (if x^6 < p^5 ∧ p ≤ 2*x then part 1 x p true else 0)) +
        (∑ p ∈ primes x, (if x^6 < p^5 ∧ 2*x < p then part 1 x p true else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by
        by_cases h1 : x^6 < p^5
        · by_cases h2 : p ≤ 2*x
          · have h3 : ¬ (2*x < p) := by omega
            simp [h1, h2, h3]
          · have h3 : 2*x < p := by omega
            simp [h1, h2, h3]
        · simp [h1])
    _ ≤ (1 / 25 : ℝ) * budget x + (1 / 25 : ℝ) * budget x := add_le_add h₁' h₂'
    _ = (2 / 25 : ℝ) * budget x := by ring
