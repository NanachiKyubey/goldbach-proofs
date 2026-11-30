import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

/-!
Cut of `L-goldbach-farey-first-hit-middle-lower` by the size of the target.

-- child 1 zh: 对 n ≥ 10^6 的偶数目标，中段初始筛下界成立（渐近段）
-- child 1 en: for every even target n ≥ 10^6 the initial-sieve lower bound holds
-- child 2 zh: 在有限区间 64 ≤ n < 10^6 上，同一不等式成立（可逐点核验）
-- child 2 en: the same inequality on the finite range 64 ≤ n < 10^6, checkable pointwise
-/

theorem Conjectures.Cuts.Cutc9058d521cb97c16f0476c7d
    (h₁ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∀ n : ℕ, 1000000 ≤ n → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ))
    (h₂ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∀ n : ℕ, 64 ≤ n → n < 1000000 → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ)) :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n):ℝ)) := by
  refine ⟨1000000, by norm_num, ?_⟩
  intro n hn hEven
  by_cases h : 1000000 ≤ n
  · exact h₁ n h hEven
  · exact h₂ n (by omega) (by omega) hEven
