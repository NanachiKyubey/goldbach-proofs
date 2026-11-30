import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch

/-!
Cut of `L-goldbach-farey-late-positive-excess` by the size of the target.

-- child 1 zh: 对 n ≥ 10^6 的偶数目标，末段超额正部之和 ≤ (9/20)·V(√n)（渐近段）
-- child 1 en: for every even target n ≥ 10^6 the late-band positive excess is at most (9/20)·V(√n)
-- child 2 zh: 对 64 ≤ n < 10^6 的偶数目标，同一不等式成立（有限段，可逐点核验）
-- child 2 en: the same inequality on the finite range 64 ≤ n < 10^6, checkable pointwise
-/

theorem Conjectures.Cuts.Cutec9213b469fe38999d505ef2
    (h₁ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; let hit := fun n p : ℕ => ((I n).filter (fun u => u.Coprime n ∧ (u*(n-u)).minFac = p)).card; ∀ n : ℕ, 1000000 ≤ n → Even n → (∑ p ∈ (P (Z₂ n)).filter (fun p => Z₁ n < p), max 0 ((hit n p : ℝ) - (V n (p-1) - V n p))) ≤ (9/20 : ℝ)*V n (Z₂ n))
    (h₂ : let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; let hit := fun n p : ℕ => ((I n).filter (fun u => u.Coprime n ∧ (u*(n-u)).minFac = p)).card; ∀ n : ℕ, 64 ≤ n → n < 1000000 → Even n → (∑ p ∈ (P (Z₂ n)).filter (fun p => Z₁ n < p), max 0 ((hit n p : ℝ) - (V n (p-1) - V n p))) ≤ (9/20 : ℝ)*V n (Z₂ n)) :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; let hit := fun n p : ℕ => ((I n).filter (fun u => u.Coprime n ∧ (u*(n-u)).minFac = p)).card; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → (∑ p ∈ (P (Z₂ n)).filter (fun p => Z₁ n < p), max 0 ((hit n p : ℝ) - (V n (p-1) - V n p))) ≤ (9/20 : ℝ)*V n (Z₂ n)) := by
  refine ⟨1000000, by norm_num, ?_⟩
  intro n hn hEven
  by_cases h : 1000000 ≤ n
  · exact h₁ n h hEven
  · exact h₂ n (by omega) (by omega) hEven
