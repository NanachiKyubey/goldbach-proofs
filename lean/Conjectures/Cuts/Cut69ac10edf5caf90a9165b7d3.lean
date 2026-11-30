import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Cut69ac10edf5caf90a9165b7d3 :
    (∀ n : ℕ, 1 ≤ n →
      Real.log ((n ^ 2 + 1 : ℕ) : ℝ) =
        (n ^ 2 + 1).primeFactors.sum (fun p : ℕ =>
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ))) →
    (∀ A : ℕ, ∃ X : ℕ, A < X ∧ 2 ≤ X ∧
      (∑ n ∈ Finset.Ioc X (2 * X),
        ∑ p ∈ (n ^ 2 + 1).primeFactors with p ^ 1000 ≤ (2 * X) ^ 1323,
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) ≤
          2 * (X : ℝ) * Real.log (X : ℝ)) →
    ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 ≠ (21 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x1 + (1 : ℕ) < x4 ∧ Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x4 ^ (1323 : ℕ) < x5 ^ (1000 : ℕ) := by
  intro factorLog small B _ _
  obtain ⟨X, hBX, hX, bound⟩ := small (B + 1)
  let I := Finset.Ioc X (2 * X)
  let v (n : ℕ) := n ^ 2 + 1
  let w (n p : ℕ) := ((v n).factorization p : ℝ) * Real.log (p : ℝ)
  by_contra noWitness
  have allSmall (n : ℕ) (hn : n ∈ I) (p : ℕ) (hp : p ∈ (v n).primeFactors) :
      p ^ 1000 ≤ (2 * X) ^ 1323 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ^ 1000 ≤ n ^ 1323 := le_of_not_gt (fun big =>
      noWitness ⟨n, p, hBX.trans hl, prime, dvd, big⟩)
    exact hle.trans (Nat.pow_le_pow_left hu 1323)
  have restore (n : ℕ) (hn : n ∈ I) :
      (∑ p ∈ (v n).primeFactors with p ^ 1000 ≤ (2 * X) ^ 1323, w n p) =
        Real.log (v n : ℝ) := by
    have keep : ((v n).primeFactors.filter (fun p => p ^ 1000 ≤ (2 * X) ^ 1323)) =
        (v n).primeFactors := Finset.filter_true_of_mem (allSmall n hn)
    have hnpos : 1 ≤ n := by
      have hl := (Finset.mem_Ioc.mp hn).1
      omega
    rw [keep]
    exact (factorLog n hnpos).symm
  have upper : (∑ n ∈ I, Real.log (v n : ℝ)) ≤ 2 * (X : ℝ) * Real.log (X : ℝ) := calc
    _ = ∑ n ∈ I, ∑ p ∈ (v n).primeFactors with p ^ 1000 ≤ (2 * X) ^ 1323, w n p :=
      Finset.sum_congr rfl (fun n hn => (restore n hn).symm)
    _ ≤ _ := bound
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have strict (n : ℕ) (hn : n ∈ I) : 2 * Real.log (X : ℝ) < Real.log (v n : ℝ) := by
    have hl := (Finset.mem_Ioc.mp hn).1
    have hsq : X ^ 2 < v n := Nat.lt_succ_of_le (Nat.pow_le_pow_left hl.le 2)
    calc
      2 * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ 2) := (Real.log_pow _ 2).symm
      _ < Real.log (v n : ℝ) := Real.log_lt_log (pow_pos hx 2) (by exact_mod_cast hsq)
  have ne : I.Nonempty := ⟨X + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have size : I.card = X := by
    change (Finset.Ioc X (2 * X)).card = X
    rw [Nat.card_Ioc]
    omega
  have mass : (∑ _n ∈ I, 2 * Real.log (X : ℝ)) = 2 * (X : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.sum_const, size, nsmul_eq_mul]
    ac_rfl
  have lower : (∑ _n ∈ I, 2 * Real.log (X : ℝ)) < ∑ n ∈ I, Real.log (v n : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ne strict
  rw [mass] at lower
  exact (not_lt_of_ge upper) lower
