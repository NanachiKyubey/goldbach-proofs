import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Cut8e07d96101cc5f59ab2df62c :
    (∀ M : ℕ, 1 ≤ M →
      let block := Finset.Ioc M (2 * M)
      let I := fun X : ℕ => Finset.Ioc (X / 2) X
      let v := fun n : ℕ => 4 * n ^ 2 + 1
      let z := fun X : ℕ => Nat.nthRoot 3 (4 * X ^ 2) + 1
      let gap := fun X : ℕ => X / (Nat.log 2 (2 + X)) ^ 2
      let A := fun X : ℕ => (((I X).filter fun n =>
        let p := (v n).minFac
        let q := v n / p
        2 * z X < p ∧ p < q ∧ Nat.Prime q ∧ gap X < q - p).card : ℝ)
      let ρ := fun t q : ℕ =>
        (∑ d ∈ (primorial t).divisors with d ∣ q, (ArithmeticFunction.moebius d : ℝ)) ^ 2
      let S := ∑ p ∈ Nat.primesLE (4 * M), ∑ n ∈ Finset.range (2 * M + 1),
        let q := v n / p
        ∑ X ∈ block with n ∈ I X ∧ p ∣ v n ∧ 2 * z X < p ∧ p < q ∧ gap X < q - p, ρ (z X) q
      (∀ X ∈ block, (z X - 1) ^ 3 < v X ∧ v X ≤ z X ^ 3) ∧ (∑ X ∈ block, A X) ≤ S) →
    (∀ M : ℕ, 1 ≤ M →
      let block := Finset.Ioc M (2 * M)
      let I := fun X : ℕ => Finset.Ioc (X / 2) X
      let v := fun n : ℕ => 4 * n ^ 2 + 1
      let u := fun X : ℕ => Nat.nthRoot 5 (X ^ 2)
      let R := fun X : ℕ => (((I X).filter fun n => u X < (v n).minFac).card : ℝ)
      let D := ∑ X ∈ block, ∑ d ∈ (primorial (u X)).divisors,
        (ArithmeticFunction.moebius d : ℝ) * (((I X).filter fun n => d ∣ v n).card : ℝ)
      (∑ X ∈ block, R X) = D) →
    (∀ B : ℕ, ∃ M : ℕ, max B 1 < M ∧
      let block := Finset.Ioc M (2 * M)
      let I := fun X : ℕ => Finset.Ioc (X / 2) X
      let v := fun n : ℕ => 4 * n ^ 2 + 1
      let z := fun X : ℕ => Nat.nthRoot 3 (4 * X ^ 2) + 1
      let gap := fun X : ℕ => X / (Nat.log 2 (2 + X)) ^ 2
      let u := fun X : ℕ => Nat.nthRoot 5 (X ^ 2)
      let ρ := fun t q : ℕ =>
        (∑ d ∈ (primorial t).divisors with d ∣ q, (ArithmeticFunction.moebius d : ℝ)) ^ 2
      let S := ∑ p ∈ Nat.primesLE (4 * M), ∑ n ∈ Finset.range (2 * M + 1),
        let q := v n / p
        ∑ X ∈ block with n ∈ I X ∧ p ∣ v n ∧ 2 * z X < p ∧ p < q ∧ gap X < q - p, ρ (z X) q
      let D := ∑ X ∈ block, ∑ d ∈ (primorial (u X)).divisors,
        (ArithmeticFunction.moebius d : ℝ) * (((I X).filter fun n => d ∣ v n).card : ℝ)
      20 * S ≤ 7 * D) →
    ∀ (x1 : ℕ), ∃ (x2 : ℕ) (x3 : ℕ), x1 < x2 ∧ (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ≤ x3 ^ (3 : ℕ) ∧ (x3 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ∧ ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | (2 : ℕ) * x3 < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ Nat.Prime (((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac) ∧ x2 / Nat.log (2 : ℕ) ((2 : ℕ) + x2) ^ (2 : ℕ) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac - ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card ≤ (7 / 20 : ℝ) * ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | Nat.nthRoot (5 : ℕ) (x2 ^ (2 : ℕ)) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card := by
  intro upper denominator blocks bound
  obtain ⟨M, hM, budget⟩ := blocks bound
  have h1 : 1 ≤ M := (le_max_right bound 1).trans hM.le
  have hBM : bound < M := lt_of_le_of_lt (le_max_left bound 1) hM
  obtain ⟨roots, up⟩ := upper M h1
  have down := denominator M h1
  have total := (mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 20 by norm_num)).trans
    (le_trans budget (mul_le_mul_of_nonneg_left down.ge (show (0 : ℝ) ≤ 7 by norm_num)))
  have chooseScale {C : Finset ℕ} {f g : ℕ → ℝ} (ne : C.Nonempty)
      (h : 20 * (∑ X ∈ C, f X) ≤ 7 * (∑ X ∈ C, g X)) :
      ∃ X ∈ C, 20 * f X ≤ 7 * g X := by
    by_contra none
    have strict (X : ℕ) (hX : X ∈ C) : 7 * g X < 20 * f X :=
      lt_of_not_ge (fun hgood => none ⟨X, hX, hgood⟩)
    have hs := Finset.sum_lt_sum_of_nonempty ne strict
    exact (not_lt_of_ge h) (by simpa only [← Finset.mul_sum] using hs)
  have nonempty : (Finset.Ioc M (2 * M)).Nonempty :=
    ⟨M + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨X, hX, hx⟩ := chooseScale nonempty total
  obtain ⟨hlo, hhi⟩ := roots X hX
  refine ⟨X, Nat.nthRoot 3 (4 * X ^ 2) + 1, hBM.trans (Finset.mem_Ioc.mp hX).1, hhi, hlo, ?_⟩
  have scale (a b : ℝ) (h : 20 * a ≤ 7 * b) : a ≤ (7 / 20 : ℝ) * b := by
    linarith only [h]
  exact scale _ _ hx
