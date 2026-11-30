import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open Finset

private theorem divisor_step (M j : ℕ) (hj : 0 < j) :
    M/(j+1)^2 + M/(j+1) ≤ M/j := by
  let a := M/(j+1)^2
  let b := M/(j+1)
  have hab : a*(j+1) ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
    simpa only [Nat.mul_assoc, ← sq] using Nat.div_mul_le_self M ((j+1)^2)
  have haj : a*j ≤ b := (Nat.mul_le_mul_left a (Nat.le_succ j)).trans hab
  apply (Nat.le_div_iff_mul_le hj).mpr
  change (a+b)*j ≤ M
  calc
    _ = a*j + b*j := Nat.add_mul _ _ _
    _ ≤ b + b*j := Nat.add_le_add_right haj _
    _ = b*(j+1) := by ring
    _ ≤ M := Nat.div_mul_le_self M (j+1)

theorem Conjectures.Cuts.Taska7574e44c8107b99c45fc2ae : (∀ (x1 x2 : ℕ), (0 : ℕ) < x2 → ∀ x4 ⊆ Finset.Icc (1 : ℕ) x1, (∀ x6 ∈ x4, ∃ (x8 : ℕ), x2 < x8 ∧ x8 ^ (2 : ℕ) ∣ x6) → x4.card ≤ x1 / x2) := by
  intro M D hD V hVM hV
  let fiber := fun j : ℕ => (Ioc 0 M).filter (fun m => (D+j+1)^2 ∣ m)
  have covered : V ⊆ (range M).biUnion fiber := by
    intro m hm
    obtain ⟨hm1,hmM⟩ := mem_Icc.mp (hVM hm)
    obtain ⟨d,hd,hdiv⟩ := hV m hm
    have hdm : d ≤ m := Nat.le_of_dvd hm1 (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hdiv)
    let j := d-D-1
    have he : D+j+1 = d := by dsimp [j]; omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by dsimp [j]; omega), mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm1,hmM⟩,?_⟩⟩
    rw [he]
    exact hdiv
  have sum_bound (L : ℕ) : (∑ j ∈ range L, M/(D+j+1)^2) + M/(D+L) ≤ M/D := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, Nat.add_succ, Nat.add_assoc]
      exact (Nat.add_le_add_left (divisor_step M (D+L) (by omega)) _).trans ih
  calc
    V.card ≤ ((range M).biUnion fiber).card := card_le_card covered
    _ ≤ ∑ j ∈ range M, (fiber j).card := card_biUnion_le
    _ = ∑ j ∈ range M, M/(D+j+1)^2 := by
      apply sum_congr rfl
      intro j _
      exact Nat.Ioc_filter_dvd_card_eq_div M _
    _ ≤ M/D := (Nat.le_add_right _ _).trans (sum_bound M)
