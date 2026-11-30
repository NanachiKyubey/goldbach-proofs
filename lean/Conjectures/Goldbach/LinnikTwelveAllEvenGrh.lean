import Mathlib
import Conjectures.Cuts.Task10b86040b7f5796cc8c8e536
import Conjectures.Cuts.Task24f96fe2b619ebde398d2004
import Conjectures.Goldbach.LinnikTwelveUnsplitUpper
import Conjectures.Goldbach.LinnikTwelveBinaryBridge
import Conjectures.Goldbach.LinnikTwelveAllRangeReduction

private theorem bad_eq_aux (j : ℕ) :
    ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card =
    ∑ x16 : Fin j → Fin (4 : ℕ), if ∑ x17 : Fin j, (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hmul : ∑ i : Fin j, 2 ^ ((f i : ℕ) + 1) = 2 * ∑ i : Fin j, 2 ^ (f i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hiff : (∑ i : Fin j, 2 ^ (f i : ℕ) < 12) ↔ (∑ i : Fin j, 2 ^ ((f i : ℕ) + 1) < 24) := by
    rw [hmul]; omega
  by_cases h : ∑ i : Fin j, 2 ^ (f i : ℕ) < 12
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem Conjectures.Goldbach.LinnikTwelveAllEvenGrh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) :=
  Conjectures.Goldbach.LinnikTwelveAllRangeReduction
    Conjectures.Goldbach.LinnikTwelveBinaryBridge
    (fun hGRH N hN hEven => by
      by_cases hL : Nat.log 2 (101 * N / 800) ≤ 139
      · exact Conjectures.Cuts.Task24f96fe2b619ebde398d2004 hGRH N hN hEven hL
      · by_contra hno
        obtain ⟨d, hd7, hd10, hlt⟩ :=
          Conjectures.Cuts.Task10b86040b7f5796cc8c8e536 hGRH N hN hEven (by omega)
        have hle := Conjectures.Goldbach.LinnikTwelveUnsplitUpper N d hN hd7 hd10 hno
        have hUeq :
            (∑ r ∈ Finset.Icc 1 d,
              |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| *
                (((Finset.univ : Finset (Fin (12 - r) → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card : ℝ) *
                (N : ℝ) * Real.log (N : ℝ) ^ 2 / ((Nat.log 2 (101 * N / 800) - 2 : ℕ) : ℝ) ^ (12 - r)) =
            (∑ r ∈ Finset.Icc 1 d,
              |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| *
                ((∑ x16 : Fin (12 - r) → Fin 4, if ∑ x17 : Fin (12 - r), 2 ^ ((x16 x17 : ℕ) + 1) < 24 then 1 else 0 : ℕ) : ℝ) *
                (N : ℝ) * Real.log (N : ℝ) ^ 2 / ((Nat.log 2 (101 * N / 800) - 2 : ℕ) : ℝ) ^ (12 - r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [bad_eq_aux (12 - r)]
        have hle2 := le_trans (le_abs_self _) hle
        dsimp only at hle2
        rw [hUeq] at hle2
        exact (lt_irrefl _) (lt_of_lt_of_le hlt hle2))
