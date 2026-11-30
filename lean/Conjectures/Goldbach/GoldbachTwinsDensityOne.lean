import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
# Goldbach twins have density one

The verified theorem `Conjectures.Goldbach.BinaryShiftExceptionUnion` shows that, for
all but `X^(4/5)` even `n ∈ [X, 2X)`, every shifted target `n − 2^e` with
`1 ≤ e ≤ (log₂ X)/2` is a sum of two primes.  Applying this to `n` and to `n + 2`
gives: for all but `O(X^(4/5))` even `n ∈ [X, 2X − 2)`, both `n` and `n − 2` are sums
of two primes.  In other words the set of even numbers `n` such that `n` and `n + 2`
are both Goldbach numbers has an exceptional set of size at most a fixed multiple of
`X^(4/5)`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace GoldbachTwins

open Finset

/-- The number of prime pairs representing `m`. -/
noncomputable def G (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

/-- There is `X₀` such that for every `X ≥ X₀` the number of even `n ∈ [X, 2X − 2)` for
which `n` or `n − 2` fails to be a sum of two primes, raised to the fifth power, is at
most `32 X^4`. -/
theorem goldbach_twins_density_one :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((((Finset.Ico X (2 * X - 2)).filter (fun n => Even n ∧
        (G n = 0 ∨ G (n - 2) = 0))).card : ℝ)) ^ 5 ≤ 32 * (X : ℝ) ^ 4 := by
  obtain ⟨X₀, hU⟩ := BinaryShiftExceptionUnion
  refine ⟨max X₀ 4, ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := (Nat.le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := (Nat.le_max_right _ _).trans hX
  have hU' := hU X hX0
  set L := Nat.log 2 X / 2
  set E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
    0 < ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card)
  have hE : ((E.card : ℝ)) ^ 5 ≤ (X : ℝ) ^ 4 := by exact_mod_cast hU'
  have hL1 : 1 ≤ L := by
    have hlog : 2 ≤ Nat.log 2 X := by
      have hmono : Nat.log 2 4 ≤ Nat.log 2 X := Nat.log_mono_right hX4
      have h4 : Nat.log 2 4 = 2 := by decide
      omega
    dsimp [L]
    omega
  set B := (Finset.Ico X (2 * X - 2)).filter (fun n => Even n ∧ (G n = 0 ∨ G (n - 2) = 0))
  have hsub : B ⊆ E ∪ E.image (fun m => m - 2) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, hbad⟩
    have hnI' := Finset.mem_Ico.mp hnI
    have hnI2 : n ∈ Finset.Ico X (2 * X) := by
      rw [Finset.mem_Ico]
      omega
    rcases hbad with hG0 | hG2
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨n + 2, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          omega
        · obtain ⟨r, hr⟩ := heven
          exact ⟨r + 1, by omega⟩
        · have hmem1 : (1 : ℕ) ∈ (Finset.Icc 1 L).filter (fun e => G (n + 2 - 2 ^ e) = 0) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, ?_⟩
            have hsub2 : n + 2 - 2 ^ 1 = n := by omega
            rw [hsub2]
            exact hG0
          exact Finset.card_pos.mpr ⟨1, hmem1⟩
      · omega
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      refine ⟨hnI2, heven, ?_⟩
      have hmem1 : (1 : ℕ) ∈ (Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, ?_⟩
        have hsub2 : n - 2 ^ 1 = n - 2 := by omega
        rw [hsub2]
        exact hG2
      exact Finset.card_pos.mpr ⟨1, hmem1⟩
  have hcardB : B.card ≤ E.card + (E.image (fun m => m - 2)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardImg : (E.image (fun m => m - 2)).card ≤ E.card := Finset.card_image_le
  have hB : (B.card : ℝ) ≤ 2 * (E.card : ℝ) := by
    have h1 : (B.card : ℝ) ≤ (E.card : ℝ) + ((E.image (fun m => m - 2)).card : ℝ) := by
      exact_mod_cast hcardB
    have h2 : ((E.image (fun m => m - 2)).card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hcardImg
    linarith
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
  have hpow : ((B.card : ℝ)) ^ 5 ≤ (2 * (E.card : ℝ)) ^ 5 := pow_le_pow_left₀ hB0 hB 5
  have hexp : (2 * (E.card : ℝ)) ^ 5 = 32 * ((E.card : ℝ)) ^ 5 := by ring
  linarith

end GoldbachTwins
end Conjectures.Goldbach
