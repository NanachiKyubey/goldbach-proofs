import Goldbach.ProgressionSqrt
import Goldbach.SquareShiftAuxEnergy

/-!
# Square shifts from row energy bounds

The squares up to `S ^ 2` lie in a row of length `S ^ 2 + 1`. A subset containing
at least half of these squares cannot satisfy the exceptional row energy inequality
once `S` exceeds a suitable power of `log (2n)`.
-/

namespace Goldbach

open Finset SquareShift
open scoped Classical

private theorem card_lt_half_of_energy {S : ℕ} {K : ℝ} {A : Finset ℕ}
    (hS : 1 ≤ S) (hA : A ⊆ squareIndices S) (hK : 0 ≤ K)
    (henergy : (A.card : ℝ) ^ 4 ≤ K * Real.sqrt (S ^ 2 + 1 : ℕ) * (addEnergy A A : ℝ))
    (hlarge : (544 * K) ^ 3 < (S : ℝ)) : (A.card : ℝ) < (S : ℝ) / 2 := by
  by_contra! hhalf
  have hs : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hspos : 0 < (S : ℝ) := zero_lt_one.trans_le hs
  have hsqrt : Real.sqrt (S ^ 2 + 1 : ℕ) ≤ 2 * (S : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith only [show (1 : ℝ) ≤ (S : ℝ) ^ 2 from one_le_pow₀ hs]
  have hE : (addEnergy A A : ℝ) ≤ 17 * (S : ℝ) ^ 2 * (S : ℝ) ^ (2 / 3 : ℝ) :=
    (Nat.cast_le.mpr (addEnergy_mono hA hA)).trans (squareIndices_energy_le S hS)
  have hupper : (S : ℝ) ^ 4 ≤ (544 * K * (S : ℝ) ^ (2 / 3 : ℝ)) * (S : ℝ) ^ 3 := by
    calc
      _ = 16 * ((S : ℝ) / 2) ^ 4 := by ring
      _ ≤ 16 * (A.card : ℝ) ^ 4 := by gcongr
      _ ≤ 16 * (K * Real.sqrt (S ^ 2 + 1 : ℕ) * (addEnergy A A : ℝ)) := by gcongr
      _ ≤ 16 * (K * (2 * (S : ℝ)) * (17 * (S : ℝ) ^ 2 * (S : ℝ) ^ (2 / 3 : ℝ))) := by
        gcongr
      _ = _ := by ring
  have hsle : (S : ℝ) ≤ 544 * K * (S : ℝ) ^ (2 / 3 : ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hspos 3)
    calc
      _ = (S : ℝ) ^ 4 := by ring
      _ ≤ _ := hupper
  have hcube := pow_le_pow_left₀ hspos.le hsle 3
  rw [mul_pow, rpow_two_thirds_pow_three hspos.le] at hcube
  have hbound : (S : ℝ) ≤ (544 * K) ^ 3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hspos 2)
    calc
      _ = (S : ℝ) ^ 3 := by ring
      _ ≤ _ := hcube
  exact (not_lt_of_ge hbound) hlarge

private def RowEnergyBoundFor (E : ℕ → Finset ℕ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
    A ⊆ Progression.hits (E X) n₀ d H →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (addEnergy A A : ℝ)

/-- The union of two exceptional sets misses a square index at the same logarithmic scale. -/
private theorem exists_square_shift_avoiding {E₁ E₂ : ℕ → Finset ℕ}
    (h₁ : RowEnergyBoundFor E₁) (h₂ : RowEnergyBoundFor E₂) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ n + 2 * s ^ 2 ∉ E₁ n ∧ n + 2 * s ^ 2 ∉ E₂ n := by
  obtain ⟨C₁, B₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, B₂, hC₂, h₂⟩ := h₂
  let B := max B₁ B₂
  refine ⟨(544 * (C₁ + C₂)) ^ 3, 3 * B, by positivity, ?_⟩
  intro n S hn hlarge
  let L := Real.log (2 * (n : ℝ))
  let K := (C₁ + C₂) * L ^ B
  have hL : 1 ≤ L := Progression.log_scale_ge_one hn
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hCsum : 0 ≤ C₁ + C₂ := (add_pos hC₁ hC₂).le
  have hK : 0 ≤ K := mul_nonneg hCsum (pow_nonneg hL0 _)
  have hlarge' : (544 * K) ^ 3 < (S : ℝ) := by
    dsimp only [K]
    rw [← mul_assoc, mul_pow, ← pow_mul, mul_comm B 3]
    exact hlarge
  have hS : 1 ≤ S := Nat.cast_pos.mp ((by positivity : 0 ≤ (544 * K) ^ 3).trans_lt hlarge')
  let F (E : ℕ → Finset ℕ) := (squareIndices S).filter (fun j => n + 2 * j ∈ E n)
  have hhalf (E : ℕ → Finset ℕ) (C : ℝ) (b : ℕ) (hC : C ≤ C₁ + C₂) (hb : b ≤ B)
      (hrow : ∀ A : Finset ℕ, A ⊆ Progression.hits (E n) n 2 (S ^ 2 + 1) →
        (A.card : ℝ) ^ 4 ≤ C * Real.sqrt (S ^ 2 + 1 : ℕ) * L ^ b * (addEnergy A A : ℝ)) :
      ((F E).card : ℝ) < (S : ℝ) / 2 := by
    have hsub : F E ⊆ Progression.hits (E n) n 2 (S ^ 2 + 1) := by
      intro j hj
      obtain ⟨hjS, hjE⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sq_of_mem_squareIndices hjS)), hjE⟩
    have hcoeff : C * L ^ b ≤ K :=
      mul_le_mul hC (pow_le_pow_right₀ hL hb) (pow_nonneg hL0 _) hCsum
    refine card_lt_half_of_energy hS (filter_subset _ _) hK ?_ hlarge'
    calc
      _ ≤ C * Real.sqrt (S ^ 2 + 1 : ℕ) * L ^ b * (addEnergy (F E) (F E) : ℝ) := hrow (F E) hsub
      _ = (C * L ^ b) * Real.sqrt (S ^ 2 + 1 : ℕ) * (addEnergy (F E) (F E) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _)
  have hhalf₁ := hhalf E₁ C₁ B₁ (le_add_of_nonneg_right hC₂.le) (le_max_left _ _)
    (h₁ n n 2 (S ^ 2 + 1) · hn (by decide))
  have hhalf₂ := hhalf E₂ C₂ B₂ (le_add_of_nonneg_left hC₁.le) (le_max_right _ _)
    (h₂ n n 2 (S ^ 2 + 1) · hn (by decide))
  have hcard : (F E₁ ∪ F E₂).card < (squareIndices S).card := by
    rw [card_squareIndices]
    have hunion : ((F E₁ ∪ F E₂).card : ℝ) ≤ ((F E₁).card : ℝ) + ((F E₂).card : ℝ) := by
      exact_mod_cast card_union_le (F E₁) (F E₂)
    have hlt : ((F E₁ ∪ F E₂).card : ℝ) < (S : ℝ) := hunion.trans_lt (by linarith only [hhalf₁, hhalf₂])
    exact_mod_cast hlt
  obtain ⟨j, hj, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨s, hs, hsS, rfl⟩ := mem_squareIndices.mp hj
  exact ⟨s, hs, hsS, fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hj, h⟩)),
    fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hj, h⟩))⟩

private theorem square_shift_range {n s S : ℕ} (hn : Even n) (hs : s ≤ S)
    (hsize : 2 * S ^ 2 ≤ n) : (n ≤ n + 2 * s ^ 2 ∧ n + 2 * s ^ 2 ≤ 2 * n) ∧ Even (n + 2 * s ^ 2) := by
  have hsmall := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)).trans hsize
  exact ⟨⟨by omega, by omega⟩, hn.add (even_two_mul _)⟩

/-- The row sum energy bound yields a prime sum at a square shift of each even `n`. -/
theorem goldbach_plus_two_squares_of (h : RowSumEnergyBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2 := by
  obtain ⟨C, B, hC, hshift⟩ := exists_square_shift_avoiding (E₁ := sumFailures) (E₂ := sumFailures) h h
  refine ⟨C, B, hC, fun n S hn hn3 hlarge hsize => ?_⟩
  obtain ⟨s, hs, hsS, hnot, _⟩ := hshift n S hn3 hlarge
  obtain ⟨hrange, heven⟩ := square_shift_range hn hsS hsize
  refine ⟨s, hs, hsS, ?_⟩
  by_contra hno
  exact hnot (Exc.mem_sumFailures.mpr ⟨hrange, heven, hno⟩)

/-- The row difference energy bound yields a prime difference at a square shift of each even `n`. -/
theorem goldbach_plus_two_squares_diff_of (h : RowDiffEnergyBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q := by
  obtain ⟨C, B, hC, hshift⟩ :=
    exists_square_shift_avoiding (E₁ := diffFailuresAt) (E₂ := diffFailuresAt) h h
  refine ⟨C, B, hC, fun n S hn hn3 hlarge hsize => ?_⟩
  obtain ⟨s, hs, hsS, hnot, _⟩ := hshift n S hn3 hlarge
  obtain ⟨hrange, heven⟩ := square_shift_range hn hsS hsize
  refine ⟨s, hs, hsS, ?_⟩
  by_contra hno
  exact hnot (Exc.mem_diffFailuresAt.mpr ⟨hrange, heven, hno⟩)

/-- The two row energy bounds give one square shift with both prime-pair representations. -/
theorem goldbach_plus_two_squares_both_of (h₁ : RowSumEnergyBound) (h₂ : RowDiffEnergyBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q) := by
  obtain ⟨C, B, hC, hshift⟩ := exists_square_shift_avoiding (E₁ := sumFailures) (E₂ := diffFailuresAt) h₁ h₂
  refine ⟨C, B, hC, fun n S hn hn3 hlarge hsize => ?_⟩
  obtain ⟨s, hs, hsS, hnot₁, hnot₂⟩ := hshift n S hn3 hlarge
  obtain ⟨hrange, heven⟩ := square_shift_range hn hsS hsize
  refine ⟨s, hs, hsS, ?_, ?_⟩
  · by_contra hno
    exact hnot₁ (Exc.mem_sumFailures.mpr ⟨hrange, heven, hno⟩)
  · by_contra hno
    exact hnot₂ (Exc.mem_diffFailuresAt.mpr ⟨hrange, heven, hno⟩)

end Goldbach
