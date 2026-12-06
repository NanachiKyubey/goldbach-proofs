import Goldbach.DoubleSieve7PublishedBound

namespace Goldbach.DS7

open Finset

noncomputable section

/-- The first determinant dyad contains one. Every later dyad is open at
the lower endpoint and closed at the upper endpoint. -/
def determinantScale : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => 2 ^ k

def determinantScaleIndex (j : ℕ) : ℕ := if j ≤ 1 then 0 else (j - 1).log2 + 1

theorem determinantScale_ge_half (k : ℕ) : (1 / 2 : ℝ) ≤ determinantScale k := by
  cases k with
  | zero => rfl
  | succ k => exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_pow₀ (by norm_num))

theorem mem_determinantScale_iff (j k : ℕ) :
    j ∈ determinantDyad (determinantScale k) ↔ 0 < j ∧ determinantScaleIndex j = k := by
  cases k with
  | zero =>
    have hf : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    change j ∈ determinantDyad (1 / 2) ↔ _
    unfold determinantDyad determinantScaleIndex
    rw [hf, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Nat.floor_one, mem_Ioc]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨h₀, if_pos h₁⟩
    · rintro ⟨h₀, he⟩
      refine ⟨h₀, ?_⟩
      by_contra! hj
      rw [if_neg (not_le.mpr hj)] at he
      omega
  | succ k =>
    have hp₁ : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
    have hp₂ : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * 2 ^ k := by push_cast; rw [pow_succ, mul_comm]
    change j ∈ determinantDyad ((2 : ℝ) ^ k) ↔ _
    unfold determinantDyad determinantScaleIndex
    rw [← hp₂, ← hp₁, Nat.floor_natCast, Nat.floor_natCast, mem_Ioc]
    by_cases hj : j ≤ 1
    · have h₂ : 0 < (2 : ℕ) ^ k := by positivity
      rw [if_pos hj]
      omega
    · rw [if_neg hj, show (j - 1).log2 + 1 = k + 1 ↔ (j - 1).log2 = k by omega,
        Nat.log2_eq_iff (by omega : j - 1 ≠ 0)]
      omega

theorem determinantScale_lt_of_mem {j k : ℕ} (hj : j ∈ determinantDyad (determinantScale k)) :
    determinantScale k < (j : ℝ) := by
  unfold determinantDyad at hj
  exact (Nat.floor_lt (by linarith [determinantScale_ge_half k])).mp (mem_Ioc.mp hj).1

/-- Partition the positive absolute determinants. The final dyad may be
filled with zero coefficients beyond the original finite range. -/
theorem sum_determinantScale_dyads {M : Type*} [AddCommMonoid M] (K : ℕ) (F : ℕ → M) :
    (∑ j ∈ Icc 1 K, F j) = ∑ k ∈ range (K.log2 + 2),
      ∑ j ∈ determinantDyad (determinantScale k), if j ≤ K then F j else 0 := by
  have hmap (j : ℕ) (hj : j ∈ Icc 1 K) : determinantScaleIndex j ∈ range (K.log2 + 2) := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    apply mem_range.mpr
    unfold determinantScaleIndex
    split_ifs with h
    · omega
    · have hn : j - 1 ≠ 0 := by omega
      have hK : K ≠ 0 := by omega
      have hlog := (Nat.le_log2 hK).mpr ((Nat.log2_self_le hn).trans (by omega : j - 1 ≤ K))
      omega
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter]
  have he : (Icc 1 K).filter (fun j => determinantScaleIndex j = k) =
      (determinantDyad (determinantScale k)).filter (fun j => j ≤ K) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_determinantScale_iff]
    omega
  rw [he]

end

end Goldbach.DS7
