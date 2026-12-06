import Goldbach.DoubleSieve5Poisson
import Goldbach.DoubleSieve5TypeI2ShellMoments

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

def dualRectangle (A B : ℝ) : Finset (ℤ × ℤ) :=
  Icc (-⌊A⌋) ⌊A⌋ ×ˢ Icc (-⌊B⌋) ⌊B⌋

theorem mem_dualRectangle {A B : ℝ} {p : ℤ × ℤ} :
    p ∈ dualRectangle A B ↔ |(p.1 : ℝ)| ≤ A ∧ |(p.2 : ℝ)| ≤ B := by
  have h (J : ℝ) (z : ℤ) : z ∈ Icc (-⌊J⌋) ⌊J⌋ ↔ |(z : ℝ)| ≤ J := by
    rw [mem_Icc, abs_le, ← neg_le_neg_iff, neg_neg, Int.le_floor, Int.le_floor, Int.cast_neg]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl], hu⟩
  rw [dualRectangle, mem_product, h, h]

/-- The rectangular set of retained Poisson frequencies satisfies the tail test
in the Stage 2 truncation theorem. -/
theorem dualRectangle_tail {T a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℤ × ℤ}
    (hp : p ∉ dualRectangle (T / a) (T / b)) :
    T ≤ max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b) := by
  rw [mem_dualRectangle, not_and_or, not_le, not_le] at hp
  rcases hp with h | h
  · exact ((div_lt_iff₀ ha).mp h).le.trans (le_max_left _ _)
  · exact ((div_lt_iff₀ hb).mp h).le.trans (le_max_right _ _)

/-- Group the two frequencies by their signed product, dropping the two axes. -/
def dualCoefficient (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℂ) (z : ℤ) : ℂ :=
  if z = 0 then 0 else ∑ p ∈ S.filter (fun p => p.1 * p.2 = z), W p

theorem signed_factor_fiber_card (S : Finset (ℤ × ℤ)) {z : ℤ} (hz : z ≠ 0) :
    (S.filter (fun p => p.1 * p.2 = z)).card ≤ 2 * z.natAbs.divisors.card := by
  let E (p : ℤ × ℤ) : ℕ × Bool := (p.1.natAbs, decide (0 ≤ p.1))
  let B := z.natAbs.divisors ×ˢ (univ : Finset Bool)
  have hB : B.card = 2 * z.natAbs.divisors.card := by simp [B, card_product, mul_comm]
  rw [← hB]
  refine card_le_card_of_injOn E ?_ ?_
  · intro p hp
    have he := (mem_filter.mp hp).2
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, by simpa using hz⟩, mem_univ _⟩
    rw [← he, Int.natAbs_mul]
    exact dvd_mul_right _ _
  · intro p hp t ht he
    have hp' := (mem_filter.mp hp).2
    have ht' := (mem_filter.mp ht).2
    have ha := congrArg Prod.fst he
    change p.1.natAbs = t.1.natAbs at ha
    have hs : decide (0 ≤ p.1) = decide (0 ≤ t.1) := congrArg Prod.snd he
    have hp0 : p.1 ≠ 0 := by intro h; exact hz (by simpa [h] using hp'.symm)
    have ht0 : t.1 ≠ 0 := by intro h; exact hz (by simpa [h] using ht'.symm)
    have h₁ : p.1 = t.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp ha with h | h
      · exact h
      · exfalso
        by_cases hn : 0 ≤ p.1
        · have hn' : 0 ≤ t.1 := by simpa [hn] using hs.symm
          omega
        · have hn' : ¬ 0 ≤ t.1 := by simpa [hn] using hs.symm
          omega
    have h₂ : p.2 = t.2 := mul_left_cancel₀ hp0 (by rw [hp', h₁, ht'])
    exact Prod.ext h₁ h₂

theorem dualCoefficient_le (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℂ) (z : ℤ) (U : ℝ)
    (hU : 0 ≤ U) (hW : ∀ p ∈ S, ‖W p‖ ≤ U) :
    ‖dualCoefficient S W z‖ ≤ (2 * (z.natAbs.divisors.card : ℝ)) * U := by
  by_cases hz : z = 0
  · simp [dualCoefficient, hz]
  · simp only [dualCoefficient, if_neg hz]
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = z), ‖W p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => p.1 * p.2 = z), U := sum_le_sum fun p hp => hW p (mem_filter.mp hp).1
      _ = ((S.filter (fun p => p.1 * p.2 = z)).card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast signed_factor_fiber_card S hz) hU

theorem dual_group_sum (S : Finset (ℤ × ℤ)) (J : Finset ℤ) (W : ℤ × ℤ → ℂ) (phase : ℤ → ℂ)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J) :
    (∑ p ∈ S.filter (fun p => p.1 * p.2 ≠ 0), W p * phase (p.1 * p.2)) =
      ∑ z ∈ J, dualCoefficient S W z * phase z := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 * p.2)
    (fun p hp => hJ p (mem_filter.mp hp).1 (mem_filter.mp hp).2)]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · rw [dualCoefficient, if_pos hz, zero_mul]
    apply sum_eq_zero
    intro p hp
    exact False.elim ((mem_filter.mp (mem_filter.mp hp).1).2 ((mem_filter.mp hp).2.trans hz))
  · rw [dualCoefficient, if_neg hz, sum_mul]
    have hS : (S.filter (fun p => p.1 * p.2 ≠ 0)).filter (fun p => p.1 * p.2 = z) =
        S.filter (fun p => p.1 * p.2 = z) := by
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, he⟩
        exact ⟨hp, he⟩
      · rintro ⟨hp, he⟩
        exact ⟨⟨hp, he ▸ hz⟩, he⟩
    rw [hS]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end

end Goldbach.DoubleSieve5TypeI2Shell
