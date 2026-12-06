import Goldbach.DoubleSieve7Defs

namespace Goldbach.DS7

open Finset DS5Plan

noncomputable section

def shortDeterminant (n₁ n₂ : ℕ) (p : ℤ × ℤ) : ℤ := p.1 * n₂ - p.2 * n₁

def determinantFiber (K n₁ n₂ : ℕ) (d : ℤ) : Finset (ℤ × ℤ) :=
  ((shortNumerators K) ×ˢ (shortNumerators K)).filter (fun p => shortDeterminant n₁ n₂ p = d)

def determinantCoeff (K n₁ n₂ : ℕ) (W : ℤ × ℤ → ℂ) (d : ℤ) : ℂ :=
  ∑ p ∈ determinantFiber K n₁ n₂ d, W p

/-- Two solutions of the determinant equation differ by an integral
multiple of its primitive direction. -/
theorem determinant_line {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) {p q : ℤ × ℤ}
    (h : shortDeterminant n₁ n₂ p = shortDeterminant n₁ n₂ q) :
    let s := n₁.gcd n₂
    ∃ t : ℤ, p.1 = q.1 + ((n₁ / s : ℕ) : ℤ) * t ∧ p.2 = q.2 + ((n₂ / s : ℕ) : ℤ) * t := by
  let s := n₁.gcd n₂
  let a := ((n₁ / s : ℕ) : ℤ)
  let b := ((n₂ / s : ℕ) : ℤ)
  have hs := Nat.gcd_pos_of_pos_left n₂ hn₁
  have hs₁ : s ∣ n₁ := Nat.gcd_dvd_left _ _
  have hs₂ : s ∣ n₂ := Nat.gcd_dvd_right _ _
  have ha : 0 < a := Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hn₁ hs₁) hs)
  have h₁ : (s : ℤ) * a = (n₁ : ℤ) := by
    dsimp only [a]
    exact_mod_cast Nat.mul_div_cancel_left' hs₁
  have h₂ : (s : ℤ) * b = (n₂ : ℤ) := by
    dsimp only [b]
    exact_mod_cast Nat.mul_div_cancel_left' hs₂
  have hcop : Int.gcd a b = 1 := by
    change Int.gcd ((n₁ / s : ℕ) : ℤ) ((n₂ / s : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left hn₁
  change p.1 * (n₂ : ℤ) - p.2 * (n₁ : ℤ) = q.1 * (n₂ : ℤ) - q.2 * (n₁ : ℤ) at h
  rw [← h₁, ← h₂] at h
  have hprod : b * (p.1 - q.1) = a * (p.2 - q.2) := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hs.ne')
    linear_combination h
  obtain ⟨t, ht⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one ⟨p.2 - q.2, hprod⟩ hcop
  have ht' : p.2 - q.2 = b * t := by
    apply mul_left_cancel₀ ha.ne'
    rw [← hprod, ht]
    ring
  change ∃ t : ℤ, p.1 = q.1 + a * t ∧ p.2 = q.2 + b * t
  exact ⟨t, by omega, by omega⟩

private theorem shortNumerators_card (K : ℕ) : (shortNumerators K).card = 2 * K + 1 := by
  rw [shortNumerators, Int.card_Icc]
  omega

/-- The fiber count includes the zero determinant. The denominator is the
step size in the first coordinate, before removing its common divisor. -/
theorem determinantFiber_card_le (K n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (d : ℤ) :
    ((determinantFiber K n₁ n₂ d).card : ℝ) ≤ 1 + 2 * K * n₁.gcd n₂ / n₁ := by
  let s := n₁.gcd n₂
  let a : ℤ := (n₁ / s : ℕ)
  have hs := Nat.gcd_pos_of_pos_left n₂ hn₁
  have hs₁ : s ∣ n₁ := Nat.gcd_dvd_left _ _
  have ha : 0 < a := Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hn₁ hs₁) hs)
  let E (p : ℤ × ℤ) := (p.1 + (K : ℤ)) / a
  let T := Icc (0 : ℤ) (2 * (K : ℤ) / a)
  have hcard : (determinantFiber K n₁ n₂ d).card ≤ T.card := by
    refine card_le_card_of_injOn E ?_ ?_
    · intro p hp
      have hb := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) ha.le, Int.ediv_le_ediv ha (by omega)⟩
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      obtain ⟨t, h₁, h₂⟩ := determinant_line hn₁ (hp'.trans hq'.symm)
      change p.1 = q.1 + a * t at h₁
      have hEt : E p = E q + t := by
        dsimp [E]
        rw [h₁, show q.1 + a * t + K = q.1 + K + a * t by ring,
          Int.add_mul_ediv_left _ _ ha.ne']
      have ht : t = 0 := by omega
      exact Prod.ext (by simpa [ht] using h₁) (by simpa [ht] using h₂)
  have hle : 0 ≤ 2 * (K : ℤ) / a := Int.ediv_nonneg (by positivity) ha.le
  have hT : (T.card : ℤ) = 2 * (K : ℤ) / a + 1 := by
    simpa [T] using Int.card_Icc_of_le 0 (2 * (K : ℤ) / a) (by omega)
  have haR : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hquot : (((2 * (K : ℤ) / a : ℤ) : ℝ)) ≤ 2 * (K : ℝ) / (a : ℝ) := by
    apply (le_div_iff₀ haR).2
    norm_cast
    exact Int.ediv_mul_le _ ha.ne'
  have hmul : (a : ℝ) * (s : ℝ) = n₁ := by
    dsimp only [a]
    exact_mod_cast Nat.div_mul_cancel hs₁
  have hscale : 2 * (K : ℝ) / (a : ℝ) = 2 * (K : ℝ) * (s : ℝ) / n₁ := by
    have hnR : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
    field_simp
    nlinarith only [congrArg (fun z : ℝ => (2 * (K : ℝ)) * z) hmul]
  have hTR : (T.card : ℝ) = (((2 * (K : ℤ) / a : ℤ) : ℝ)) + 1 := by exact_mod_cast hT
  calc
    _ ≤ (T.card : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ 1 + 2 * K * n₁.gcd n₂ / n₁ := by rw [hTR]; linarith only [hquot, hscale]

theorem shortDeterminant_abs_le {K n₁ n₂ : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ shortNumerators K ×ˢ shortNumerators K) :
    |(shortDeterminant n₁ n₂ p : ℝ)| ≤ (K : ℝ) * (n₁ + n₂ : ℕ) := by
  have h (k : ℤ) (hk : k ∈ shortNumerators K) : |(k : ℝ)| ≤ K := by
    have hk' := mem_Icc.mp hk
    exact abs_le.mpr ⟨by exact_mod_cast hk'.1, by exact_mod_cast hk'.2⟩
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  unfold shortDeterminant
  push_cast
  calc
    _ ≤ |(p.1 : ℝ) * n₂| + |(p.2 : ℝ) * n₁| := abs_sub _ _
    _ = |(p.1 : ℝ)| * n₂ + |(p.2 : ℝ)| * n₁ := by simp [abs_mul]
    _ ≤ (K : ℝ) * n₂ + (K : ℝ) * n₁ := by gcongr <;> exact h _ ‹_›
    _ = _ := by ring

theorem shortDeterminant_mem {K n₁ n₂ : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ shortNumerators K ×ˢ shortNumerators K) :
    shortDeterminant n₁ n₂ p ∈ shortNumerators (K * (n₁ + n₂)) := by
  have h := abs_le.mp (shortDeterminant_abs_le (n₁ := n₁) (n₂ := n₂) hp)
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem norm_determinantCoeff_le {K n₁ n₂ : ℕ} {W : ℤ × ℤ → ℂ} {U : ℝ}
    (hW : ∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ‖W p‖ ≤ U) (d : ℤ) :
    ‖determinantCoeff K n₁ n₂ W d‖ ≤ (determinantFiber K n₁ n₂ d).card * U := by
  refine (norm_sum_le_of_le _ fun p hp => hW p (mem_filter.mp hp).1).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, determinantFiber]

/-- Bound the squared coefficient mass on any determinant subset, using
the maximum size of a fiber times the total number of pairs. -/
theorem sum_norm_determinantCoeff_sq_le {K n₁ n₂ : ℕ} {W : ℤ × ℤ → ℂ} {U : ℝ}
    (hn₁ : 0 < n₁)
    (hW : ∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ‖W p‖ ≤ U) (D : Finset ℤ) :
    (∑ d ∈ D, ‖determinantCoeff K n₁ n₂ W d‖ ^ 2) ≤
      (1 + 2 * K * n₁.gcd n₂ / n₁) * (2 * K + 1) ^ 2 * U ^ 2 := by
  let M : ℝ := 1 + 2 * K * n₁.gcd n₂ / n₁
  let N (d : ℤ) : ℝ := (determinantFiber K n₁ n₂ d).card
  have hN : ∀ d, N d ≤ M := fun d => determinantFiber_card_le K n₁ n₂ hn₁ d
  have hmass : (∑ d ∈ D, N d) ≤ (2 * (K : ℝ) + 1) ^ 2 := by
    have hc : (∑ d ∈ D, (determinantFiber K n₁ n₂ d).card) ≤ (2 * K + 1) ^ 2 := by
      let S := (shortNumerators K) ×ˢ (shortNumerators K)
      have hf : (∑ d ∈ D, (determinantFiber K n₁ n₂ d).card) =
          (S.filter (fun p => shortDeterminant n₁ n₂ p ∈ D)).card := by
        simp only [determinantFiber, card_eq_sum_ones, S]
        exact sum_fiberwise_eq_sum_filter _ _ _ _
      rw [hf, pow_two, ← shortNumerators_card, ← card_product]
      exact card_filter_le _ _
    dsimp only [N]
    exact_mod_cast hc
  calc
    _ ≤ ∑ d ∈ D, M * N d * U ^ 2 := by
      refine sum_le_sum fun d _ => ?_
      calc
        _ ≤ (N d * U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_determinantCoeff_le hW d) _
        _ = N d * N d * U ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hN d) (by dsimp [N]; positivity)) (sq_nonneg _)
    _ = M * (∑ d ∈ D, N d) * U ^ 2 := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by dsimp only [M] at *; gcongr

end

end Goldbach.DS7
