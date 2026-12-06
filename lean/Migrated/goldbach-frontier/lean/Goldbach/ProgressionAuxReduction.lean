import Goldbach.Defs2

namespace Goldbach.Progression

open Finset
open scoped Classical

lemma log_scale_ge_one {X : ℕ} (hX : 3 ≤ X) : 1 ≤ Real.log (2 * (X : ℝ)) := by
  have h : (4 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (show 4 ≤ 2 * X by omega)
  calc
    1 ≤ Real.log 4 := by
      have h₂ := Real.log_two_gt_d9
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num at *
      linarith
    _ ≤ _ := Real.log_le_log (by norm_num) h

lemma one_le_length_power {H : ℕ} (hH : 0 < H) :
    1 ≤ (H : ℝ) ^ (2 / 3 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)

noncomputable def hits (E : Finset ℕ) (n₀ d H : ℕ) : Finset ℕ :=
  (range H).filter (fun j => n₀ + d * j ∈ E)

/-- A bound on short progressions starting in the target interval suffices for general
progressions. The length of every translated piece is at most the original length. -/
theorem reduce_to_short {E : ℕ → Finset ℕ}
    (hE : ∀ X, E X ⊆ Icc X (2 * X)) {C : ℝ} {B : ℕ} (hC : 1 ≤ C)
    (hshort : ∀ X n₀ d H : ℕ, 3 ≤ X → 0 < d → 0 < H → 32 * (d * H) ≤ X →
      X ≤ n₀ → n₀ ≤ 2 * X →
      ((hits (E X) n₀ d H).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (X : ℝ)) ^ B) :
    ∀ X n₀ d H : ℕ, 3 ≤ X → 0 < d →
      ((hits (E X) n₀ d H).card : ℝ) ≤
        64 * C * (H : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (X : ℝ)) ^ B := by
  intro X n₀ d H hX hd
  let A := hits (E X) n₀ d H
  let L := Real.log (2 * (X : ℝ))
  let P := (H : ℝ) ^ (2 / 3 : ℝ)
  have hA (j : ℕ) (hj : j ∈ A) : j < H ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X := by
    have h := mem_filter.mp hj
    exact ⟨mem_range.mp h.1, mem_Icc.mp (hE X h.2)⟩
  change (A.card : ℝ) ≤ 64 * C * P * L ^ B
  rcases A.eq_empty_or_nonempty with hA0 | hA0
  · simp only [hA0, card_empty, Nat.cast_zero]
    dsimp [P, L]
    have hlog := log_scale_ge_one hX
    positivity
  let j₀ := A.min' hA0
  have hj₀ : j₀ ∈ A := min'_mem _ _
  have hH : 0 < H := (Nat.zero_le j₀).trans_lt (hA j₀ hj₀).1
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hP : 1 ≤ P := one_le_length_power hH
  have hLpow : 1 ≤ L ^ B := one_le_pow₀ hL
  have hgap (j : ℕ) (hj : j ∈ A) : d * (j - j₀) ≤ X := by
    have hmin : j₀ ≤ j := min'_le _ _ hj
    have hbound := (hA j hj).2.2
    have hstart := (hA j₀ hj₀).2.1
    rw [Nat.mul_sub_left_distrib]
    omega
  let K := X / (32 * d)
  have hdiv : X < 32 * d * (K + 1) := Nat.lt_mul_div_succ X (Nat.mul_pos (by decide) hd)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have hsmall : X < 32 * d := by simpa [hK] using hdiv
    have hcard : A.card ≤ 32 := by
      rw [← card_range 32]
      apply card_le_card_of_injOn (fun j => j - j₀)
      · intro j hj
        apply mem_range.mpr
        have hm : d * (j - j₀) < d * 32 := by
          simpa [Nat.mul_comm d 32] using (hgap j hj).trans_lt hsmall
        exact Nat.lt_of_mul_lt_mul_left hm
      · intro i hi j hj hij
        have hi' : j₀ ≤ i := min'_le _ _ hi
        have hj' : j₀ ≤ j := min'_le _ _ hj
        change i - j₀ = j - j₀ at hij
        omega
    have hprod : 1 ≤ C * P * L ^ B := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC hP) hLpow
    have hcast : (A.card : ℝ) ≤ 32 := by exact_mod_cast hcard
    calc
      _ ≤ 32 := hcast
      _ ≤ 64 * (C * P * L ^ B) := by linarith
      _ = _ := by ring
  let bucket := fun j => (j - j₀) / K
  have hmem (j : ℕ) (hj : j ∈ A) : bucket j ∈ range 64 := by
    apply mem_range.mpr
    have hKK : K + 1 ≤ 2 * K := by omega
    have hb : X < d * (64 * K) := hdiv.trans_le (by
      calc
        32 * d * (K + 1) ≤ 32 * d * (2 * K) := Nat.mul_le_mul_left _ hKK
        _ = _ := by ring)
    have h := Nat.lt_of_mul_lt_mul_left ((hgap j hj).trans_lt hb)
    exact (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm K 64] using h)
  have hbucket (k : ℕ) :
      ((A.filter fun j => bucket j = k).card : ℝ) ≤ C * P * L ^ B := by
    let D := A.filter (fun j => bucket j = k)
    change (D.card : ℝ) ≤ _
    rcases D.eq_empty_or_nonempty with hD | hD
    · simp only [hD, card_empty, Nat.cast_zero]
      positivity
    let i := D.min' hD
    have hi : i ∈ D := min'_mem _ _
    have hiA := (mem_filter.mp hi).1
    have hiH := (hA i hiA).1
    have hij₀ : j₀ ≤ i := min'_le _ _ hiA
    let J := min H K
    have hJ : 0 < J := lt_min hH hK
    have hdJ : 32 * (d * J) ≤ X := by
      calc
        32 * (d * J) ≤ 32 * (d * K) := by gcongr; exact min_le_right _ _
        _ = X / (32 * d) * (32 * d) := by dsimp [K]; ring
        _ ≤ X := Nat.div_mul_le_self _ _
    have hsubcard : D.card ≤ (hits (E X) (n₀ + d * i) d J).card := by
      apply card_le_card_of_injOn (fun j => j - i)
      · intro j hj
        have hjA := (mem_filter.mp hj).1
        have hjH := (hA j hjA).1
        have hij : i ≤ j := min'_le _ _ hj
        have hj₀' : j₀ ≤ j := min'_le _ _ hjA
        have hlow : k * K ≤ i - j₀ := by
          apply (Nat.le_div_iff_mul_le hK).mp
          exact le_of_eq (mem_filter.mp hi).2.symm
        have hhigh : j - j₀ < (k + 1) * K := by
          apply (Nat.div_lt_iff_lt_mul hK).mp
          exact (mem_filter.mp hj).2 ▸ Nat.lt_succ_self k
        have hlt : j - i < J := by
          apply lt_min
          · omega
          · rw [Nat.add_mul, Nat.one_mul] at hhigh
            omega
        have htarget : n₀ + d * i + d * (j - i) = n₀ + d * j := by
          rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hij]
        exact mem_filter.mpr ⟨mem_range.mpr hlt, htarget ▸ (mem_filter.mp hjA).2⟩
      · intro x hx y hy hxy
        have hx' : i ≤ x := min'_le _ _ hx
        have hy' : i ≤ y := min'_le _ _ hy
        change x - i = y - i at hxy
        omega
    have hpiece := hshort X (n₀ + d * i) d J hX hd hJ hdJ (hA i hiA).2.1 (hA i hiA).2.2
    have hcast : (D.card : ℝ) ≤ ((hits (E X) (n₀ + d * i) d J).card : ℝ) := by
      exact_mod_cast hsubcard
    have hpower : (J : ℝ) ^ (2 / 3 : ℝ) ≤ P :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)
    exact hcast.trans (hpiece.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity)))
  calc
    (A.card : ℝ) = ∑ k ∈ range 64, ((A.filter fun j => bucket j = k).card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_fiberwise hmem)
    _ ≤ ∑ _k ∈ range 64, C * P * L ^ B := sum_le_sum fun k _ => hbucket k
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Goldbach.Progression
