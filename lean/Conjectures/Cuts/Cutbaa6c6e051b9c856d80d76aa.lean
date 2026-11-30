import Mathlib

-- child 1 zh: 长窗口情形，窗长至少为起点的平方根。
-- child 1 en: Long-window case, where the window length is at least the square root of the start.
-- child 2 zh: 短窗口情形，窗长至多为起点的平方根。
-- child 2 en: Short-window case, where the window length is at most the square root of the start.

theorem Conjectures.Cuts.Cutbaa6c6e051b9c856d80d76aa
    (hLong : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
        Real.sqrt (X : ℝ) ≤ (H : ℝ) →
        (Set.ncard {n : ℕ | n ∈ Finset.Icc (X - H) X ∧ Even n ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n} : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A)
    (hShort : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
        (H : ℝ) ≤ Real.sqrt (X : ℝ) →
        (Set.ncard {n : ℕ | n ∈ Finset.Icc (X - H) X ∧ Even n ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n} : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :
    (by
      classical
      exact ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
          (((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n)).card : ℝ) ≤
            C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
  classical
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, hT₁⟩ := hLong ε hε A
  obtain ⟨C₂, hC₂, T₂, hT₂⟩ := hShort ε hε A
  refine ⟨max C₁ C₂, ?_, max T₁ T₂, ?_⟩
  · exact lt_max_iff.mpr (Or.inl hC₁)
  · intro X H hX hH hscale
    let P : ℕ → Prop := fun n : ℕ => Even n ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n
    have hset : (Set.ncard {n : ℕ | n ∈ Finset.Icc (X - H) X ∧ P n} : ℕ) =
        ((Finset.Icc (X - H) X).filter P).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
    change (((Finset.Icc (X - H) X).filter P).card : ℝ) ≤
      max C₁ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A
    have hbase : (0 : ℝ) < 1 + Real.log (X : ℝ) := by
      rcases Nat.eq_zero_or_pos X with hX0 | hXpos
      · simp only [hX0, Nat.cast_zero, Real.log_zero, add_zero]
        norm_num
      · have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hXpos)
        linarith
    have hden : (0 : ℝ) ≤ (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      have hH0 : (0 : ℝ) ≤ (H : ℝ) := by positivity
      have hpow : (0 : ℝ) < (1 + Real.log (X : ℝ)) ^ A := pow_pos hbase A
      exact div_nonneg hH0 hpow.le
    rcases le_total (H : ℝ) (Real.sqrt (X : ℝ)) with hle | hge
    · have hb := hT₂ X H (le_trans (le_max_right T₁ T₂) hX) hH hscale hle
      change ((Set.ncard {n : ℕ | n ∈ Finset.Icc (X - H) X ∧ P n} : ℕ) : ℝ)
        ≤ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A at hb
      rw [hset] at hb
      have hc : C₂ ≤ max C₁ C₂ := le_max_right C₁ C₂
      calc
        (((Finset.Icc (X - H) X).filter P).card : ℝ)
            ≤ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := hb
        _ = C₂ * ((H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ ≤ max C₁ C₂ * ((H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right hc hden
        _ = max C₁ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    · have hb := hT₁ X H (le_trans (le_max_left T₁ T₂) hX) hH hscale hge
      change ((Set.ncard {n : ℕ | n ∈ Finset.Icc (X - H) X ∧ P n} : ℕ) : ℝ)
        ≤ C₁ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A at hb
      rw [hset] at hb
      have hc : C₁ ≤ max C₁ C₂ := le_max_left C₁ C₂
      calc
        (((Finset.Icc (X - H) X).filter P).card : ℝ)
            ≤ C₁ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := hb
        _ = C₁ * ((H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ ≤ max C₁ C₂ * ((H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right hc hden
        _ = max C₁ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
