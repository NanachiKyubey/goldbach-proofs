import Mathlib

/-!
# 任务 Conjectures.Cuts.Cut46d0278f9be45dd6ea3b5433

把题目所述区间在 x4 + x4 / 4 处一分为二：左半要求元素满足 x6 ≤ x4 + x4 / 4，
右半要求 ¬ x6 ≤ x4 + x4 / 4。两个子命题各自要求同一幂节省密度界，
合起来由并集基数上界与实数幂函数单调性得到原命题。子命题不是对原命题的减弱：
每个半边仍需独立的密度估计，且两侧的幂指数与常数由子命题各自给出。

child 1: 区间左半（x6 ≤ x4 + x4 / 4）中的例外数满足同一幂节省界。
child 2: 区间右半（¬ x6 ≤ x4 + x4 / 4）中的例外数满足同一幂节省界。

The range is halved at x4 + x4 / 4. Each half carries its own power-saving
density bound; a union cardinality bound plus monotonicity of x ^ s in s for
base at least one assembles the goal.
-/

theorem Conjectures.Cuts.Cut46d0278f9be45dd6ea3b5433
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1))
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ))}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  classical
  obtain ⟨x1L, x2L, hL0, hL1, hL2, x3L, hL⟩ := h₁
  obtain ⟨x1R, x2R, hR0, hR1, hR2, x3R, hR⟩ := h₂
  refine ⟨min x1L x1R, x2L + x2R, ?_, ?_, ?_, ?_⟩
  · exact lt_min hL0 hR0
  · exact lt_of_le_of_lt (min_le_left x1L x1R) hL1
  · exact add_pos hL2 hR2
  · refine ⟨max (max x3L x3R) 1, ?_⟩
    intro x4 hx4
    have hx4L : x3L ≤ x4 := le_trans (le_trans (le_max_left x3L x3R) (le_max_left (max x3L x3R) 1)) hx4
    have hx4R : x3R ≤ x4 := le_trans (le_trans (le_max_right x3L x3R) (le_max_left (max x3L x3R) 1)) hx4
    have hx41 : 1 ≤ x4 := le_trans (le_max_right (max x3L x3R) 1) hx4
    have bL : (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) ≤ x2L * (x4 : ℝ) ^ ((1 : ℝ) - x1L) := hL x4 hx4L
    have bR : (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) ≤ x2R * (x4 : ℝ) ^ ((1 : ℝ) - x1R) := hR x4 hx4R
    have hsub : ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)))) ⊆ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))) ∪ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
      tauto
    have hcard : ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)))).card ≤ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))).card + ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))).card := by
      have h1 : ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)))).card ≤ (((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))) ∪ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ)))).card := Finset.card_le_card hsub
      have h2 : (((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))) ∪ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ)))).card ≤ ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))).card + ((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))).card := Finset.card_union_le _ _
      omega
    have hcast : (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)))).card) : ℝ) ≤ (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) + (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) := by
      exact_mod_cast hcard
    have hx41R : (1 : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast hx41
    have eL : (1 : ℝ) - x1L ≤ (1 : ℝ) - min x1L x1R := by
      have h : min x1L x1R ≤ x1L := min_le_left _ _
      linarith
    have eR : (1 : ℝ) - x1R ≤ (1 : ℝ) - min x1L x1R := by
      have h : min x1L x1R ≤ x1R := min_le_right _ _
      linarith
    have pL : (x4 : ℝ) ^ ((1 : ℝ) - x1L) ≤ (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) :=
      Real.rpow_le_rpow_of_exponent_le hx41R eL
    have pR : (x4 : ℝ) ^ ((1 : ℝ) - x1R) ≤ (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) :=
      Real.rpow_le_rpow_of_exponent_le hx41R eR
    have mL : x2L * (x4 : ℝ) ^ ((1 : ℝ) - x1L) ≤ x2L * (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) :=
      mul_le_mul_of_nonneg_left pL (le_of_lt hL2)
    have mR : x2R * (x4 : ℝ) ^ ((1 : ℝ) - x1R) ≤ x2R * (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) :=
      mul_le_mul_of_nonneg_left pR (le_of_lt hR2)
    calc (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)))).card) : ℝ)
        ≤ (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) + (↑(((Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ))).filter (fun x6 => x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬ x6 ≤ x4 + x4 / (4 : ℕ))).card) : ℝ) := hcast
      _ ≤ x2L * (x4 : ℝ) ^ ((1 : ℝ) - x1L) + x2R * (x4 : ℝ) ^ ((1 : ℝ) - x1R) := add_le_add bL bR
      _ ≤ x2L * (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) + x2R * (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) := add_le_add mL mR
      _ = (x2L + x2R) * (x4 : ℝ) ^ ((1 : ℝ) - min x1L x1R) := by ring
