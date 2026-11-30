import Mathlib

/-!
# Conjectures.Cuts.Cut9222eb1e2a2ce04397286f50

## 命题（父）
大偶数 x5 中，在区间 Ico (x5 / 2) (2 * x5) 内的偶数 x8 里，
“表示数 reps(x8) 偏小（< c * x5 / (log x5)^2）”的个数被 C * x5^(37/50) 控制。

## 子命题
- h₁：同一界，但把计数窗口限制为左半段 Ico (x5 / 2) x5。
- h₂：同一界，但把计数窗口限制为右半段 Ico x5 (2 * x5)。

父窗口是两半之并，因此坏集合被两个半集合之并覆盖；
取 c = min c₁ c₂ 使父语义更强（集合更小），再用基数并集次可加性相加，
得 C = C₁ + C₂。两个子命题各自仍需独立的幂节省，不是削弱。
-/
theorem Conjectures.Cuts.Cut9222eb1e2a2ce04397286f50
    (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) x5 | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ))
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico x5 ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) :
    have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ) := by
  simp only [] at h₁ h₂ ⊢
  obtain ⟨x2L, x3L, h2L, h3L, x4L, hNL⟩ := h₁
  obtain ⟨x2R, x3R, h2R, h3R, x4R, hNR⟩ := h₂
  refine ⟨min x2L x2R, x3L + x3R, lt_min h2L h2R, (add_pos h3L h3R), max x4L x4R, ?_⟩
  intro x5 h5 hEven
  have hL := hNL x5 (le_trans (le_max_left x4L x4R) h5) hEven
  have hR := hNR x5 (le_trans (le_max_right x4L x4R) h5) hEven
  have hq : (0 : ℝ) ≤ (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := div_nonneg (by positivity) (by positivity)
  have hmultL : min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) ≤ x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by
    have hm := mul_le_mul_of_nonneg_right (min_le_left x2L x2R) hq
    calc min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) = min x2L x2R * ((↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := by ring
      _ ≤ x2L * ((↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := hm
      _ = x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by ring
  have hmultR : min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) ≤ x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by
    have hm := mul_le_mul_of_nonneg_right (min_le_right x2L x2R) hq
    calc min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) = min x2L x2R * ((↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := by ring
      _ ≤ x2R * ((↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := hm
      _ = x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by ring
  have hsub : (Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) ⊆ (Finset.Ico (x5 / (2 : ℕ)) x5).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) ∪ (Finset.Ico x5 ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hn ⊢
    obtain ⟨⟨h1n, h2n⟩, hEv, hlt⟩ := hn
    have hltL : (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := lt_of_lt_of_le hlt hmultL
    have hltR : (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := lt_of_lt_of_le hlt hmultR
    by_cases hle : n < x5
    · exact Or.inl ⟨⟨h1n, hle⟩, hEv, hltL⟩
    · exact Or.inr ⟨⟨by omega, h2n⟩, hEv, hltR⟩
  have hcard := Finset.card_le_card hsub
  have hcard2 : ((Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card ≤ ((Finset.Ico (x5 / (2 : ℕ)) x5).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card + ((Finset.Ico x5 ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card :=
    le_trans hcard (Finset.card_union_le ((Finset.Ico (x5 / (2 : ℕ)) x5).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))) ((Finset.Ico x5 ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))))
  have hc : (↑((Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < min x2L x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card : ℝ) ≤ (↑((Finset.Ico (x5 / (2 : ℕ)) x5).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card : ℝ) + (↑((Finset.Ico x5 ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card : ℝ) := by
    exact_mod_cast hcard2
  have bL : (↑((Finset.Ico (x5 / (2 : ℕ)) x5).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2L * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card : ℝ) ≤ x3L * (↑x5 : ℝ) ^ (37 / 50 : ℝ) := hL
  have bR : (↑((Finset.Ico x5 ((2 : ℕ) * x5)).filter (fun n => Even n ∧ (↑({y ∈ Finset.Icc (2 : ℕ) n | Nat.Prime y ∧ Nat.Prime (n - y)}.card) : ℝ) < x2R * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ))).card : ℝ) ≤ x3R * (↑x5 : ℝ) ^ (37 / 50 : ℝ) := hR
  have hring : x3L * (↑x5 : ℝ) ^ (37 / 50 : ℝ) + x3R * (↑x5 : ℝ) ^ (37 / 50 : ℝ) =
      (x3L + x3R) * (↑x5 : ℝ) ^ (37 / 50 : ℝ) := by ring
  linarith [hc, bL, bR, hring]
