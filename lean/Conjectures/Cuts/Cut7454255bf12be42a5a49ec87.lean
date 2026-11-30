import Mathlib

-- child 1 zh: 无等差数列约束的情形 d = 1：同一压缩指标区间里缺少陈氏素数对表示的例外指标具有幂节省。这是不带指定剩余类的双陈素数例外集估计。
-- child 1 en: The unrestricted case d = 1: the exceptional indices without a Chen-prime pair representation in the same compressed index range have a power saving. This is the two-Chen exceptional-set estimate without prescribed classes.
-- child 2 zh: 真正的指定等差数列 2 ≤ d ≤ (log X)^k：同一幂节省例外集估计。这一段承载等差数列约束的全部内容，需要对模数一致的筛法输入。
-- child 2 en: Genuine prescribed progressions 2 ≤ d ≤ (log X)^k: the same power-saving exceptional-set estimate. This part carries all content of the progression constraint and needs sieve input uniform in the modulus.

theorem Conjectures.Cuts.Cut7454255bf12be42a5a49ec87
    (h₁ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 → x9 = (1 : ℕ) →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 → (2 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)) := by
  dsimp only at h₁ h₂ ⊢
  intro k
  obtain ⟨δ₁, hδ₁, hδ₁', N₁, k₁⟩ := h₁ k
  obtain ⟨δ₂, hδ₂, hδ₂', N₂, k₂⟩ := h₂ k
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left _ _) hδ₁', max N₁ N₂,
    fun X hX d r₁ r₂ hd hd6 hdk hr₁ hr₂ hcop => ?_⟩
  have key : ∀ (c : ℕ) (δ' : ℝ), δ' < 1 → min δ₁ δ₂ ≤ δ' →
      (c : ℝ) ≤ ((X : ℝ) / (d : ℝ)) ^ (1 - δ') →
      (c : ℝ) ≤ ((X : ℝ) / (d : ℝ)) ^ (1 - min δ₁ δ₂) := by
    intro c δ' h1 hm hc
    have hy0 : (0 : ℝ) ≤ (X : ℝ) / (d : ℝ) := by positivity
    by_cases hy : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ)
    · exact hc.trans (Real.rpow_le_rpow_of_exponent_le hy (by linarith))
    · push_neg at hy
      have hlt : ((X : ℝ) / (d : ℝ)) ^ (1 - δ') < 1 := Real.rpow_lt_one hy0 hy (by linarith)
      have hc1 : c < 1 := by exact_mod_cast lt_of_le_of_lt hc hlt
      have hc0 : c = 0 := by omega
      rw [hc0, Nat.cast_zero]
      exact Real.rpow_nonneg hy0 _
  by_cases h1d : d = 1
  · exact key _ δ₁ hδ₁' (min_le_left _ _)
      (k₁ X (le_trans (le_max_left _ _) hX) d r₁ r₂ hd h1d hd6 hdk hr₁ hr₂ hcop)
  · have h2d : 2 ≤ d := by omega
    exact key _ δ₂ hδ₂' (min_le_right _ _)
      (k₂ X (le_trans (le_max_right _ _) hX) d r₁ r₂ hd h2d hd6 hdk hr₁ hr₂ hcop)
