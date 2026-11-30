import Mathlib

-- 父目标 / parent: 平方根模数弧族 x7 n 与原宽弧族 x6 n 的并集之外，对角系数的单侧 o(n) 下界。
-- 二分 / bisection: 父集合 M n = (x7 n ∪ x6 n)ᶜ 按第三条弧族
--   C n = x5 (4 * ⌊√n / log⁴(n+2)⌋₊) n
-- 分成互不相交的两块（M n = (M n ∩ C n) ∪ (M n \ C n)）：
--   * M n ∩ C n  = 主弧外壳：被加厚四倍的平方根模数弧覆盖、但落在原弧族之外的那一圈；
--   * M n \ C n = 远小弧：加厚主弧之外的真正次弧区域。
-- C n 与 x7 n = x5 ⌊√n/log⁴(n+2)⌋₊ n 同形，只把模数上界扩大四倍（半径也随之扩大四倍），
-- 故 x7 n ⊆ C n，外壳非空；两块都真正是父集合的一部分，预算各 e/2，e/2 + e/2 = e。
-- 归约只用到 indicator 在可测集上的可加性（局部 helper cutMeas / cutAdd），
-- 不含父命题作子项，也不重复父命题。

-- child 1 zh: 主弧外壳 (x7 n ∪ x6 n)ᶜ ∩ C n 上的积分实部，在更强预算 -(e/2)n 下有无条件单侧下界。
-- child 1 en: Stronger-budget -((e/2)n) unconditional floor on the major-arc shell
--            (x7 n ∪ x6 n)ᶜ ∩ C n, C the sqrt-modulus arc family with four times the modulus range.
-- child 2 zh: 远小弧 (x7 n ∪ x6 n)ᶜ \ C n 上的积分实部，在更强预算 -(e/2)n 下有无条件单侧下界。
-- child 2 en: Stronger-budget -((e/2)n) unconditional floor on the far minor arcs
--            (x7 n ∪ x6 n)ᶜ \ C n.

theorem Conjectures.Cuts.Cutacdcb5f5705eb8cc5eb10c15
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -((x9 / 2) * (↑x12 : ℝ)) ≤ (x8 ((x7 x12 ∪ x6 x12)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑x12 : ℝ) / (↑(Nat.log (2 : ℕ) (x12 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) x12) x12 x12).re)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -((x9 / 2) * (↑x12 : ℝ)) ≤ (x8 ((x7 x12 ∪ x6 x12)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑x12 : ℝ) / (↑(Nat.log (2 : ℕ) (x12 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) x12) x12 x12).re) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 ∪ x6 x12)ᶜ x12 x12).re := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hx9
  obtain ⟨N₁, k₁⟩ := h₁ x9 hx9
  obtain ⟨N₂, k₂⟩ := h₂ x9 hx9
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- helper: every arc family x5 X m is measurable (same shape for x6, x7 and C).
  have cutMeas : ∀ (X m : ℕ), MeasurableSet (x5 X m) := by
    intro X m
    have h : x5 X m = ⋃ q : ℕ, ⋃ a : ℕ, ({t : ℝ | 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q} ∩
        {t : ℝ | |t - (a : ℝ)/(q : ℝ)| ≤
          (↑((256 : ℕ) * X * Nat.log (2 : ℕ) (m + (2 : ℕ)) ^ (2 : ℕ)) : ℝ)/((q : ℝ)*(m : ℝ))}) := by
      ext t
      simp only [x5, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [h]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ?_
    exact measurableSet_le (by fun_prop) (by fun_prop)
  -- helper: the real part of the indicator integral is additive over disjoint measurable sets.
  have cutAdd : ∀ (g : ℝ → ℂ), Continuous g → ∀ (P R : Set ℝ),
      MeasurableSet P → MeasurableSet R → Disjoint P R →
      (intervalIntegral (fun t => (P ∪ R).indicator g t) (0:ℝ) 1 MeasureTheory.volume).re =
        (intervalIntegral (fun t => P.indicator g t) (0:ℝ) 1 MeasureTheory.volume).re +
        (intervalIntegral (fun t => R.indicator g t) (0:ℝ) 1 MeasureTheory.volume).re := by
    intro g hg P R hP hR hd
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (fun t => D.indicator g t) MeasureTheory.volume 0 1 := by
      intro D hD
      have h0 := hg.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hD
    have hfun : (fun t => (P ∪ R).indicator g t) = fun t => P.indicator g t + R.indicator g t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    rw [hfun, intervalIntegral.integral_add (hi P hP) (hi R hR), Complex.add_re]
  -- continuity of the coefficient x4 n n.
  have hcont : Continuous (x4 n n) := by
    simp only [x4, x3, x2]
    fun_prop
  have mArc : MeasurableSet ((x7 n ∪ x6 n)ᶜ) :=
    ((cutMeas _ n).union (cutMeas _ n)).compl
  have mC : MeasurableSet (x5 ((4 : ℕ) * ⌊√(↑n : ℝ) / (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^
      (4 : ℕ)⌋₊) n) := cutMeas _ n
  have mP : MeasurableSet ((x7 n ∪ x6 n)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
      (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) := mArc.inter mC
  have mQ : MeasurableSet ((x7 n ∪ x6 n)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
      (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) := mArc.diff mC
  -- the split: the parent's set is the disjoint union of the two child sets.
  have e1 : (x7 n ∪ x6 n)ᶜ = ((x7 n ∪ x6 n)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
        (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) ∪
      ((x7 n ∪ x6 n)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
        (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) := by
    rw [Set.inter_union_sdiff]
  have d1 : Disjoint ((x7 n ∪ x6 n)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
        (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n)
      ((x7 n ∪ x6 n)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
        (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.2 ht.2
  have key : (x8 ((x7 n ∪ x6 n)ᶜ) n n).re =
      (x8 ((x7 n ∪ x6 n)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
          (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) n n).re +
      (x8 ((x7 n ∪ x6 n)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
          (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) n n).re := by
    conv_lhs => rw [e1]
    exact cutAdd (x4 n n) hcont _ _ mP mQ d1
  have b₁ : -((x9/2) * (n:ℝ)) ≤ (x8 ((x7 n ∪ x6 n)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
      (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) n n).re := k₁ n a₁ hev
  have b₂ : -((x9/2) * (n:ℝ)) ≤ (x8 ((x7 n ∪ x6 n)ᶜ \ x5 ((4 : ℕ) * ⌊√(↑n : ℝ) /
      (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) n) n n).re := k₂ n a₂ hev
  have hcoef : x9/2 + x9/2 = x9 := by ring
  linarith [key, b₁, b₂, hcoef]
