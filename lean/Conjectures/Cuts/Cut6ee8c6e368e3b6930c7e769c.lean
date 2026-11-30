import Mathlib

-- 拆题：把主弧补集上的单侧亏损按分母大小二分。
-- 前提一：补集中仍靠近分母 q 不超过 向下取整 m^(1/4) 的有理点的部分（近有理过渡段）。
-- 前提二：补集中偏离所有这些有理点的部分（远段，典型地需要大型次弧估计）。
-- 两段解析工具不同，可独立攻；本文件用补集的二分与 indicator 积分可加性把两段合回原命题。

theorem Conjectures.Cuts.Cut6ee8c6e368e3b6930c7e769c
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); have x12 : ℕ → ℕ := fun (x12 : ℕ) => ⌊(↑x12 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x12 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x3 x13) : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -((x6 / 2) * ↑x11) ≤ (intervalIntegral (((x4 x11)ᶜ ∩ x13 x11).indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re)
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); have x12 : ℕ → ℕ := fun (x12 : ℕ) => ⌊(↑x12 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x12 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x3 x13) : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -((x6 / 2) * ↑x11) ≤ (intervalIntegral (((x4 x11)ᶜ \ x13 x11).indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) := by
  intro x1 x2 x3 x4 x5 x6 hx6
  obtain ⟨N₁, k₁⟩ := h₁ x6 hx6
  obtain ⟨N₂, k₂⟩ := h₂ x6 hx6
  refine ⟨max N₁ N₂, ?_⟩
  intro k hk
  let m : ℕ := 2 ^ k
  have a₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have a₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
  let Q₂ : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let A₂ : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₂ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (x3 n : ℝ) / ((q : ℝ) * (n : ℝ))}
  have cutMeas : ∀ (X : ℕ) (ρ n : ℝ),
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * n)} := by
    intro X ρ n
    have h : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * n)}
        = ⋃ q : ℕ, ⋃ a : ℕ, ({t : ℝ | 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q} ∩
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * n)}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [h]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ?_
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have cutAdd : ∀ (g : ℝ → ℂ), Continuous g → ∀ (P R : Set ℝ),
      MeasurableSet P → MeasurableSet R → Disjoint P R →
      (intervalIntegral (fun t => (P ∪ R).indicator g t) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re =
        (intervalIntegral (fun t => P.indicator g t) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re +
        (intervalIntegral (fun t => R.indicator g t) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re := by
    intro g hg P R hP hR hd
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (fun t => D.indicator g t) MeasureTheory.MeasureSpace.volume 0 1 := by
      intro D hD
      have h0 := hg.intervalIntegrable (μ := MeasureTheory.MeasureSpace.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hD
    have hfun : (fun t => (P ∪ R).indicator g t) = fun t => P.indicator g t + R.indicator g t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    rw [hfun, intervalIntegral.integral_add (hi P hP) (hi R hR), Complex.add_re]
  have hcont : Continuous (x5 m) := by
    simp only [x5, x1]
    fun_prop
  have mAr : MeasurableSet (x4 m) := cutMeas (x3 m) ((x3 m : ℝ)) (m : ℝ)
  have mAQ : MeasurableSet (A₂ m) := cutMeas (Q₂ m) ((x3 m : ℝ)) (m : ℝ)
  have mC : MeasurableSet ((x4 m)ᶜ) := mAr.compl
  have mP : MeasurableSet ((x4 m)ᶜ ∩ A₂ m) := mC.inter mAQ
  have mR : MeasurableSet ((x4 m)ᶜ \ A₂ m) := mC.diff mAQ
  have e1 : (x4 m)ᶜ = ((x4 m)ᶜ ∩ A₂ m) ∪ ((x4 m)ᶜ \ A₂ m) := by
    rw [Set.inter_union_sdiff]
  have d1 : Disjoint ((x4 m)ᶜ ∩ A₂ m) ((x4 m)ᶜ \ A₂ m) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.2 ht.2
  let J : Set ℝ → ℝ := fun A => (intervalIntegral (A.indicator (x5 m)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re
  have key : J ((x4 m)ᶜ) = J ((x4 m)ᶜ ∩ A₂ m) + J ((x4 m)ᶜ \ A₂ m) := by
    have hJd : ∀ A : Set ℝ,
        J A = (intervalIntegral (A.indicator (x5 m)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re :=
      fun A => rfl
    rw [hJd, hJd, hJd]
    conv_lhs => rw [e1]
    rw [cutAdd (x5 m) hcont _ _ mP mR d1]
  have b₁ : -((x6 / 2) * (m : ℝ)) ≤ J ((x4 m)ᶜ ∩ A₂ m) := k₁ k a₁
  have b₂ : -((x6 / 2) * (m : ℝ)) ≤ J ((x4 m)ᶜ \ A₂ m) := k₂ k a₂
  have hcoef : x6 / 2 + x6 / 2 = x6 := by ring
  change -(x6 * (m : ℝ)) ≤ J ((x4 m)ᶜ)
  linarith [key, b₁, b₂, hcoef]
