import Conjectures.Goldbach.FrontierSkirtPolylogModuli
import Conjectures.Goldbach.WideSignedRemainderBridge

/-!
# 77d90a3a 的合法区域二分：父区域 R 按半区间 C = {t | t ≤ 1/2} 切成两半

父题记录语句的最后一块是 `x15 fun n => B n`，其中
`B n = ((x12 n \ x13 n) \ x10 n) \ x13 n`，
`x12 n = (x9 n \ x5 n) \ (x10 n \ x5 n)`，`x5` 是半径 `Q/(q n)` 的窄弧集，
`x9`/`x10` 是宽弧集（半径 `H/(q n)`，`H = 256 Q₁ Q`），`x13` 是加厚的平方根模数弧集。
注意 `x9` 的模数上界是 `Q₁ = ⌊n^{1/3}⌋`，`x10` 的是 `Q = (log₂(n+2))²`，且 `Q ≤ Q₁`；
所以 `B` 是「分母落在 `(Q, Q₁]` 附近、半径 `H/(q n)`」的那些 t，非空且测度正。

二分取 `C n = {t : ℝ | t ≤ 1/2}`：`B n = (B n ∩ C n) ∪ (B n \ C n)`，两半不交，
`B` 在 `1/2` 两侧都有点，故两个 child 都非平凡、互不相同、且都不含父语句。
预算 `-((e/8) n) + -((e/8) n) = -((e/4) n)` 正好合成父题的单侧下界。

归约只用到「indicator 积分在可测不交集上可加」，因此两个 child 可以独立假设。
-/

-- child 1 zh: 父区域与半区间之交集，在更强预算 −(e/8·n) 下的单侧下界。
-- child 1 en: The part of the parent region lying in the half interval, under the stronger budget -((e/8)n).
-- child 2 zh: 父区域落在半区间之外的部分，在更强预算 −(e/8·n) 下的单侧下界。
-- child 2 en: The part of the parent region outside the half interval, under the stronger budget -((e/8)n).

theorem Conjectures.Cuts.Cut481354cb2e61fb93adea7c58
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ (x10 x12 \ x5 x12); have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (8 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (((x12 x16 \ x13 x16) \ x10 x16) \ x13 x16) ∩ ({x17 : ℝ | x17 ≤ (1 : ℝ) / (2 : ℝ)})))
    (h₂ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ (x10 x12 \ x5 x12); have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (8 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (((x12 x16 \ x13 x16) \ x10 x16) \ x13 x16) \ ({x17 : ℝ | x17 ≤ (1 : ℝ) / (2 : ℝ)}))) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (4 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => ((x12 x16 \ x13 x16) \ x10 x16) \ x13 x16) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 e he
  obtain ⟨N₁, k₁⟩ := h₁ e he
  obtain ⟨N₂, k₂⟩ := h₂ e he
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- 父区域 R 与半区间 C
  set R : ℕ → Set ℝ := fun n => ((x12 n \ x13 n) \ x10 n) \ x13 n with hR
  set C : ℕ → Set ℝ := fun n => {t : ℝ | t ≤ (1 : ℝ) / (2 : ℝ)} with hC
  show -((e / 4) * (↑n : ℝ)) ≤ x14 n (R n)
  have b₁ : -((e / 8) * (↑n : ℝ)) ≤ x14 n (R n ∩ C n) := k₁ n a₁ hev
  have b₂ : -((e / 8) * (↑n : ℝ)) ≤ x14 n (R n \ C n) := k₂ n a₂ hev
  -- 这类弧集可测。
  have arcMeas : ∀ (X : ℕ) (ρ n : ℝ),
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
  have m5 : MeasurableSet (x5 n) := arcMeas (x4 n) ((x4 n : ℕ) : ℝ) (↑n : ℝ)
  have m9 : MeasurableSet (x9 n) := arcMeas (x7 n) ((x8 n : ℕ) : ℝ) (↑n : ℝ)
  have m10 : MeasurableSet (x10 n) := arcMeas (x4 n) ((x8 n : ℕ) : ℝ) (↑n : ℝ)
  have m13 : MeasurableSet (x13 n) :=
    arcMeas (x7 n) (((x4 n : ℕ) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ)) (↑n : ℝ)
  have mC : MeasurableSet (C n) := measurableSet_le measurable_id measurable_const
  have mR : MeasurableSet (R n) := ((((m9.diff m5).diff (m10.diff m5)).diff m13).diff m10).diff m13
  have mRI : MeasurableSet (R n ∩ C n) := mR.inter mC
  have mRJ : MeasurableSet (R n \ C n) := mR.diff mC
  -- indicator 积分在不交并上可加。
  have hcont : Continuous (x6 n) := by
    simp only [x6, x3, x2]
    fun_prop
  have addJ : ∀ (P Q : Set ℝ),
      MeasurableSet P → MeasurableSet Q → Disjoint P Q →
      x14 n (P ∪ Q) = x14 n P + x14 n Q := by
    intro P Q hP hQ hd
    set g : ℝ → ℂ := x6 n with hgdef
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (fun t => D.indicator g t) MeasureTheory.volume (0 : ℝ) 1 := by
      intro D hD
      have h0 := hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hD
    have hfun : (fun t => (P ∪ Q).indicator g t) = fun t => P.indicator g t + Q.indicator g t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    have hx : ∀ A : Set ℝ, x14 n A = (∫ t in (0 : ℝ)..1, A.indicator g t).re := fun A => rfl
    rw [hx, hx, hx, hfun, intervalIntegral.integral_add (hi P hP) (hi Q hQ), Complex.add_re]
  have hd : Disjoint (R n ∩ C n) (R n \ C n) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.2 ht.2
  have key : x14 n (R n) = x14 n (R n ∩ C n) + x14 n (R n \ C n) := by
    conv_lhs => rw [← Set.inter_union_sdiff (s := R n) (t := C n)]
    exact addJ _ _ mRI mRJ hd
  rw [key]
  linarith
