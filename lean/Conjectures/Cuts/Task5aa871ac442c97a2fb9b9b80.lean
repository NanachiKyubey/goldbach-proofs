import Mathlib
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.FrontierMedcoreBvBand

/-!
# 条件装配：inner floor（L-goldbach-cut-1d51ebd1d22728a5823d93de）

目标（task-9）：把 proof/geometry.lean 与 proof/analysis-skeleton.lean 合并为单文件、0 占位、可编译的
**条件定理** `inner_floor_of_mean_square`：显式 mean-square 假设 ⇒ `Floor (fun n => remainder n ∩ inner n)`。

文件结构：
- §1 规格定义（与 proof/spec.lean 逐字相同；仅一份）
- §2–§8 几何/测度/可加层：全文来自 proof/geometry.lean（作者 lean-geometer，无占位）
- §9 解析层定义（inner 半径 Wcut、核 K、壳层 shellLo/shellHi、模型 modelPoint/modelShell）
- §10 解析层真证引理（D 层恒等式、J 一侧界、M2 单弧模型积分、M3 模型实部展开、M5 Abel 尾和）
- §11 M1（核质量整体界，**已真证**）、M6（模型区下界：因 FrontierGrhMediumZones 无本地 olean，作为主定理显式 hypothesis）
- §12 壳层桥接（集合形式 ↔ 逐弧有限并、可测性、不交性）与条件主定理 `inner_floor_of_mean_square`
- 文件末：hypothesis 清单 + 缺口分级（见 /-! ## 状态报告 -/）

状态：**0 占位**。所有未证事项均为显式 hypothesis，见文件末清单与报告。
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory intervalIntegral Filter

namespace GoldbachInnerFloor

noncomputable section

open MeasureTheory intervalIntegral

/-! ## 1. 与冻结命题逐字对应的定义 -/

/-- 素权：w k = if k 素数 then log k else 0。 -/
def W (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- 相位 E x = e(x) = exp(2π i x)。 -/
def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- 指数和 S n u t = Σ_{k ≤ n} u k · e(k t)。 -/
def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))

/-- Q n = (log₂(n+2))²。 -/
def Q (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

/-- 主弧集：q ≤ Q n、半径 Q n / (q n) 的约分圆弧之并。 -/
def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 被积函数 f n t = S n W t ^ 2 · e(-n t)。 -/
def F (n : ℕ) (t : ℝ) : ℂ := (S n W t) ^ 2 * E (-(n : ℝ) * t)

/-- Q1 n = ⌊n^(1/3)⌋。 -/
def Q₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- H n = 256 Q1(n) Q(n)。 -/
def H (n : ℕ) : ℕ := 256 * Q₁ n * Q n

/-- 宽弧集：q ≤ Q1 n、半径 H n / (q n)。 -/
def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 低模宽带：q ≤ Q n、半径 H n / (q n)。 -/
def lowWideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- lowPart = lowWideArcs \ arcs。 -/
def lowPart (n : ℕ) : Set ℝ := lowWideArcs n \ arcs n

/-- remainder = (wideArcs \ arcs) \ lowPart。 -/
def remainder (n : ℕ) : Set ℝ := (wideArcs n \ arcs n) \ lowPart n

/-- inner：q ≤ Q1 n、半径 Q n · n^(1/6) / (q n) 的约分圆弧之并。 -/
def inner (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- J n A = Re ∫₀¹ 1_A(t) f n t。 -/
def J (n : ℕ) (A : Set ℝ) : ℝ :=
  (intervalIntegral (fun t => A.indicator (F n) t) (0 : ℝ) 1 MeasureTheory.volume).re

/-- 目标命题形状：∀ ε > 0, ∀ᶠ n, n 偶 → J n (A n) ≥ -ε n。 -/
def Floor (A : ℕ → Set ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ J n (A n)

/-! ## 2. 半径与初等算术事实 -/

/-- n ≥ 1 时 Q1 n ≥ 1。 -/
theorem one_le_Q₁ {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Q₁ n := by
  apply Nat.le_floor
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := (Real.one_rpow _).symm
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow zero_le_one hn1 (by norm_num)

/-- n ≥ 1 时 n^(1/6) ≤ 256 Q1 n（inner 半径不超过 wideArcs 半径的核心常数）。 -/
theorem rpow_sixth_le_256_Q₁ {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 6 : ℝ) ≤ 256 * (Q₁ n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsix : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hfloor : (n : ℝ) ^ (1 / 3 : ℝ) < (Q₁ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : (1 : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast one_le_Q₁ hn
  linarith

/-- H n 的自然数到实数转换。 -/
theorem H_cast (n : ℕ) : (H n : ℝ) = 256 * (Q₁ n : ℝ) * (Q n : ℝ) := by
  unfold H
  push_cast
  ring

/-- n ≥ 1 时 inner 半径的分子 ≤ H n（与 wideArcs/lowWideArcs 同一分母）。 -/
theorem inner_num_le_H {n : ℕ} (hn : 1 ≤ n) :
    (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (H n : ℝ) := by
  have h256 := rpow_sixth_le_256_Q₁ hn
  have hQn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  rw [H_cast]
  nlinarith

/-! ## 3. 可测性 -/

/-- 通用弧集的可测性：{t | ∃ q a, 1≤q ∧ q≤X ∧ a≤q ∧ coprime ∧ |t - a/q| ≤ ρ/(q n)}。 -/
theorem measurableSet_arcSet (X : ℕ) (ρ : ℝ) (n : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} := by
  have hcover :
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} =
      ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ | 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hcover]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} =
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} := by
      ext t
      constructor
      · intro ht; exact ht.2.2.2.2
      · intro ht; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ht⟩
    rw [hset]
    exact measurableSet_le (by fun_prop) measurable_const
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ X ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ρ / ((q : ℝ) * (n : ℝ))} = ∅ := by
      ext t
      constructor
      · intro ht; exact absurd ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩ h
      · intro ht; exact ht.elim
    rw [hset]
    exact MeasurableSet.empty

/-- arcs n 可测。 -/
theorem measurableSet_arcs (n : ℕ) : MeasurableSet (arcs n) := by
  simpa only [arcs] using measurableSet_arcSet (Q n) ((Q n : ℝ)) n

/-- wideArcs n 可测。 -/
theorem measurableSet_wideArcs (n : ℕ) : MeasurableSet (wideArcs n) := by
  simpa only [wideArcs] using measurableSet_arcSet (Q₁ n) ((H n : ℝ)) n

/-- lowWideArcs n 可测。 -/
theorem measurableSet_lowWideArcs (n : ℕ) : MeasurableSet (lowWideArcs n) := by
  simpa only [lowWideArcs] using measurableSet_arcSet (Q n) ((H n : ℝ)) n

/-- inner n 可测。 -/
theorem measurableSet_inner (n : ℕ) : MeasurableSet (inner n) := by
  have h := measurableSet_arcSet (Q₁ n) ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) n
  simpa only [inner] using h

/-- lowPart n 可测。 -/
theorem measurableSet_lowPart (n : ℕ) : MeasurableSet (lowPart n) :=
  (measurableSet_lowWideArcs n).diff (measurableSet_arcs n)

/-- remainder n 可测。 -/
theorem measurableSet_remainder (n : ℕ) : MeasurableSet (remainder n) :=
  ((measurableSet_wideArcs n).diff (measurableSet_arcs n)).diff (measurableSet_lowPart n)

/-! ## 4. 指示函数的区间可积性与 J 的可加性 -/

/-- F n 连续（有限指数和 × 相位）。 -/
theorem continuous_F (n : ℕ) : Continuous (F n) := by
  change Continuous (fun t : ℝ => (S n W t) ^ 2 * E (-(n : ℝ) * t))
  simp only [S, E]
  fun_prop

/-- 可测集上的指示函数在 [0,1] 上区间可积。 -/
theorem intervalIntegrable_indicator (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    IntervalIntegrable (fun t => A.indicator (F n) t) MeasureTheory.volume 0 1 := by
  have h := (continuous_F n).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  exact h.indicator hA

/-- J n ∅ = 0。 -/
theorem J_empty (n : ℕ) : J n ∅ = 0 := by
  simp [J]

/-- 不交可测集上 J 可加：J n (A ∪ B) = J n A + J n B。 -/
theorem J_union (n : ℕ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) : J n (A ∪ B) = J n A + J n B := by
  have hind : (fun t => (A ∪ B).indicator (F n) t) =
      fun t => A.indicator (F n) t + B.indicator (F n) t := by
    funext t
    rw [Set.indicator_union_of_disjoint hd]
  simp only [J]
  rw [hind, intervalIntegral.integral_add (intervalIntegrable_indicator n hA)
    (intervalIntegrable_indicator n hB), Complex.add_re]

/-- 差集公式：B ⊆ A 时 J n (A \ B) = J n A - J n B。 -/
theorem J_diff (n : ℕ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBA : B ⊆ A) : J n (A \ B) = J n A - J n B := by
  have hAeq : A = B ∪ (A \ B) := (Set.union_sdiff_cancel hBA).symm
  have hd : Disjoint B (A \ B) := Set.disjoint_sdiff_right
  have hunion : J n A = J n B + J n (A \ B) := by
    conv_lhs => rw [hAeq]
    exact J_union n hB (hA.diff hB) hd
  linarith

/-- 有限个两两不交可测集上 J 的可加性。 -/
theorem J_biUnion_finset {ι : Type*} [DecidableEq ι] (n : ℕ) (s : Finset ι)
    (A : ι → Set ℝ) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    J n (⋃ i ∈ s, A i) = ∑ i ∈ s, J n (A i) := by
  classical
  revert hA hd
  induction s using Finset.induction with
  | empty =>
      intro hA hd
      simp [J_empty]
  | insert i s hi ih =>
      intro hA hd
      rw [Finset.set_biUnion_insert]
      have hdisj : Disjoint (A i) (⋃ j ∈ s, A j) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht2
        obtain ⟨hj, htj'⟩ := Set.mem_iUnion.mp htj
        exact (Set.disjoint_left.mp (hd i (Finset.mem_insert_self i s) j
          (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj))) ht1 htj'
      have hmeas : MeasurableSet (⋃ j ∈ s, A j) :=
        Finset.measurableSet_biUnion s (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      rw [J_union n (hA i (Finset.mem_insert_self i s)) hmeas hdisj,
        ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
          (fun j hj k hk hne => hd j (Finset.mem_insert_of_mem hj)
            k (Finset.mem_insert_of_mem hk) hne),
        Finset.sum_insert hi]

/-! ## 5. 集合恒等式与包含关系 -/

/-- arcs ⊆ lowWideArcs（同一 q 范围，半径由 Q 扩到 H ≥ Q）。 -/
theorem arcs_subset_lowWideArcs {n : ℕ} (hn : 1 ≤ n) : arcs n ⊆ lowWideArcs n := by
  rintro t ⟨q, a, h1, hQ, ha, hc, hrad⟩
  refine ⟨q, a, h1, hQ, ha, hc, ?_⟩
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hH : (Q n : ℝ) ≤ (H n : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast one_le_Q₁ hn
    have hQn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
    rw [H_cast]
    nlinarith
  exact le_trans hrad (div_le_div_of_nonneg_right hH (le_of_lt (mul_pos hq hn0)))

/-- lowPart ⊆ lowWideArcs。 -/
theorem lowPart_subset_lowWideArcs (n : ℕ) : lowPart n ⊆ lowWideArcs n :=
  fun _ ht => ht.1

/-- remainder = wideArcs \ lowWideArcs（需 arcs ⊆ lowWideArcs）。 -/
theorem remainder_eq {n : ℕ} (hn : 1 ≤ n) : remainder n = wideArcs n \ lowWideArcs n := by
  have hAL : arcs n ⊆ lowWideArcs n := arcs_subset_lowWideArcs hn
  ext t
  constructor
  · rintro ⟨⟨htW, htA⟩, htLP⟩
    refine ⟨htW, ?_⟩
    intro htL
    exact htLP ⟨htL, htA⟩
  · rintro ⟨htW, htL⟩
    refine ⟨⟨htW, ?_⟩, ?_⟩
    · intro htA
      exact htL (hAL htA)
    · rintro ⟨htL', _⟩
      exact htL htL'

/-- inner ⊆ wideArcs（n ≥ 1）。 -/
theorem inner_subset_wideArcs {n : ℕ} (hn : 1 ≤ n) : inner n ⊆ wideArcs n := by
  rintro t ⟨q, a, h1, hq, ha, hc, hrad⟩
  refine ⟨q, a, h1, hq, ha, hc, ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_trans hrad (div_le_div_of_nonneg_right (inner_num_le_H hn) (le_of_lt (mul_pos hq0 hn0)))

/-! ## 6. 壳层结构 -/

/-- inner 弧段的纯径向部分（不含 q、a 的约分约束）。 -/
def innerPiece (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤
    (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 主弧半径 Q n / (q n) 的纯径向部分。 -/
def centerPiece (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 任务书 (4) 的壳层：inner 弧段减去主弧半径的中心部分。 -/
def shell (n q a : ℕ) : Set ℝ := innerPiece n q a \ centerPiece n q a

/-- 壳层的显式集合形式（定义展开）。 -/
theorem shell_def (n q a : ℕ) : shell n q a =
    ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤
        (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} \
      {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}) := rfl

theorem measurableSet_innerPiece (n q a : ℕ) : MeasurableSet (innerPiece n q a) :=
  measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|)
    (g := fun _ => (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ)))
    (by fun_prop) measurable_const

theorem measurableSet_centerPiece (n q a : ℕ) : MeasurableSet (centerPiece n q a) :=
  measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|)
    (g := fun _ => (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
    (by fun_prop) measurable_const

theorem measurableSet_shell (n q a : ℕ) : MeasurableSet (shell n q a) :=
  (measurableSet_innerPiece n q a).diff (measurableSet_centerPiece n q a)

/-- shell ⊆ innerPiece。 -/
theorem shell_subset_innerPiece (n q a : ℕ) : shell n q a ⊆ innerPiece n q a :=
  fun _ ht => ht.1

/-- 满足 inner 定义条件的 innerPiece ⊆ inner。 -/
theorem innerPiece_subset_inner {n q a : ℕ} (h1 : 1 ≤ q) (hq : q ≤ Q₁ n) (ha : a ≤ q)
    (hc : Nat.Coprime a q) : innerPiece n q a ⊆ inner n :=
  fun _ ht => ⟨q, a, h1, hq, ha, hc, ht⟩

/-- 满足 wideArcs 定义条件的 innerPiece ⊆ wideArcs（常数 n^(1/6) ≤ 256 Q₁）。 -/
theorem innerPiece_subset_wideArcs {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q) (hq : q ≤ Q₁ n)
    (ha : a ≤ q) (hc : Nat.Coprime a q) : innerPiece n q a ⊆ wideArcs n := by
  intro t ht
  refine ⟨q, a, h1, hq, ha, hc, ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_trans ht (div_le_div_of_nonneg_right (inner_num_le_H hn) (le_of_lt (mul_pos hq0 hn0)))

/-- q ≤ Q n 时的 innerPiece 落在 lowWideArcs 内（故被 remainder 排除）。 -/
theorem innerPiece_subset_lowWideArcs {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q) (hq : q ≤ Q n)
    (ha : a ≤ q) (hc : Nat.Coprime a q) : innerPiece n q a ⊆ lowWideArcs n := by
  intro t ht
  refine ⟨q, a, h1, hq, ha, hc, ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_trans ht (div_le_div_of_nonneg_right (inner_num_le_H hn) (le_of_lt (mul_pos hq0 hn0)))

/-- 壳层 ⊆ inner。 -/
theorem shell_subset_inner {n q a : ℕ} (h1 : 1 ≤ q) (hq : q ≤ Q₁ n) (ha : a ≤ q)
    (hc : Nat.Coprime a q) : shell n q a ⊆ inner n :=
  fun _ ht => innerPiece_subset_inner h1 hq ha hc (shell_subset_innerPiece n q a ht)

/-- 壳层 ⊆ wideArcs。 -/
theorem shell_subset_wideArcs {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q) (hq : q ≤ Q₁ n)
    (ha : a ≤ q) (hc : Nat.Coprime a q) : shell n q a ⊆ wideArcs n :=
  fun _ ht => innerPiece_subset_wideArcs hn h1 hq ha hc (shell_subset_innerPiece n q a ht)

/-- 壳层中不在低模宽带内的点属于 remainder（任务书 (4)(b) 的构造性引理）。 -/
theorem shell_sdiff_lowWideArcs_subset_remainder {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q)
    (hq : q ≤ Q₁ n) (ha : a ≤ q) (hc : Nat.Coprime a q) :
    shell n q a \ lowWideArcs n ⊆ remainder n := by
  intro t ht
  have htW : t ∈ wideArcs n := shell_subset_wideArcs hn h1 hq ha hc ht.1
  have htL : t ∉ lowWideArcs n := ht.2
  have htA : t ∉ arcs n := fun hA => htL (arcs_subset_lowWideArcs hn hA)
  refine ⟨⟨htW, htA⟩, ?_⟩
  rintro ⟨htL', _⟩
  exact htL htL'

/-- 任务书 (4)(a) 的正确分解：remainder ∩ inner 的每个点都落在某个
q ∈ (Q n, Q₁ n] 的 inner 弧段内（而非仅仅是壳层内）。 -/
theorem remainder_inter_inner_subset_iUnion_innerPiece {n : ℕ} (hn : 1 ≤ n) :
    remainder n ∩ inner n ⊆
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  rintro t ⟨htRem, htInner⟩
  have htA : t ∉ arcs n := htRem.1.2
  have htL : t ∉ lowWideArcs n := fun hL => htRem.2 ⟨hL, htA⟩
  rw [inner] at htInner
  obtain ⟨q, a, h1, hq, ha, hc, ht⟩ := htInner
  have hqQ : Q n + 1 ≤ q := by
    have hgt : Q n < q := by
      by_contra hle
      exact htL (innerPiece_subset_lowWideArcs hn h1 (Nat.le_of_not_lt hle) ha hc ht)
    omega
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨?_, Set.mem_iUnion.mpr
    ⟨a, Set.mem_iUnion.mpr ⟨?_, ht⟩⟩⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hqQ, hq⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hc⟩

/-- 任务书 (4)(a) 的逐字修正版：把「壳层」放宽为「壳层 ∪ (中心块 \ lowWideArcs)」。
纯壳层版本对冻结定义不成立（见文件末注）。 -/
theorem remainder_inter_inner_subset_iUnion_shell_or_center {n : ℕ} (hn : 1 ≤ n) :
    remainder n ∩ inner n ⊆
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          (shell n q a ∪ (centerPiece n q a \ lowWideArcs n)) := by
  rintro t ⟨htRem, htInner⟩
  have htA : t ∉ arcs n := htRem.1.2
  have htL : t ∉ lowWideArcs n := fun hL => htRem.2 ⟨hL, htA⟩
  rw [inner] at htInner
  obtain ⟨q, a, h1, hq, ha, hc, ht⟩ := htInner
  have hqQ : Q n + 1 ≤ q := by
    have hgt : Q n < q := by
      by_contra hle
      exact htL (innerPiece_subset_lowWideArcs hn h1 (Nat.le_of_not_lt hle) ha hc ht)
    omega
  have hpiece : t ∈ shell n q a ∪ centerPiece n q a := by
    by_cases hc' : t ∈ centerPiece n q a
    · exact Or.inr hc'
    · exact Or.inl ⟨ht, hc'⟩
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨?_, Set.mem_iUnion.mpr
    ⟨a, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hqQ, hq⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hc⟩
  · rcases hpiece with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, htL⟩

/-! ## 7. 有理数分离（Farey / 整数行列式界） -/

/-- 约分分数相等则分子分母（作为自然数对）相同。 -/
theorem coprime_frac_inj {a q a' q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (haq : Nat.Coprime a q) (ha'q' : Nat.Coprime a' q')
    (heq : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ)) : (a, q) = (a', q') := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hq'Z : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
  have hcopZ : Nat.Coprime ((a : ℤ).natAbs) ((q : ℤ).natAbs) := by
    simpa using haq
  have hcopZ' : Nat.Coprime ((a' : ℤ).natAbs) ((q' : ℤ).natAbs) := by
    simpa using ha'q'
  have heqQ : ((a : ℚ) / (q : ℚ)) = (a' : ℚ) / (q' : ℚ) := by
    have h1 : ((a : ℚ) / (q : ℚ) : ℝ) = ((a' : ℚ) / (q' : ℚ) : ℝ) := by
      push_cast
      exact heq
    exact_mod_cast h1
  have hdiv : ((a : ℤ) : ℚ) / ((q : ℤ) : ℚ) = ((a' : ℤ) : ℚ) / ((q' : ℤ) : ℚ) := by
    push_cast
    exact heqQ
  have hres := Rat.div_int_inj hqZ hq'Z hcopZ hcopZ' hdiv
  have h1 : a = a' := by exact_mod_cast hres.1
  have h2 : q = q' := by exact_mod_cast hres.2
  rw [h1, h2]

/-- Farey / 整数行列式分离界：两个互不相同的约分分数距离至少 1/(q q')。 -/
theorem one_div_mul_le_abs_rat_sub_rat (a q a' q' : ℕ) (hq : 0 < q) (hq' : 0 < q')
    (haq : Nat.Coprime a q) (ha'q' : Nat.Coprime a' q') (hne : (a, q) ≠ (a', q')) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hden : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := mul_pos hqR hq'R
  set N : ℤ := (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) with hN
  have hNne : N ≠ 0 := by
    intro h0
    have heqZ : (a : ℤ) * (q' : ℤ) = (a' : ℤ) * (q : ℤ) := by
      have h1 : (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) = 0 := h0
      linarith
    have heqNat : a * q' = a' * q := by exact_mod_cast heqZ
    have hdvd : q ∣ q' := by
      have hqa : q ∣ a * q' := ⟨a', by rw [heqNat, mul_comm]⟩
      exact haq.symm.dvd_of_dvd_mul_left hqa
    have hdvd' : q' ∣ q := by
      have hqa' : q' ∣ a' * q := by
        rw [← heqNat]
        exact ⟨a, mul_comm a q'⟩
      exact ha'q'.symm.dvd_of_dvd_mul_left hqa'
    have hqq' : q = q' := Nat.dvd_antisymm hdvd hdvd'
    have haa' : a = a' := by
      rw [hqq'] at heqNat
      exact Nat.mul_right_cancel hq' heqNat
    exact hne (by rw [haa', hqq'])
  have hidentity : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)
      = (N : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    rw [hN]
    push_cast
    field_simp
  rw [hidentity, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (by
    rw [← Int.cast_abs]
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast h1) (le_of_lt hden)

/-- 参数 B 版本（任务书 (4)(c) 原陈述）：1 ≤ q, q' ≤ B 时距离 ≥ 1/(q q')。 -/
theorem one_div_mul_le_abs_rat_sub_rat_of_le (a q a' q' B : ℕ) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (_hqB : q ≤ B) (_hq'B : q' ≤ B) (haq : Nat.Coprime a q) (ha'q' : Nat.Coprime a' q')
    (hne : (a, q) ≠ (a', q')) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| :=
  one_div_mul_le_abs_rat_sub_rat a q a' q' (by omega) (by omega) haq ha'q' hne

/-! ## 8. 分离引理与 remainder ∩ inner 的精确分解 -/

/-- 关键分离引理：q ∈ (Q n, Q₁ n] 的 inner 弧段与低模宽带 lowWideArcs 不交。
条件 hsep 即整数行列式分离判据 2·(W/n)·Q₁² < 1 的实数形式（W = Q n^(1/6)）。 -/
theorem innerPiece_disjoint_lowWideArcs {n q a : ℕ} (hn : 1 ≤ n) (hQ : Q n < q)
    (hQ₁ : q ≤ Q₁ n) (hc : Nat.Coprime a q)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ)) :
    Disjoint (innerPiece n q a) (lowWideArcs n) := by
  rw [Set.disjoint_left]
  intro t htI htL
  rw [innerPiece] at htI
  rw [lowWideArcs] at htL
  obtain ⟨q', a', h1', hQ', ha', hc', hrad'⟩ := htL
  have hqpos : 0 < q := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast h1'
  have hne : (a, q) ≠ (a', q') := by
    rintro h
    have hq : q = q' := (Prod.mk.injEq a q a' q').mp h |>.2
    omega
  have hfarey := one_div_mul_le_abs_rat_sub_rat a q a' q' hqpos h1' hc hc' hne
  have htri : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (H n : ℝ) / ((q' : ℝ) * (n : ℝ)) := by
    calc |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
        = |(((a : ℝ) / (q : ℝ) - t) + (t - (a' : ℝ) / (q' : ℝ)))| := by ring_nf
      _ ≤ |(a : ℝ) / (q : ℝ) - t| + |t - (a' : ℝ) / (q' : ℝ)| := abs_add_le _ _
      _ = |t - (a : ℝ) / (q : ℝ)| + |t - (a' : ℝ) / (q' : ℝ)| := by
            rw [abs_sub_comm ((a : ℝ) / (q : ℝ)) t]
      _ ≤ _ := add_le_add htI hrad'
  have hbound : 1 / ((q : ℝ) * (q' : ℝ))
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (H n : ℝ) / ((q' : ℝ) * (n : ℝ)) := le_trans hfarey htri
  have hdenpos : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := mul_pos hqR hq'R
  have hpos : (0 : ℝ) < ((q : ℝ) * (q' : ℝ)) * (n : ℝ) := mul_pos hdenpos hnR
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hpos)
  have hleft : 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) = (n : ℝ) := by
    field_simp
  have hright : ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
      + (H n : ℝ) / ((q' : ℝ) * (n : ℝ))) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ))
      = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := by
    rw [H_cast]
    field_simp
  have hn_le : (n : ℝ) ≤ (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := by
    calc (n : ℝ) = 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) :=
          hleft.symm
      _ ≤ ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
            + (H n : ℝ) / ((q' : ℝ) * (n : ℝ))) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) := hmul
      _ = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
            + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := hright
  have hq'Q : (q' : ℝ) ≤ (Q n : ℝ) := by exact_mod_cast hQ'
  have hqQ₁ : (q : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast hQ₁
  have hQn0 : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hQ₁0 : (0 : ℝ) ≤ (Q₁ n : ℝ) := Nat.cast_nonneg _
  have hb1 : (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      ≤ (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hstep : (q' : ℝ) * (Q n : ℝ) ≤ (Q n : ℝ) * (Q n : ℝ) :=
      mul_le_mul_of_nonneg_right hq'Q hQn0
    calc (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        = ((q' : ℝ) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
      _ ≤ ((Q n : ℝ) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hstep hr0
      _ = (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
  have hb2 : 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ)
      ≤ 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) := by
    have hqQ₁' : (Q₁ n : ℝ) * (q : ℝ) ≤ (Q₁ n : ℝ) * (Q₁ n : ℝ) :=
      mul_le_mul_of_nonneg_left hqQ₁ hQ₁0
    calc 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ)
        = (256 * (Q n : ℝ)) * ((Q₁ n : ℝ) * (q : ℝ)) := by ring
      _ ≤ (256 * (Q n : ℝ)) * ((Q₁ n : ℝ) * (Q₁ n : ℝ)) :=
          mul_le_mul_of_nonneg_left hqQ₁' (by positivity)
      _ = 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) := by ring
  have hsep' : (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) := by
    simpa only [pow_two] using hsep
  linarith [hn_le, hb1, hb2, hsep']

/-- 不同 (q,a) 的 inner 弧段互不相交（hsep2 是 2·Q₁·Q·n^(1/6) < n）。 -/
theorem innerPiece_disjoint_of_ne {n q a q' a' : ℕ} (hn : 1 ≤ n)
    (hQ : Q n < q) (hQ₁ : q ≤ Q₁ n) (hc : Nat.Coprime a q)
    (hQ' : Q n < q') (hQ₁' : q' ≤ Q₁ n) (hc' : Nat.Coprime a' q')
    (hne : (q, a) ≠ (q', a'))
    (hsep2 : 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ)) :
    Disjoint (innerPiece n q a) (innerPiece n q' a') := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rw [innerPiece] at ht1 ht2
  have hqpos : 0 < q := by omega
  have hq'pos : 0 < q' := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'pos
  have hne' : (a, q) ≠ (a', q') := by
    rintro h
    have h1 : a = a' := (Prod.mk.injEq a q a' q').mp h |>.1
    have h2 : q = q' := (Prod.mk.injEq a q a' q').mp h |>.2
    exact hne (by rw [h1, h2])
  have hfarey := one_div_mul_le_abs_rat_sub_rat a q a' q' hqpos hq'pos hc hc' hne'
  have htri : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q' : ℝ) * (n : ℝ)) := by
    calc |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
        = |(((a : ℝ) / (q : ℝ) - t) + (t - (a' : ℝ) / (q' : ℝ)))| := by ring_nf
      _ ≤ |(a : ℝ) / (q : ℝ) - t| + |t - (a' : ℝ) / (q' : ℝ)| := abs_add_le _ _
      _ = |t - (a : ℝ) / (q : ℝ)| + |t - (a' : ℝ) / (q' : ℝ)| := by
            rw [abs_sub_comm ((a : ℝ) / (q : ℝ)) t]
      _ ≤ _ := add_le_add ht1 ht2
  have hbound : 1 / ((q : ℝ) * (q' : ℝ))
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q' : ℝ) * (n : ℝ)) :=
    le_trans hfarey htri
  have hdenpos : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := mul_pos hqR hq'R
  have hpos : (0 : ℝ) < ((q : ℝ) * (q' : ℝ)) * (n : ℝ) := mul_pos hdenpos hnR
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hpos)
  have hleft : 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) = (n : ℝ) := by
    field_simp
  have hright : ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
      + (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q' : ℝ) * (n : ℝ)))
      * (((q : ℝ) * (q' : ℝ)) * (n : ℝ))
      = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        + (q : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    field_simp
  have hn_le : (n : ℝ) ≤ (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + (q : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    calc (n : ℝ) = 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) :=
          hleft.symm
      _ ≤ ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
            + (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q' : ℝ) * (n : ℝ)))
            * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) := hmul
      _ = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
            + (q : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := hright
  have hqsum : (q' : ℝ) + (q : ℝ) ≤ 2 * (Q₁ n : ℝ) := by
    have h1 : (q' : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast hQ₁'
    have h2 : (q : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast hQ₁
    linarith
  have hQn0 : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + (q : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      ≤ 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hstep : ((q' : ℝ) + (q : ℝ)) * (Q n : ℝ) ≤ (2 * (Q₁ n : ℝ)) * (Q n : ℝ) :=
      mul_le_mul_of_nonneg_right hqsum hQn0
    calc (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
          + (q : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        = (((q' : ℝ) + (q : ℝ)) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
      _ ≤ ((2 * (Q₁ n : ℝ)) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hstep hr0
      _ = 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
  linarith [hn_le, hb, hsep2]

/-- remainder ∩ inner 的精确弧段分解（n 充分大，hsep 见 innerPiece_disjoint_lowWideArcs）。 -/
theorem remainder_inter_inner_eq_iUnion_innerPiece {n : ℕ} (hn : 1 ≤ n)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ)) :
    remainder n ∩ inner n =
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  refine Set.Subset.antisymm (remainder_inter_inner_subset_iUnion_innerPiece hn) ?_
  intro t ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨q, ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨hqIcc, ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨a, ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨haFilt, ht⟩ := ht
  rw [Finset.mem_Icc] at hqIcc
  rw [Finset.mem_filter, Finset.mem_range] at haFilt
  obtain ⟨ha, hc⟩ := haFilt
  have ha' : a ≤ q := Nat.lt_succ_iff.mp ha
  have h1 : 1 ≤ q := by omega
  have hqQ : Q n < q := by omega
  have hq₁ : q ≤ Q₁ n := hqIcc.2
  have htInner : t ∈ inner n := innerPiece_subset_inner h1 hq₁ ha' hc ht
  have htW : t ∈ wideArcs n := innerPiece_subset_wideArcs hn h1 hq₁ ha' hc ht
  have htL : t ∉ lowWideArcs n := by
    have hdisj := innerPiece_disjoint_lowWideArcs hn hqQ hq₁ hc hsep
    exact (Set.disjoint_left.mp hdisj) ht
  rw [remainder_eq hn]
  exact ⟨⟨htW, htL⟩, htInner⟩

/-- 两层有限索引的 J 可加性（任务书「把集合和转成对 (q,a) 的有限和」）。 -/
theorem J_biUnion_finset₂ {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (n : ℕ)
    (s : Finset ι) (t : ι → Finset κ) (A : ι → κ → Set ℝ)
    (hA : ∀ i ∈ s, ∀ j ∈ t i, MeasurableSet (A i j))
    (hd : ∀ i ∈ s, ∀ j ∈ t i, ∀ i' ∈ s, ∀ j' ∈ t i', (i, j) ≠ (i', j') →
      Disjoint (A i j) (A i' j')) :
    J n (⋃ i ∈ s, ⋃ j ∈ t i, A i j) = ∑ i ∈ s, ∑ j ∈ t i, J n (A i j) := by
  classical
  have houter : J n (⋃ i ∈ s, ⋃ j ∈ t i, A i j) = ∑ i ∈ s, J n (⋃ j ∈ t i, A i j) := by
    refine J_biUnion_finset n s (fun i => ⋃ j ∈ t i, A i j) ?_ ?_
    · intro i hi
      exact Finset.measurableSet_biUnion (t i) (fun j hj => hA i hi j hj)
    · intro i hi i' hi' hne
      rw [Set.disjoint_left]
      intro x hx hx'
      rw [Set.mem_iUnion] at hx
      obtain ⟨j, hx⟩ := hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨hj, hx⟩ := hx
      rw [Set.mem_iUnion] at hx'
      obtain ⟨j', hx'⟩ := hx'
      rw [Set.mem_iUnion] at hx'
      obtain ⟨hj', hx'⟩ := hx'
      exact (Set.disjoint_left.mp (hd i hi j hj i' hi' j' hj'
        (by rintro h; exact hne ((Prod.mk.injEq i j i' j').mp h).1))) hx hx'
  rw [houter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine J_biUnion_finset n (t i) (A i) ?_ ?_
  · intro j hj
    exact hA i hi j hj
  · intro j hj j' hj' hne
    exact hd i hi j hj i hi j' hj' (by rintro h; exact hne ((Prod.mk.injEq i j i j').mp h).2)

/-- 收尾：n 充分大时 J n (remainder n ∩ inner n) 精确展开成对 (q,a) 的有限和。 -/
theorem J_remainder_inter_inner_eq_sum {n : ℕ} (hn : 1 ≤ n)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ))
    (hsep2 : 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ)) :
    J n (remainder n ∩ inner n) =
      ∑ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          J n (innerPiece n q a) := by
  rw [remainder_inter_inner_eq_iUnion_innerPiece hn hsep]
  refine J_biUnion_finset₂ n (Finset.Icc (Q n + 1) (Q₁ n))
    (fun q => (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
    (fun q a => innerPiece n q a) ?_ ?_
  · intro q hq a ha
    exact measurableSet_innerPiece n q a
  · intro q hq a ha q' hq' a' ha' hne
    have hqQ : Q n < q := by
      have h := (Finset.mem_Icc.mp hq).1
      omega
    have hq₁ : q ≤ Q₁ n := (Finset.mem_Icc.mp hq).2
    have hqc : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hq'Q : Q n < q' := by
      have h := (Finset.mem_Icc.mp hq').1
      omega
    have hq'₁ : q' ≤ Q₁ n := (Finset.mem_Icc.mp hq').2
    have hq'c : Nat.Coprime a' q' := (Finset.mem_filter.mp ha').2
    exact innerPiece_disjoint_of_ne hn hqQ hq₁ hqc hq'Q hq'₁ hq'c hne hsep2

/-! ## 8.5 任务书 (4)(a) 的精确判定：小 n 成立（空集），大 n 不成立（中心块反例） -/

/-- 中心块 centerPiece ⊆ innerPiece（n ≥ 1 时半径 Q/(qn) ≤ Q·n^(1/6)/(qn)）。 -/
theorem centerPiece_subset_innerPiece {n q a : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    centerPiece n q a ⊆ innerPiece n q a := by
  intro t ht
  simp only [centerPiece, Set.mem_ofPred_eq] at ht
  simp only [innerPiece, Set.mem_ofPred_eq]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr6 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hQn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hnum : (Q n : ℝ) ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hr6 hQn
    simpa using this
  exact le_trans ht (div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hqR hnR)))

/-- 在分离条件下，高分母 inner 弧段的中心块整体落在 remainder ∩ inner 内。 -/
theorem centerPiece_subset_remainder_inter_inner {n q a : ℕ} (hn : 1 ≤ n)
    (hQ : Q n < q) (hQ₁ : q ≤ Q₁ n) (ha : a ≤ q) (hc : Nat.Coprime a q)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ)) :
    centerPiece n q a ⊆ remainder n ∩ inner n := by
  have hqpos : 1 ≤ q := by omega
  intro t ht
  have htI : t ∈ innerPiece n q a := centerPiece_subset_innerPiece hn hqpos ht
  have htInner : t ∈ inner n := innerPiece_subset_inner hqpos hQ₁ ha hc htI
  have htW : t ∈ wideArcs n := innerPiece_subset_wideArcs hn hqpos hQ₁ ha hc htI
  have htL : t ∉ lowWideArcs n := by
    have hdisj := innerPiece_disjoint_lowWideArcs hn hQ hQ₁ hc hsep
    exact (Set.disjoint_left.mp hdisj) htI
  rw [remainder_eq hn]
  exact ⟨⟨htW, htL⟩, htInner⟩

/-- 若 Q₁ n ≤ Q n（小 n 情形），则 inner ⊆ lowWideArcs。 -/
theorem inner_subset_lowWideArcs_of_Q₁_le_Q {n : ℕ} (hn : 1 ≤ n) (h : Q₁ n ≤ Q n) :
    inner n ⊆ lowWideArcs n := by
  rintro t ⟨q, a, h1, hq, ha, hc, hrad⟩
  exact innerPiece_subset_lowWideArcs hn h1 (le_trans hq h) ha hc hrad

/-- Q₁ n ≤ Q n 时 remainder ∩ inner = ∅。 -/
theorem remainder_inter_inner_eq_empty_of_Q₁_le_Q {n : ℕ} (hn : 1 ≤ n) (h : Q₁ n ≤ Q n) :
    remainder n ∩ inner n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  have htL : t ∈ lowWideArcs n := inner_subset_lowWideArcs_of_Q₁_le_Q hn h ht.2
  rw [remainder_eq hn] at ht
  exact ht.1.2 htL

/-- 任务书 (4)(a) 在 Q₁ n ≤ Q n 时成立（此时 remainder ∩ inner 为空集）。 -/
theorem remainder_inter_inner_subset_iUnion_shell_of_Q₁_le_Q {n : ℕ} (hn : 1 ≤ n)
    (h : Q₁ n ≤ Q n) :
    remainder n ∩ inner n ⊆
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), shell n q a := by
  rw [remainder_inter_inner_eq_empty_of_Q₁_le_Q hn h]
  exact Set.empty_subset _

/-- 任务书 (4)(a) 的逐字壳层覆盖对大 n **不成立**：取 q = Q n + 1、a = 1 的 inner 弧段
中心点 t = 1/(Q n + 1)，在分离条件 hsep、hsep2 下它属于 remainder ∩ inner，但
不属于任何 shell（因为 shell 挖掉了主弧半径的中心块，而 remainder 只排除低模宽带）。
这是任务书 (4)(a) 的形式化反例。 -/
theorem exists_remainder_inter_inner_notMem_iUnion_shell {n : ℕ} (hn : 1 ≤ n)
    (hex : Q n + 1 ≤ Q₁ n)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ))
    (hsep2 : 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ)) :
    ∃ t : ℝ, t ∈ remainder n ∩ inner n ∧
      t ∉ ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), shell n q a := by
  set q₀ : ℕ := Q n + 1 with hq₀def
  have hq₀pos : 1 ≤ q₀ := by omega
  have hQq₀ : Q n < q₀ := by omega
  have hq₀Q₁ : q₀ ≤ Q₁ n := hex
  have hc₀ : Nat.Coprime 1 q₀ := Nat.coprime_one_left q₀
  have hcenter : ((1 : ℝ) / (q₀ : ℝ)) ∈ centerPiece n q₀ 1 := by
    simp only [centerPiece, Set.mem_ofPred_eq]
    have hsub : (1 : ℝ) / (q₀ : ℝ) - ((1 : ℕ) : ℝ) / (q₀ : ℝ) = 0 := by
      push_cast
      ring
    rw [hsub, abs_zero]
    positivity
  refine ⟨(1 : ℝ) / (q₀ : ℝ), centerPiece_subset_remainder_inter_inner hn hQq₀ hq₀Q₁
    (by omega) hc₀ hsep hcenter, ?_⟩
  intro ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨q', ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨hq'Icc, ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨a', ht⟩ := ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨ha'Filt, htshell⟩ := ht
  rw [Finset.mem_Icc] at hq'Icc
  rw [Finset.mem_filter, Finset.mem_range] at ha'Filt
  obtain ⟨ha', hc'⟩ := ha'Filt
  have hq'Q : Q n < q' := by omega
  have hq'Q₁ : q' ≤ Q₁ n := hq'Icc.2
  by_cases heq : (q₀, 1) = (q', a')
  · have hq' : q' = q₀ := (((Prod.mk.injEq q₀ 1 q' a').mp heq).1).symm
    have ha' : a' = 1 := (((Prod.mk.injEq q₀ 1 q' a').mp heq).2).symm
    rw [hq', ha'] at htshell
    rw [shell] at htshell
    exact htshell.2 hcenter
  · have hdisj := innerPiece_disjoint_of_ne hn hQq₀ hq₀Q₁ hc₀ hq'Q hq'Q₁ hc' heq hsep2
    have ht1 : (1 : ℝ) / (q₀ : ℝ) ∈ innerPiece n q₀ 1 :=
      centerPiece_subset_innerPiece hn hq₀pos hcenter
    have ht2 : (1 : ℝ) / (q₀ : ℝ) ∈ innerPiece n q' a' :=
      shell_subset_innerPiece n q' a' htshell
    exact (Set.disjoint_left.mp hdisj) ht1 ht2


end

/-! ## 9. 解析层定义 -/

/-- 单位权和的核：K_n(β) = Σ_{k≤n} e(kβ)（与 S n (fun _ => 1) β 相同，见 S_unit_eq）。 -/
theorem one_le_Q (n : ℕ) : 1 ≤ Q n := by
  unfold Q
  have h : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide : 1 < 2) (by omega)
  simpa using Nat.pow_le_pow_left h 2

def K (n : ℕ) (β : ℝ) : ℂ := Finset.sum (Finset.range (n + 1)) (fun k => E ((k : ℝ) * β))

/-- inner 的半径参数：W(n) = Q(n)·n^{1/6}。 -/
def Wcut (n : ℕ) : ℝ := (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)

/-- 壳层（模型区）：Q(n) < q ≤ A 的高模 inner 弧之并。 -/
def shellLo (n A : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, Q n < q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

/-- 壳层（大筛区）：A < q ≤ Q₁(n) 的高模 inner 弧之并。 -/
def shellHi (n A : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, A < q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

/-- 整个壳层。 -/
def shellRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, Q n < q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

/-- 核的 L² 质量：∫_{-w}^{w} |K_n(β)|² dβ。 -/
def kerMass (n : ℕ) (w : ℝ) : ℝ := ∫ β in -w..w, ‖K n β‖ ^ 2

/-- Ramanujan 和 ram(q,h) = Σ_{a coprime q} e(ah/q)。 -/
def ram (q h : ℕ) : ℂ :=
  Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((h : ℝ) * (a : ℝ) / (q : ℝ)))

/-- 主弧模型系数（与仓库 GoldbachExplicitModeledMajor.coefficient 同一定义）。 -/
def coefficient (q n : ℕ) : ℂ :=
  (ram q 1 / (q.totient : ℂ)) ^ 2 * (starRingEnd ℂ) (ram q n)

/-- 与仓库 BandTail.F 对应的实数列。 -/
def bandF (n q : ℕ) : ℝ := (q : ℝ) * (coefficient q n).re

/-- 桥：本文件的 bandF 与已构建模块 Conjectures.Goldbach.FrontierMedcoreModelFloor 的 BandTail.F 相同。 -/
theorem bandF_eq_BandTail (n q : ℕ) : bandF n q = BandTail.F n q := rfl

/-- 壳层的逐点模型（q∈(Q(n),Q₁(n)] 的弧上取 (μ(q)/φ(q))·K_n(t-a/q)）。 -/
def modelPoint (n : ℕ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (Q n + 1) (Q₁ n)) (fun q =>
    Finset.sum ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
      (fun a => if |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))
        then (ram q 1 / (q.totient : ℂ)) * K n (t - (a : ℝ) / (q : ℝ)) else 0))

/-- 壳层模型在 q∈(Q(n),A] 上的逐弧积分之和（复值）。 -/
def modelShell (n A : ℕ) : ℂ :=
  Finset.sum (Finset.Icc (Q n + 1) A) (fun q =>
    Finset.sum ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
      (fun a => ∫ t in ((a : ℝ) / (q : ℝ) - Wcut n / ((q : ℝ) * (n : ℝ)))..
          ((a : ℝ) / (q : ℝ) + Wcut n / ((q : ℝ) * (n : ℝ))),
        ((ram q 1 / (q.totient : ℂ)) * K n (t - (a : ℝ) / (q : ℝ))) ^ 2
          * E (-(n : ℝ) * t)))

/-! ## §3 已真证（无占位）：D 层恒等式与一侧界 -/

/-- D1a: 相位可乘。 -/
theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- D1b: 共轭相位。 -/
theorem E_neg (x : ℝ) : E (-x) = (starRingEnd ℂ) (E x) := by
  apply Complex.ext
  · simp only [E, Complex.exp_ofReal_mul_I_re, Complex.conj_re]
    have h : (2 * Real.pi * (-x) : ℝ) = -(2 * Real.pi * x) := by ring
    rw [h, Real.cos_neg]
  · simp only [E, Complex.exp_ofReal_mul_I_im, Complex.conj_im]
    have h : (2 * Real.pi * (-x) : ℝ) = -(2 * Real.pi * x) := by ring
    rw [h, Real.sin_neg]

/-- D2（**本文件的核心真证**）：K_n(β)²·e(−nβ) = |K_n(β)|²。
逐项配对 (j,k) ↦ (j, n−k) 给出两边相等。 -/
theorem K_sq_E (n : ℕ) (β : ℝ) :
    K n β ^ 2 * E (-(n : ℝ) * β) = ((‖K n β‖ : ℝ) ^ 2 : ℂ) := by
  have hL : K n β ^ 2 * E (-(n : ℝ) * β) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        E (((j : ℝ) + (k : ℝ) - (n : ℝ)) * β) := by
    unfold K
    rw [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_assoc, ← E_add, ← E_add]
    congr 1
    ring
  have hR : ((‖K n β‖ : ℝ) ^ 2 : ℂ) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        E (((j : ℝ) - (k : ℝ)) * β) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    unfold K
    rw [map_sum]
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [← E_neg]
    rw [← E_add]
    congr 1
    ring
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro j hj
  have hr := Finset.sum_range_reflect (fun k : ℕ => E (((j : ℝ) - (k : ℝ)) * β)) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  rw [Nat.cast_sub hk']
  ring

/-- D3: 单位权 S 就是 K。 -/
theorem S_unit_eq (n : ℕ) (t : ℝ) : S n (fun _ => 1) t = K n t := by
  unfold S K
  apply Finset.sum_congr rfl
  intro k hk
  simp

/-- D3b: 相位因子的模为 1。 -/
theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp_ofReal_mul_I]

/-- D4: |F_n| = |S_n|²。 -/
theorem norm_F (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖S n W t‖ ^ 2 := by
  unfold F
  rw [norm_mul, norm_pow, norm_E, mul_one]

/-- D5（要求之一）：一侧界 |J n A| ≤ ∫₀¹ |1_A·F_n|。 -/
theorem J_abs_le_integral (n : ℕ) (A : Set ℝ) :
    |J n A| ≤ ∫ t in (0 : ℝ)..1, ‖A.indicator (F n) t‖ := by
  have h : |J n A| =
      |(∫ t in (0 : ℝ)..1, A.indicator (F n) t).re| := rfl
  rw [h]
  exact (Complex.abs_re_le_norm _).trans
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one)

/-- D7: 核质量单调。 -/
theorem kerMass_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    kerMass n u ≤ kerMass n v := by
  have hcont : Continuous (K n) := by
    unfold K E
    fun_prop
  unfold kerMass
  exact intervalIntegral.integral_mono_interval (neg_le_neg huv) (by linarith) huv
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((hcont.norm).pow 2).intervalIntegrable _ _)

/-- D8: 核质量非负。 -/
theorem kerMass_nonneg (n : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ kerMass n w := by
  unfold kerMass
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)


/-- M2（真证）：单弧模型积分（把 K_sq_E 从逐点提升到弧上积分）。 -/
theorem arc_model_integral (n : ℕ) (c : ℂ) (q a : ℕ) (w : ℝ) :
    (∫ t in ((a : ℝ) / (q : ℝ) - w)..((a : ℝ) / (q : ℝ) + w),
        (c * K n (t - (a : ℝ) / (q : ℝ))) ^ 2 * E (-(n : ℝ) * t)) =
      c ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * ((kerMass n w : ℝ) : ℂ) := by
  let center : ℝ := (a : ℝ) / (q : ℝ)
  let f : ℝ → ℂ := fun t => (c * K n (t - center)) ^ 2 * E (-(n : ℝ) * t)
  have hA : (∫ t in (center - w)..(center + w), f t) =
      ∫ x in (-w)..w, f (center + x) := by
    rw [sub_eq_add_neg]
    exact (intervalIntegral.integral_comp_add_left (f := f) (d := center)
      (a := -w) (b := w)).symm
  have hB : (∫ x in (-w)..w, f (center + x)) =
      c ^ 2 * E (-(n : ℝ) * center) *
        (∫ x in (-w)..w, (K n x) ^ 2 * E (-(n : ℝ) * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [f]
    have h1 : center + x - center = x := by ring
    rw [h1]
    have harg : -(n : ℝ) * (center + x) = (-(n : ℝ) * center) + (-(n : ℝ) * x) := by ring
    rw [harg, E_add]
    ring_nf
  have hC : (∫ x in (-w)..w, (K n x) ^ 2 * E (-(n : ℝ) * x)) = ((kerMass n w : ℝ) : ℂ) := by
    unfold kerMass
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    simpa only [Complex.ofReal_pow] using K_sq_E n x
  show (∫ t in (center - w)..(center + w), f t) = _
  rw [hA, hB, hC]


/-- M3（真证）：模型实部 = Σ_q Re coefficient(q,n) · kerMass(n, W/(qn))。 -/
theorem modelShell_re (n A : ℕ) :
    (modelShell n A).re =
      ∑ q ∈ Finset.Icc (Q n + 1) A,
        (coefficient q n).re * kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
  unfold modelShell
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Complex.re_sum]
  have harc (a : ℕ) :
      (∫ t in ((a : ℝ) / (q : ℝ) - Wcut n / ((q : ℝ) * (n : ℝ)))..
          ((a : ℝ) / (q : ℝ) + Wcut n / ((q : ℝ) * (n : ℝ))),
        ((ram q 1 / (q.totient : ℂ)) * K n (t - (a : ℝ) / (q : ℝ))) ^ 2
          * E (-(n : ℝ) * t)) =
        (ram q 1 / (q.totient : ℂ)) ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ((kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ) :=
    arc_model_integral n (ram q 1 / (q.totient : ℂ)) q a _
  simp_rw [harc]
  have hQ1 : 1 ≤ Q n := one_le_Q n
  have hq1 : 1 < q := by
    have := (Finset.mem_Icc.mp hq).1
    omega
  have hrange : (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha, hc⟩
      have hne : a ≠ q := by
        rintro rfl
        simp [Nat.Coprime] at hc
        omega
      exact ⟨by omega, hc⟩
    · rintro ⟨ha, hc⟩
      exact ⟨by omega, hc⟩
  have hsum : (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
      (ram q 1 / (q.totient : ℂ)) ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      coefficient q n := by
    rw [hrange]
    unfold coefficient ram
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← E_neg]
    congr 1
    ring_nf
  calc (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ((ram q 1 / (q.totient : ℂ)) ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ((kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) : ℝ) : ℂ)).re)
      = ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ((ram q 1 / (q.totient : ℂ)) ^ 2 *
            E (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))).re * kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [Complex.mul_re]
    _ = (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ((ram q 1 / (q.totient : ℂ)) ^ 2 *
            E (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))).re) *
          kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_mul]
    _ = (coefficient q n).re * kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
        rw [← Complex.re_sum, hsum]


/-- M5（真证）：Abel 型加权尾和引理。 -/
theorem abel_weighted_tail (f : ℕ → ℝ) (w : ℕ → ℝ) (A B : ℕ) (k : ℝ)
    (hab : A ≤ B) (_hk : 0 ≤ k) (hw : ∀ i, A ≤ i → 0 ≤ w i)
    (hmono : ∀ i, A ≤ i → w (i + 1) ≤ w i)
    (hprefix : ∀ i, A ≤ i → i ≤ B → -k ≤ ∑ j ∈ Finset.Ioc A i, f j) :
    -(k * w A) ≤ ∑ j ∈ Finset.Ioc A B, f j * w j := by
  have strong (i : ℕ) (hi : A ≤ i) (hiB : i ≤ B) :
      w i * ((∑ j ∈ Finset.Ioc A i, f j) + k) ≤
        (∑ j ∈ Finset.Ioc A i, f j * w j) + k * w A := by
    induction i, hi using Nat.le_induction with
    | base => simp [mul_comm]
    | succ i hi ih =>
      have h := ih (by omega)
      have hmono' := hmono i hi
      have hx := hprefix i hi (by omega)
      rw [Finset.sum_Ioc_succ_top hi, Finset.sum_Ioc_succ_top hi]
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hmono')
        (show 0 ≤ (∑ j ∈ Finset.Ioc A i, f j) + k by linarith)]
  have h := strong B hab le_rfl
  have v := hprefix B hab le_rfl
  nlinarith only [h, mul_nonneg (hw B hab)
    (show 0 ≤ (∑ j ∈ Finset.Ioc A B, f j) + k by linarith)]


/-! ## 11. 壳层桥接：集合形式 ↔ 逐弧有限并，可测性，以及 shellRegion = shellLo ∪ shellHi -/

/-- 几何阈值 hsep（geometry.lean 的分离判据，对大 n 成立，见 hypothesis 清单）。 -/
def hsep (n : ℕ) : Prop :=
  (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ)

/-- 几何阈值 hsep2（不同 (q,a) 的 inner 弧段两两不交的判据）。 -/
def hsep2 (n : ℕ) : Prop :=
  2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ)

/-- shellRegion 的逐弧有限并形式。 -/
theorem shellRegion_eq_iUnion (n : ℕ) :
    shellRegion n =
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  ext t
  simp only [shellRegion, innerPiece, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, a, hQq, hqQ₁, ha, hc, hrad⟩
    exact ⟨q, ⟨by omega, hqQ₁⟩, a, ⟨by omega, hc⟩, hrad⟩
  · rintro ⟨q, ⟨hQq, hqQ₁⟩, a, ⟨ha, hc⟩, hrad⟩
    exact ⟨q, a, by omega, hqQ₁, by omega, hc, hrad⟩

/-- shellLo 的逐弧有限并形式。 -/
theorem shellLo_eq_iUnion (n A : ℕ) :
    shellLo n A =
      ⋃ q ∈ Finset.Icc (Q n + 1) A,
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  ext t
  simp only [shellLo, innerPiece, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, a, hQq, hqA, ha, hc, hrad⟩
    exact ⟨q, ⟨by omega, hqA⟩, a, ⟨by omega, hc⟩, hrad⟩
  · rintro ⟨q, ⟨hQq, hqA⟩, a, ⟨ha, hc⟩, hrad⟩
    exact ⟨q, a, by omega, hqA, by omega, hc, hrad⟩

/-- shellHi 的逐弧有限并形式。 -/
theorem shellHi_eq_iUnion {n : ℕ} {A : ℕ} :
    shellHi n A =
      ⋃ q ∈ Finset.Ioc A (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  ext t
  simp only [shellHi, innerPiece, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Ioc,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, a, hAq, hqQ₁, ha, hc, hrad⟩
    exact ⟨q, ⟨hAq, hqQ₁⟩, a, ⟨by omega, hc⟩, hrad⟩
  · rintro ⟨q, ⟨hAq, hqQ₁⟩, a, ⟨ha, hc⟩, hrad⟩
    exact ⟨q, a, hAq, hqQ₁, by omega, hc, hrad⟩

theorem measurableSet_shellRegion (n : ℕ) : MeasurableSet (shellRegion n) := by
  rw [shellRegion_eq_iUnion]
  exact Finset.measurableSet_biUnion _ (fun q _ =>
    Finset.measurableSet_biUnion _ (fun a _ => measurableSet_innerPiece n q a))

theorem measurableSet_shellLo (n A : ℕ) : MeasurableSet (shellLo n A) := by
  rw [shellLo_eq_iUnion]
  exact Finset.measurableSet_biUnion _ (fun q _ =>
    Finset.measurableSet_biUnion _ (fun a _ => measurableSet_innerPiece n q a))

theorem measurableSet_shellHi (n A : ℕ) : MeasurableSet (shellHi n A) := by
  rw [shellHi_eq_iUnion]
  exact Finset.measurableSet_biUnion _ (fun q _ =>
    Finset.measurableSet_biUnion _ (fun a _ => measurableSet_innerPiece n q a))

/-- 两个壳层部分不交（hsep2）。 -/
theorem shellLo_disjoint_shellHi {n A : ℕ} (hn : 1 ≤ n) (hAQ₁ : A ≤ Q₁ n) (hsep2' : hsep2 n) :
    Disjoint (shellLo n A) (shellHi n A) := by
  rw [Set.disjoint_left]
  intro t htL htH
  rw [shellLo] at htL
  rw [shellHi] at htH
  obtain ⟨q, a, hQq, hqA, ha, hc, hrad⟩ := htL
  obtain ⟨q', a', hAq', hq'Q₁, ha', hc', hrad'⟩ := htH
  have hq1 : 1 ≤ q := by omega
  have hq'1 : 1 ≤ q' := by omega
  have hqQ₁ : q ≤ Q₁ n := by omega
  have hne : (q, a) ≠ (q', a') := by
    intro heq
    have hqq : q = q' := by
      have := congrArg Prod.fst heq
      simpa using this
    omega
  have hdisj := innerPiece_disjoint_of_ne hn (by omega : Q n < q) hqQ₁ hc
    (by omega : Q n < q') hq'Q₁ hc' hne hsep2'
  have ht1 : t ∈ innerPiece n q a := by
    simp only [innerPiece, Set.mem_ofPred_eq]
    exact hrad
  have ht2 : t ∈ innerPiece n q' a' := by
    simp only [innerPiece, Set.mem_ofPred_eq]
    exact hrad'
  exact (Set.disjoint_left.mp hdisj) ht1 ht2

/-- shellRegion = shellLo ∪ shellHi（需 Q n ≤ A）。 -/
theorem shellRegion_eq_union {n A : ℕ} (hQA : Q n ≤ A) (hAQ₁ : A ≤ Q₁ n) :
    shellRegion n = shellLo n A ∪ shellHi n A := by
  ext t
  simp only [shellRegion, shellLo, shellHi, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨q, a, hQq, hqQ₁, ha, hc, hrad⟩
    by_cases h : q ≤ A
    · exact Or.inl ⟨q, a, hQq, h, ha, hc, hrad⟩
    · exact Or.inr ⟨q, a, by omega, hqQ₁, ha, hc, hrad⟩
  · rintro (⟨q, a, hQq, hqA, ha, hc, hrad⟩ | ⟨q, a, hAq, hqQ₁, ha, hc, hrad⟩)
    · exact ⟨q, a, hQq, by omega, ha, hc, hrad⟩
    · exact ⟨q, a, by omega, hqQ₁, ha, hc, hrad⟩

/-! ## 12. 条件主定理：几何 + 大筛 + 模型下界 + 模型区误差 ⇒ Floor(remainder∩inner) -/

/-- **条件定理**（task-9 主交付）：在下列显式假设下，inner floor 成立。

假设：
- `hGeom`：几何阈值（hsep/hsep2 最终成立 + Q n ≤ ⌊n^{1/5}⌋）——🟡 待证（易，polylog vs power）；
- `hLS`：大筛截断 |J(shellHi)| ≤ εn——🟡 待证（工程：shifted_spectrum 的积分形式）；
- `hErr`：模型区实部误差 |J(shellLo) − modelShell.re| ≤ εn——🔴 由均方替换（E-R1，研究级缺口）经 Cauchy–Schwarz 得到，
  本文件把这一步作为显式假设（证明策略见 analytic-plan.md §3.5）；
- `hMF`：模型区下界 modelShell.re ≥ −εn——🟡 待证（外部 harmonic_suffix_floor 未构建 olean；见 analytic-plan.md M6）。

结论：`Floor (fun n => remainder n ∩ inner n)`，即冻结命题的可读形式。 -/
theorem inner_floor_of_mean_square
    (hGeom : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Q n ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧
        ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ Q₁ n ∧ hsep n ∧ hsep2 n)
    (hLS : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |J n (shellHi n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)| ≤ e * (n : ℝ))
    (hErr : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |J n (shellLo n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) -
        (modelShell n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).re| ≤ e * (n : ℝ))
    (hMF : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (modelShell n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).re) :
    Floor (fun n => remainder n ∩ inner n) := by
  intro e he
  obtain ⟨Ng, hg⟩ := hGeom
  obtain ⟨NL, hL⟩ := hLS (e / 4) (by positivity)
  obtain ⟨NE, hE⟩ := hErr (e / 4) (by positivity)
  obtain ⟨NM, hM⟩ := hMF (e / 2) (by positivity)
  refine ⟨max 1 (max Ng (max NL (max NE NM))), ?_⟩
  intro n hn hev
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hNg : Ng ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hNL : NL ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hNE : NE ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn
  have hNM : NM ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn
  obtain ⟨hQA, hAQ₁, hsep', hsep2'⟩ := hg n hNg
  set A : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ with hA
  have h1 : remainder n ∩ inner n = shellRegion n := by
    rw [remainder_inter_inner_eq_iUnion_innerPiece hn1 hsep', ← shellRegion_eq_iUnion]
  have h2 : J n (shellRegion n) = J n (shellLo n A) + J n (shellHi n A) := by
    rw [shellRegion_eq_union hQA hAQ₁]
    exact J_union n (measurableSet_shellLo n A) (measurableSet_shellHi n A)
      (shellLo_disjoint_shellHi hn1 hAQ₁ hsep2')
  have b1 := hE n hNE hev
  have b2 := hM n hNM hev
  have b3 := hL n hNL hev
  have hfinal : -(e * (n : ℝ)) ≤ J n (shellLo n A) + J n (shellHi n A) := by
    have hb1 := (abs_le.mp b1).1
    have hb3 := (abs_le.mp b3).1
    linarith
  calc -(e * (n : ℝ)) = -(e * (n : ℝ)) := rfl
    _ ≤ J n (shellLo n A) + J n (shellHi n A) := hfinal
    _ = J n (shellRegion n) := h2.symm
    _ = J n (remainder n ∩ inner n) := by rw [h1]



/-- M1（真证）：核质量整体界 kerMass n w ≤ n+1（0 ≤ w ≤ 1/2）。
证明：单调 + ∫_{-(1/2)}^{1/2} |K_n|² = n+1（指数和展开 + 逐项正交性）。 -/
theorem kerMass_le (n : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    kerMass n w ≤ (n : ℝ) + 1 := by
  have hmono : kerMass n w ≤ kerMass n (1 / 2) := kerMass_mono hw0 hw n
  have hone : kerMass n (1 / 2) = (n : ℝ) + 1 := by
    have hpt : ∀ β : ℝ, ((‖K n β‖ : ℝ) ^ 2 : ℂ) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          E (((j : ℝ) - (k : ℝ)) * β) := by
      intro β
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      unfold K
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [← E_neg, ← E_add]
      congr 1
      ring
    have hterm : ∀ j k : ℕ,
        (∫ β in (-(1 / 2 : ℝ))..(1 / 2), E (((j : ℝ) - (k : ℝ)) * β))
          = if j = k then (1 : ℂ) else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        rw [show ((j : ℝ) - (j : ℝ)) = 0 by ring]
        simp [E]
        norm_num
      · set m : ℤ := (j : ℤ) - (k : ℤ) with hm
        have hm0 : m ≠ 0 := by
          intro h
          apply hjk
          have : (j : ℤ) = (k : ℤ) := by omega
          exact_mod_cast this
        have hmr : ((j : ℝ) - (k : ℝ)) = (m : ℝ) := by
          simp [hm]
        rw [hmr]
        have hmr0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
        have hc : ((2 * Real.pi * (m : ℝ)) : ℝ) ≠ 0 := by positivity
        have hfun : ∀ β : ℝ, E ((m : ℝ) * β) =
            (fun u : ℝ => Complex.exp (u * Complex.I)) ((2 * Real.pi * (m : ℝ)) * β) := by
          intro β
          unfold E
          congr 2
          push_cast
          ring
        simp_rw [hfun]
        rw [intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ => Complex.exp (u * Complex.I))
          (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
          (c := (2 * Real.pi * (m : ℝ))) hc]
        have h1 : (2 * Real.pi * (m : ℝ)) * (-(1 / 2)) = -(Real.pi * (m : ℝ)) := by ring
        have h2 : (2 * Real.pi * (m : ℝ)) * (1 / 2) = Real.pi * (m : ℝ) := by ring
        rw [h1, h2, integral_exp_mul_I_eq_sinc]
        have hsin : Real.sin (Real.pi * (m : ℝ)) = 0 := by
          have h := Real.sin_int_mul_pi m
          rw [mul_comm] at h
          exact h
        have hsinc : Real.sinc (Real.pi * (m : ℝ)) = 0 := by
          have hne : Real.pi * (m : ℝ) ≠ 0 := by positivity
          rw [Real.sinc_of_ne_zero hne, hsin, zero_div]
        rw [hsinc, if_neg hjk]
        simp
    have hInt : (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ((‖K n β‖ : ℝ) ^ 2 : ℂ))
        = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (if j = k then (1 : ℂ) else 0) := by
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k hk
          exact hterm j k
        · intro k hk
          exact ((by unfold E; fun_prop : Continuous fun β : ℝ => E (((j : ℝ) - (k : ℝ)) * β))).intervalIntegrable _ _
      · intro j hj
        exact ((by unfold E; fun_prop : Continuous fun β : ℝ =>
          ∑ k ∈ Finset.range (n + 1), E (((j : ℝ) - (k : ℝ)) * β))).intervalIntegrable _ _
    have hsum : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (if j = k then (1 : ℂ) else 0)) = ((n : ℝ) + 1 : ℂ) := by
      have hinner : ∀ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), (if j = k then (1 : ℂ) else 0)) = 1 := by
        intro j hj
        rw [Finset.sum_ite_eq]
        simp at hj ⊢
        exact hj
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hmain : (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ((‖K n β‖ ^ 2 : ℝ) : ℂ))
        = ((n : ℝ) + 1 : ℂ) := by
      simpa only [Complex.ofReal_pow] using hInt.trans hsum
    have hI : (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ‖K n β‖ ^ 2) = (n : ℝ) + 1 := by
      have h := hmain
      rw [intervalIntegral.integral_ofReal] at h
      exact_mod_cast h
    unfold kerMass
    exact hI
  exact hmono.trans (le_of_eq hone)


/-! ## 13. 状态报告：已证 vs hypothesis（0 占位）

**已真证（本文件内，无占位）：**
- 几何/测度层：全部来自 proof/geometry.lean（作者 lean-geometer）。
- D 层：E_add / E_neg / K_sq_E（K_n(β)²e(−nβ)=|K_n(β)|²）/ S_unit_eq / norm_E / norm_F / J_abs_le_integral。
- M 层：M2 `arc_model_integral`（单弧模型积分）、M3 `modelShell_re`（模型实部展开）、
  M5 `abel_weighted_tail`（Abel 加权尾和）、**M1 `kerMass_le`（kerMass n w ≤ n+1，0≤w≤1/2）**。
- 桥接：`bandF_eq_BandTail`（本文件 bandF 与已构建模块 `BandTail.F` definitionally equal）、
  shellLo/shellHi/shellRegion 的逐弧有限并表示、可测性、`shellLo_disjoint_shellHi`、
  `shellRegion_eq_union`、条件主定理 `inner_floor_of_mean_square` 的组装部分。

**主定理 `inner_floor_of_mean_square` 的显式 hypothesis（按缺口分级）：**

| hypothesis | 内容 | 分级 |
| --- | --- | --- |
| `hGeom` | ∃N, ∀n≥N：Q n ≤ ⌊n^{1/5}⌋ ≤ Q₁ n 且 hsep n ∧ hsep2 n | 🟡 待证-易（polylog vs power；模板 FrontierMedcoreBvBand.polynomialBudget） |
| `hLS` | ∀ε>0 ∃N ∀n≥N Even n → |J(shellHi)| ≤ εn | 🟡 待证-工程（shifted_spectrum 的实数半宽积分形式；需 BvBand olean 或移植） |
| `hErr` | ∀ε>0 ∃N ∀n≥N Even n → |J(shellLo) − (modelShell).re| ≤ εn | 🔴 研究级缺口 E-R1（均方替换 o(n/log n)）经 Cauchy–Schwarz/Young 组装；该组装本身 🟡 工程 |
| `hMF` | ∀ε>0 ∃N ∀n≥N Even n → −εn ≤ (modelShell).re | 🟡 待证-外部依赖：由 M1+M3+M5+harmonic_suffix_floor（FrontierGrhMediumZones:9859，无条件）可推；该模块本地无 olean |

**若要在本文件内继续补证，推荐顺序**：hGeom（易）→ hLS（工程）→ hMF（需构建/导入 FrontierGrhMediumZones 的 olean，
或用 M1+M3+M5 接 harmonic_suffix_floor）→ hErr 中的 C-S 组装（工程）→ 最后只剩 E-R1（研究级缺口）。
-/


end GoldbachInnerFloor

namespace GoldbachInnerFloor

noncomputable section

open MeasureTheory intervalIntegral Filter

open scoped BigOperators

/-! ## 10. 渐近输入：polylog-vs-power 阈值（N = 2^64）

任务书 2 的渐近输入在这里全部真证。核心是初等归纳
2^28 · L^6 ≤ 2^L (L ≥ 64)，取 L = log₂(n+2) 得 2^27 · L^6 ≤ n（n ≥ 2^64），
由此推出 hsep、hsep2 与 Q n < Q₁ n 最终成立。 -/

/-- 初等幂不等式：(L+1)^6 ≤ 2 L^6（L ≥ 64）。 -/
theorem pow_succ_six_le_two_mul_pow_six (L : ℕ) (hL : 64 ≤ L) :
    (L + 1) ^ 6 ≤ 2 * L ^ 6 := by
  have hpow : (L + 1) ^ 6 =
      L ^ 6 + 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 + 15 * L ^ 2 + 6 * L + 1 := by ring
  rw [hpow]
  have h5 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : L ^ 1 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L (by omega)
  have hsum : 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 + 15 * L ^ 2 + 6 * L + 1 ≤ 63 * L ^ 5 := by
    nlinarith [h5, h4, h3, h2, h1]
  have h63 : 63 * L ^ 5 ≤ L * L ^ 5 := by
    have h : 63 ≤ L := by omega
    simpa using Nat.mul_le_mul_right (L ^ 5) h
  have hL6 : L * L ^ 5 = L ^ 6 := by ring
  linarith [hsum, h63, hL6]

/-- 阈值核心归纳：L ≥ 64 时 2^28 · L^6 ≤ 2^L。 -/
theorem pow_mul_pow_six_le_pow (L : ℕ) (hL : 64 ≤ L) :
    2 ^ 28 * L ^ 6 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hstep : (L + 1) ^ 6 ≤ 2 * L ^ 6 := pow_succ_six_le_two_mul_pow_six L (by omega)
    calc 2 ^ 28 * (L + 1) ^ 6 ≤ 2 ^ 28 * (2 * L ^ 6) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2 ^ 28 * L ^ 6) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

/-- n ≥ 2^64 时 2^27 · (log₂(n+2))^6 ≤ n。 -/
theorem pow_log_six_mul_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    2 ^ 27 * (Nat.log 2 (n + 2)) ^ 6 ≤ n := by
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hL : 64 ≤ L := by
    rw [hLdef]
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hpow : 2 ^ 28 * L ^ 6 ≤ 2 ^ L := pow_mul_pow_six_le_pow L hL
  have hlog : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ 28 * L ^ 6 ≤ n + 2 := le_trans hpow hlog
  have hn2 : n + 2 ≤ 2 * n := by omega
  have h2 : 2 * (2 ^ 27 * L ^ 6) ≤ 2 * n := by
    calc 2 * (2 ^ 27 * L ^ 6) = 2 ^ 28 * L ^ 6 := by ring
      _ ≤ n + 2 := h1
      _ ≤ 2 * n := hn2
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- n ≥ 2^64 时 Q n ≤ n^(1/3)/512（实数形式）。 -/
theorem Q_le_rpow_third_div (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 512 := by
  have hpoly := pow_log_six_mul_le n hn
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hcast : (2 : ℝ) ^ 27 * (L : ℝ) ^ 6 ≤ (n : ℝ) := by
    exact_mod_cast hpoly
  have hcube : (512 * (L : ℝ) ^ 2) ^ 3 ≤ (n : ℝ) := by
    have hid : (512 * (L : ℝ) ^ 2) ^ 3 = (2 : ℝ) ^ 27 * (L : ℝ) ^ 6 := by ring
    rw [hid]
    exact hcast
  have h512L2 : 512 * (L : ℝ) ^ 2 = ((512 * (L : ℝ) ^ 2) ^ 3) ^ (1 / 3 : ℝ) := by
    rw [show ((512 * (L : ℝ) ^ 2) ^ 3 : ℝ) = (512 * (L : ℝ) ^ 2) ^ (3 : ℝ) from
        (Real.rpow_natCast _ 3).symm,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 512 * (L : ℝ) ^ 2)]
    norm_num
  have h512 : 512 * (L : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [h512L2]
    exact Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  have hQ : (Q n : ℝ) = (L : ℝ) ^ 2 := by
    rw [Q, ← hLdef]
    push_cast
    ring
  rw [hQ]
  linarith

/-- n ≥ 2^64 时 Q n ≤ n^(1/3)。 -/
theorem Q_le_rpow_third (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℕ) < n := by omega
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have h := Q_le_rpow_third_div n hn
  linarith

/-- Q₁ n ≤ n^(1/3)（对任意 n）。 -/
theorem Q₁_le_rpow_third (n : ℕ) : (Q₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  unfold Q₁
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- n ≥ 2^64 时 n^(1/6) ≥ 2。 -/
theorem two_le_rpow_sixth (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
  have h64 : (64 : ℝ) ≤ (n : ℝ) := by
    have h1 : (64 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast h1
  have h2 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2]
  exact Real.rpow_le_rpow (by norm_num) h64 (by norm_num)

/-- n ≥ 2^64 时 n^(5/6) < n/2。 -/
theorem rpow_five_sixth_lt_half (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (n : ℝ) ^ (5 / 6 : ℝ) < (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h : (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h16 : (2 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := by
    rcases lt_or_eq_of_le (two_le_rpow_sixth n hn) with hlt | heq
    · exact hlt
    · exfalso
      have hx6 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
        norm_num
      rw [← heq] at hx6
      norm_num at hx6
      have h64n : (64 : ℕ) = n := by exact_mod_cast hx6
      have hlt : (64 : ℕ) < 2 ^ 64 := by norm_num
      omega
  have h56pos : (0 : ℝ) < (n : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have step : (n : ℝ) ^ (5 / 6 : ℝ) * 2 < (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hh := mul_lt_mul_of_pos_left h16 h56pos
    simpa [mul_comm] using hh
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [step, h]

/-- 项 1 界：n ≥ 2^64 时 Q n^2 · n^(1/6) < n/2。 -/
theorem Q_sq_mul_rpow_sixth_lt (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q_le_rpow_third n hn
  have hsq : (Q n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hthird : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  have hproduct : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hmono : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
    calc (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
        ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (le_of_lt hnpos) _)
      _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by rw [hthird]
      _ = (n : ℝ) ^ (5 / 6 : ℝ) := hproduct
  exact lt_of_le_of_lt hmono (rpow_five_sixth_lt_half n hn)

/-- 项 2 界：n ≥ 2^64 时 256 Q₁ n^2 · Q n ≤ n/2。 -/
theorem const_mul_Q₁_sq_mul_Q_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) ≤ (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ₁ : (Q₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q₁_le_rpow_third n
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 512 := Q_le_rpow_third_div n hn
  have hQ₁0 : (0 : ℝ) ≤ (Q₁ n : ℝ) := Nat.cast_nonneg _
  have hthird : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  have hApos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hsq : (Q₁ n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hQ₁0 hQ₁ 2
  have hbind : (Q₁ n : ℝ) ^ 2 * (Q n : ℝ)
      ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512) :=
    mul_le_mul hsq hQ (Nat.cast_nonneg _) (by positivity)
  have h256 : 256 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512))
      = (n : ℝ) / 2 := by
    rw [hthird]
    have hmul : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    rw [show (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) / 512)
        = ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / 512 from by ring, hmul]
    ring
  calc 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ)
      = 256 * ((Q₁ n : ℝ) ^ 2 * (Q n : ℝ)) := by ring
    _ ≤ 256 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512)) := by
        exact mul_le_mul_of_nonneg_left hbind (by norm_num)
    _ = (n : ℝ) / 2 := h256

/-- n ≥ 2^64 时 hsep 成立（任务书 hsep 假设的最终成立版）。 -/
theorem hsep_of_large (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) := by
  have h1 := Q_sq_mul_rpow_sixth_lt n hn
  have h2 := const_mul_Q₁_sq_mul_Q_le n hn
  linarith

/-- n ≥ 2^64 时 hsep2 成立。 -/
theorem hsep2_of_large (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ₁ : (Q₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q₁_le_rpow_third n
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q_le_rpow_third n hn
  have hQ₁0 : (0 : ℝ) ≤ (Q₁ n : ℝ) := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hApos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
  have hprod : 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    gcongr
  have hthird : ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ))
      = (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h := (Real.rpow_add hnpos (1 / 3 : ℝ) (1 / 3 : ℝ)).symm
    rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num] at h
    exact h
  have h45 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hsimp : 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ)
      = 2 * (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [show 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ)
        = 2 * (((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ)))
            * (n : ℝ) ^ (1 / 6 : ℝ) from by ring,
      hthird,
      show 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        = 2 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) from by ring,
      h45]
  have hlt := rpow_five_sixth_lt_half n hn
  calc 2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := hprod
    _ = 2 * (n : ℝ) ^ (5 / 6 : ℝ) := hsimp
    _ < (n : ℝ) := by linarith

/-- n ≥ 2^64 时 Q n < Q₁ n。 -/
theorem Q_lt_Q₁_of_large (n : ℕ) (hn : 2 ^ 64 ≤ n) : Q n < Q₁ n := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 512 := Q_le_rpow_third_div n hn
  have hApos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hfloor : (n : ℝ) ^ (1 / 3 : ℝ) < (Q₁ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h8 : (8 : ℝ) ≤ (n : ℝ) := by
    have h1 : (8 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast h1
  have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  have hQ₁ge : (n : ℝ) ^ (1 / 3 : ℝ) / 2 < (Q₁ n : ℝ) := by
    have hx1 : (n : ℝ) ^ (1 / 3 : ℝ) - 1 < (Q₁ n : ℝ) := by linarith
    linarith
  have hlt : (Q n : ℝ) < (Q₁ n : ℝ) := by
    have hdivlt : (n : ℝ) ^ (1 / 3 : ℝ) / 512 < (n : ℝ) ^ (1 / 3 : ℝ) / 2 := by
      have hinv : ((512 : ℝ))⁻¹ < ((2 : ℝ))⁻¹ := by norm_num
      calc (n : ℝ) ^ (1 / 3 : ℝ) / 512
          = (n : ℝ) ^ (1 / 3 : ℝ) * ((512 : ℝ))⁻¹ := by ring
        _ < (n : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ))⁻¹ := mul_lt_mul_of_pos_left hinv hApos
        _ = (n : ℝ) ^ (1 / 3 : ℝ) / 2 := by ring
    linarith
  exact_mod_cast hlt

/-- hsep 最终成立（∃ N, ∀ n ≥ N）。 -/
theorem eventually_hsep :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) :=
  ⟨2 ^ 64, fun n hn => hsep_of_large n hn⟩

/-- hsep2 最终成立。 -/
theorem eventually_hsep2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * (Q₁ n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ) :=
  ⟨2 ^ 64, fun n hn => hsep2_of_large n hn⟩

/-- Q n < Q₁ n 最终成立。 -/
theorem eventually_Q_lt_Q₁ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Q n < Q₁ n :=
  ⟨2 ^ 64, fun n hn => Q_lt_Q₁_of_large n hn⟩


/-! ## 14. hGeom：几何阈值最终成立（threshold N = 2^64）

本段把 geometry.lean §10 的渐近输入迁移进本文件（§14.0），并补上
Q n ≤ ⌊n^{1/5}⌋（新的 10 次幂 polylog-vs-power），最终证明
hGeom：∃N ∀n≥N，Q n ≤ ⌊n^{1/5}⌋ ≤ Q₁ n 且 hsep n ∧ hsep2 n。 -/

/-- 初等幂不等式：(L+1)^10 ≤ 2 L^10（L ≥ 16）。 -/
theorem pow_ten_succ_le_two_mul_pow_ten (L : ℕ) (hL : 16 ≤ L) :
    (L + 1) ^ 10 ≤ 2 * L ^ 10 := by
  have hstep : 16 * (L + 1) ≤ 17 * L := by omega
  have hpow : (16 * (L + 1)) ^ 10 ≤ (17 * L) ^ 10 := Nat.pow_le_pow_left hstep 10
  rw [mul_pow, mul_pow] at hpow
  have hcoef : 17 ^ 10 ≤ 2 * 16 ^ 10 := by norm_num
  have h2 : 17 ^ 10 * L ^ 10 ≤ (2 * 16 ^ 10) * L ^ 10 := Nat.mul_le_mul_right _ hcoef
  have h3 : 16 ^ 10 * (L + 1) ^ 10 ≤ 16 ^ 10 * (2 * L ^ 10) := by
    calc 16 ^ 10 * (L + 1) ^ 10 ≤ 17 ^ 10 * L ^ 10 := hpow
      _ ≤ (2 * 16 ^ 10) * L ^ 10 := h2
      _ = 16 ^ 10 * (2 * L ^ 10) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

/-- 阈值归纳：L ≥ 64 时 2 · L^10 ≤ 2^L。 -/
theorem pow_ten_mul_two_le_pow (L : ℕ) (hL : 64 ≤ L) : 2 * L ^ 10 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hstep : (L + 1) ^ 10 ≤ 2 * L ^ 10 := pow_ten_succ_le_two_mul_pow_ten L (by omega)
    have h1 : 2 * (L + 1) ^ 10 ≤ 2 * (2 * L ^ 10) := Nat.mul_le_mul_left _ hstep
    have h2 : 2 * (2 * L ^ 10) ≤ 2 * (2 ^ L) := Nat.mul_le_mul_left _ ih
    calc 2 * (L + 1) ^ 10 ≤ 2 * (2 * L ^ 10) := h1
      _ ≤ 2 * (2 ^ L) := h2
      _ = 2 ^ (L + 1) := by ring

/-- n ≥ 2^64 时 (log₂(n+2))^10 ≤ n。 -/
theorem pow_log_ten_mul_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Nat.log 2 (n + 2)) ^ 10 ≤ n := by
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hL : 64 ≤ L := by
    rw [hLdef]
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hpow : 2 * L ^ 10 ≤ 2 ^ L := pow_ten_mul_two_le_pow L hL
  have hlog : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 * L ^ 10 ≤ n + 2 := le_trans hpow hlog
  have h2 : 2 * L ^ 10 ≤ 2 * n := le_trans h1 (by omega)
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- n ≥ 2^64 时 Q n ≤ n^(1/5)。 -/
theorem Q_le_rpow_fifth (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hpoly := pow_log_ten_mul_le n hn
  have hL10 : L ^ 10 ≤ n := by
    simpa only [hLdef] using hpoly
  have hL10R : (L : ℝ) ^ 10 ≤ (n : ℝ) := by exact_mod_cast hL10
  have hrpow_eq : ((L : ℝ) ^ 10) ^ (1 / 5 : ℝ) = (L : ℝ) ^ 2 := by
    rw [show ((L : ℝ) ^ 10 : ℝ) = (L : ℝ) ^ (10 : ℝ) from (Real.rpow_natCast _ 10).symm,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (L : ℝ))]
    norm_num
  have hQ : (Q n : ℝ) = (L : ℝ) ^ 2 := by
    rw [Q, ← hLdef]
    push_cast
    ring
  rw [hQ, ← hrpow_eq]
  exact Real.rpow_le_rpow (by positivity) hL10R (by norm_num)

/-- n ≥ 2^64 时 Q n ≤ ⌊n^(1/5)⌋。 -/
theorem Q_le_floor_fifth (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    Q n ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
  apply Nat.le_floor
  exact Q_le_rpow_fifth n hn

/-- n ≥ 1 时 ⌊n^(1/5)⌋ ≤ ⌊n^(1/3)⌋ = Q₁ n。 -/
theorem floor_fifth_le_Q₁ {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ Q₁ n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have := Nat.floor_mono hle
  simpa [Q₁] using this

/-- hGeom（最终成立，threshold N = 2^64）：
Q n ≤ ⌊n^{1/5}⌋ ≤ Q₁ n 且 hsep n、hsep2 n。 -/
theorem hGeom_proved :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Q n ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧
        ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ Q₁ n ∧ hsep n ∧ hsep2 n := by
  refine ⟨2 ^ 64, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  exact ⟨Q_le_floor_fifth n hn, floor_fifth_le_Q₁ hn1, hsep_of_large n hn, hsep2_of_large n hn⟩
/-! ## 15. hLS：大筛截断（shellHi 的整体界）

用已构建模块 Conjectures.Goldbach.FrontierMedcoreBvBand 的移位 Farey 大筛
GoldbachBDH.shifted_spectrum（实数 β 版）证明 L1（shellHi 上 ‖F‖ 积分界），
再由显式常数与 polylog-vs-power 得到 L2：|J n (shellHi n A_n)| ≤ εn。 -/

/-- 桥：BvBand 的 primeSum 与本文件的 S n W 相同（definitionally equal）。 -/
theorem primeSum_eq_S (n : ℕ) (t : ℝ) : GoldbachMajorArc.primeSum n t = S n W t := rfl

/-- num q 的成员判定。 -/
theorem mem_num {q a : ℕ} : a ∈ GoldbachBDH.num q ↔ a < q ∧ Nat.Coprime a q := by
  simp only [GoldbachBDH.num, Finset.mem_filter, Finset.mem_range]

/-- q ≥ 2 时 (range (q+1)).filter (Coprime · q) = num q。 -/
theorem filter_range_succ_eq_num {q : ℕ} (hq : 2 ≤ q) :
    (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) = GoldbachBDH.num q := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, GoldbachBDH.num]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨?_, hc⟩
    by_contra h
    have haq : a = q := by omega
    rw [haq] at hc
    have h1 := (Nat.coprime_self q).mp hc
    omega
  · rintro ⟨ha, hc⟩
    exact ⟨by omega, hc⟩

/-- L1（大筛积分界）：shellHi 上 ‖F‖ 的积分被移位大筛控制。 -/
theorem shiftedSpectrum_integrated (n A : ℕ) (hA : 1 ≤ A) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, ‖(shellHi n A).indicator (F n) t‖ ≤
      2 * (Wcut n / ((A : ℝ) * (n : ℝ))) *
        (((n : ℝ) + 1) + (Q₁ n : ℝ) ^ 2) * GoldbachBDH.weightEnergy n := by
  classical
  let g : ℝ → ℝ := fun t => ‖S n W t‖ ^ 2
  have cg : Continuous g := by
    have h : g = fun t : ℝ => ‖F n t‖ := by
      funext t
      simp only [g, norm_F]
    rw [h]
    exact (continuous_F n).norm
  let R : ℝ := Wcut n / ((A : ℝ) * (n : ℝ))
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 ≤ R := by
    dsimp [R, Wcut]
    positivity
  let center : ℕ → ℕ → ℝ := fun q a => (a : ℝ) / (q : ℝ)
  let Fq : ℕ → ℕ → ℝ → ℝ := fun q a =>
    (Set.Icc (center q a - R) (center q a + R)).indicator g
  have hF (q a : ℕ) : Integrable (Fq q a) volume :=
    (cg.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hp (q a : ℕ) (t : ℝ) : 0 ≤ Fq q a t := by
    by_cases h : t ∈ Set.Icc (center q a - R) (center q a + R)
    · simpa only [Fq, Set.indicator_of_mem h] using sq_nonneg ‖S n W t‖
    · simp [Fq, h]
  let G : ℝ → ℝ := fun t => ∑ q ∈ Finset.Ioc A (Q₁ n), ∑ a ∈ GoldbachBDH.num q, Fq q a t
  have hGi : Integrable G volume :=
    integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hF q a
  have hGp (t : ℝ) : 0 ≤ G t :=
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hp q a t
  have hdom (t : ℝ) : ‖(shellHi n A).indicator (F n) t‖ ≤ G t := by
    by_cases ht : t ∈ shellHi n A
    · rw [Set.indicator_of_mem ht]
      obtain ⟨q, a, hAq, hqQ₁, ha, hcop, hnear⟩ := ht
      have hq2 : 2 ≤ q := by omega
      have hqmem : q ∈ Finset.Ioc A (Q₁ n) := Finset.mem_Ioc.mpr ⟨hAq, hqQ₁⟩
      have hamem : a ∈ GoldbachBDH.num q := by
        rw [← filter_range_succ_eq_num hq2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
      have hrad : Wcut n / ((q : ℝ) * (n : ℝ)) ≤ R := by
        dsimp [R]
        apply div_le_div_of_nonneg_left ?_ (by positivity) ?_
        · dsimp [Wcut]
          positivity
        · have hAq' : (A : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show A ≤ q by omega)
          nlinarith [hAq', hn0]
      have htIcc : t ∈ Set.Icc (center q a - R) (center q a + R) := by
        have h := abs_le.mp (hnear.trans hrad)
        dsimp [center] at *
        constructor <;> linarith [h.1, h.2]
      have hval : ‖F n t‖ = g t := norm_F n t
      rw [hval]
      calc g t = Fq q a t := (Set.indicator_of_mem htIcc g).symm
        _ ≤ ∑ b ∈ GoldbachBDH.num q, Fq q b t :=
            Finset.single_le_sum (fun b _ => hp q b t) hamem
        _ ≤ ∑ r ∈ Finset.Ioc A (Q₁ n), ∑ b ∈ GoldbachBDH.num r, Fq r b t :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun b _ => hp r b t) hqmem
        _ = G t := rfl
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact hGp t
  have htranslate (q a : ℕ) :
      (∫ t, Fq q a t) = ∫ β in -R..R, g (β + center q a) := by
    rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith)]
    unfold Fq
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
    congr 1; congr 1; ring_nf
  calc ∫ t in (0 : ℝ)..1, ‖(shellHi n A).indicator (F n) t‖
      ≤ ∫ t in (0 : ℝ)..1, G t := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact (intervalIntegrable_indicator n (measurableSet_shellHi n A)).norm
        · exact hGi.intervalIntegrable
        · intro t _; exact hdom t
    _ ≤ ∫ t, G t := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact MeasureTheory.setIntegral_le_integral hGi (Filter.Eventually.of_forall hGp)
    _ = ∑ q ∈ Finset.Ioc A (Q₁ n), ∑ a ∈ GoldbachBDH.num q,
          ∫ β in -R..R, g (β + center q a) := by
        unfold G
        rw [MeasureTheory.integral_finsetSum _ (fun q _ => MeasureTheory.integrable_finsetSum _ fun a _ => hF q a)]
        apply Finset.sum_congr rfl
        intro q _
        rw [MeasureTheory.integral_finsetSum _ (fun a _ => hF q a)]
        simp_rw [htranslate]
    _ = ∫ β in -R..R, ∑ q ∈ Finset.Ioc A (Q₁ n), ∑ a ∈ GoldbachBDH.num q,
          g (β + center q a) := by
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro q _
          rw [intervalIntegral.integral_finsetSum]
          exact fun a _ => (cg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
        · intro q _
          apply Continuous.intervalIntegrable
          exact continuous_finsetSum _ fun _ _ => cg.comp (continuous_id.add continuous_const)
    _ ≤ ∫ _β in -R..R, (((n : ℝ) + 1 + (Q₁ n : ℝ) ^ 2) * GoldbachBDH.weightEnergy n) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · apply Continuous.intervalIntegrable
          exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
            cg.comp (continuous_id.add continuous_const)
        · exact continuous_const.intervalIntegrable _ _
        · intro β _
          have hY : 0 < Q₁ n := one_le_Q₁ hn
          have hbridge : ∀ q a : ℕ, g (β + center q a)
              = ‖GoldbachMajorArc.primeSum n (β + (a : ℝ) / (q : ℝ))‖ ^ 2 := by
            intro q a
            simp only [g, center, primeSum_eq_S]
          have h1 : ∑ q ∈ Finset.Ioc A (Q₁ n), ∑ a ∈ GoldbachBDH.num q, g (β + center q a)
              = ∑ q ∈ Finset.Ioc A (Q₁ n), ∑ a ∈ GoldbachBDH.num q,
                  ‖GoldbachMajorArc.primeSum n (β + (a : ℝ) / (q : ℝ))‖ ^ 2 := by
            simp_rw [hbridge]
          rw [h1]
          have hnonneg : ∀ q ∈ Finset.Icc 1 (Q₁ n), q ∉ Finset.Ioc A (Q₁ n) →
              0 ≤ ∑ a ∈ GoldbachBDH.num q,
                ‖GoldbachMajorArc.primeSum n (β + (a : ℝ) / (q : ℝ))‖ ^ 2 :=
            fun q _ _ => Finset.sum_nonneg fun a _ => sq_nonneg _
          have hsub : Finset.Ioc A (Q₁ n) ⊆ Finset.Icc 1 (Q₁ n) := by
            intro q hq
            have h1 := (Finset.mem_Ioc.mp hq).1
            have h2 := (Finset.mem_Ioc.mp hq).2
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg).trans
            (GoldbachBDH.shifted_spectrum n (Q₁ n) hY β)
    _ = _ := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        dsimp [R]
        ring/-! ## 16. L2：大筛预算与 hLS 的最终成立 -/

/-- log₂(n+2) ≤ 4 log n（n ≥ 2）。 -/
theorem hpLog (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
      (show 0 ≤ (n : ℝ) + 1 by linarith)]
  have hl := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) hh
  rw [Real.log_pow] at hl
  norm_num at hl
  have hx' := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have hm := mul_le_mul_of_nonneg_left h2
    (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [hl, hx', hm]

/-- L2 预算：100·Q n·log n·n^{29/30} ≤ ε n 最终成立。 -/
theorem budget_ninths (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      100 * (Q n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) ≤ e * (n : ℝ) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      100 * (Q n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) ≤ e * (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hc := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 30)).comp_tendsto ht).bound (by positivity : 0 < e / 1600)
    filter_upwards [eventually_ge_atTop 2, hc] with n hn hs
    change ‖Real.log (n : ℝ) ^ (3 : ℝ)‖ ≤ (e / 1600) * ‖(n : ℝ) ^ (1 / 30 : ℝ)‖ at hs
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ))] at hs
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hL4 := hpLog n hn
    have hQ : (Q n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
      have hQeq : (Q n : ℝ) = ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 := by
        unfold Q
        push_cast
        ring
      rw [hQeq]
      nlinarith [hL4, hlog0]
    have h1600 : 1600 * (Real.log (n : ℝ)) ^ 3 ≤ e * (n : ℝ) ^ (1 / 30 : ℝ) := by
      nlinarith [hs]
    have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (29 / 30 : ℝ) := Real.rpow_nonneg (le_of_lt hn0) _
    have hstep1 : 100 * (Q n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ)
        ≤ 100 * (16 * (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ)
            * (n : ℝ) ^ (29 / 30 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hr0
      apply mul_le_mul_of_nonneg_right _ hlog0
      apply mul_le_mul_of_nonneg_left hQ (by norm_num)
    refine hstep1.trans ?_
    have h3 : 100 * (16 * (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ)
        = 1600 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (29 / 30 : ℝ) := by ring
    rw [h3]
    calc 1600 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (29 / 30 : ℝ)
        ≤ (e * (n : ℝ) ^ (1 / 30 : ℝ)) * (n : ℝ) ^ (29 / 30 : ℝ) :=
          mul_le_mul_of_nonneg_right h1600 hr0
      _ = e * ((n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ)) := by ring
      _ = e * (n : ℝ) := by
          have hsum : (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn0]
            norm_num
          rw [hsum]
  exact Filter.eventually_atTop.mp hev

/-- 显式放大：2R·((n+1)+Q₁²)·weightEnergy ≤ 36·Q·n^{29/30}·log n。 -/
theorem shiftedSpectrum_bound_arith {n A : ℕ} (hn : 2 ^ 64 ≤ n) (hA1 : 1 ≤ A)
    (hA2 : (n : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (A : ℝ)) :
    2 * (Wcut n / ((A : ℝ) * (n : ℝ))) * (((n : ℝ) + 1) + (Q₁ n : ℝ) ^ 2)
        * GoldbachBDH.weightEnergy n
      ≤ 36 * (Q n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) * Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hQ₁2 : (Q₁ n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h := FrontierBand.denomSquare n (le_trans (by norm_num) hn) (1 / 3 : ℝ) (by norm_num)
    calc (Q₁ n : ℝ) ^ 2 = ((Q₁ n ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (n : ℝ) := by exact_mod_cast h
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hS : (n : ℝ) + 1 + (Q₁ n : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by linarith
  have hWE : GoldbachBDH.weightEnergy n ≤ 3 * (n : ℝ) * Real.log (n : ℝ) := by
    have h1 := GoldbachBDH.energy_bound n hn1
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hnlog0 : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg (le_of_lt hn0) hlog0
    calc GoldbachBDH.weightEnergy n ≤ Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := h1
      _ = Real.log 4 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ 3 * ((n : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right hlog4 hnlog0
      _ = 3 * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hpown : (0 : ℝ) < (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hid : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ))
      = (n : ℝ) ^ (29 / 30 : ℝ) := by
    have hB : (n : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := hpown.ne'
    have hstep_a : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ))
        = (n : ℝ) ^ (1 / 6 : ℝ) * ((n : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (1 / 5 : ℝ) := by
      field_simp
    have hstep_b : (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) := by
      field_simp
    have hnumer : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) = (n : ℝ) ^ (1 / 6 + 1 : ℝ) := by
      have h : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 + 1 / 6 : ℝ) :=
        (Real.rpow_add hn0 _ _).symm
      rw [Real.rpow_one] at h
      rw [show (1 : ℝ) + 1 / 6 = 1 / 6 + 1 by norm_num] at h
      rw [mul_comm ((n : ℝ) ^ (1 / 6 : ℝ)) (n : ℝ)]
      exact h
    have hdiv2 : (n : ℝ) ^ (1 / 6 + 1 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ)
        = (n : ℝ) ^ ((1 / 6 + 1) - 1 / 5 : ℝ) := (Real.rpow_sub hn0 _ _).symm
    rw [hstep_a, hstep_b, hnumer, hdiv2]
    have hexp : (1 / 6 + 1 : ℝ) - 1 / 5 = 29 / 30 := by norm_num
    rw [hexp]
  have hR2 : 2 * (Wcut n / ((A : ℝ) * (n : ℝ)))
      ≤ 4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) := by
    have hnum : (0 : ℝ) ≤ 2 * ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by positivity
    have hbpos : (0 : ℝ) < ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) / 2 := by positivity
    have hden : ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) / 2 ≤ (A : ℝ) * (n : ℝ) := by
      nlinarith [hA2, hn0]
    have hstep := div_le_div_of_nonneg_left hnum hbpos hden
    calc 2 * (Wcut n / ((A : ℝ) * (n : ℝ)))
        = (2 * ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))) / ((A : ℝ) * (n : ℝ)) := by
            rw [Wcut]; ring
      _ ≤ (2 * ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)))
            / (((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) / 2) := hstep
      _ = 4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) := by ring
  have hb0 : (0 : ℝ) ≤ 4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)) := by positivity
  have hWE0 : (0 : ℝ) ≤ GoldbachBDH.weightEnergy n :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have step1 : 2 * (Wcut n / ((A : ℝ) * (n : ℝ))) * (((n : ℝ) + 1) + (Q₁ n : ℝ) ^ 2)
      ≤ (4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)))
          * (3 * (n : ℝ)) := by
    apply mul_le_mul hR2 hS (by positivity) hb0
  have step2 : 2 * (Wcut n / ((A : ℝ) * (n : ℝ))) * (((n : ℝ) + 1) + (Q₁ n : ℝ) ^ 2)
        * GoldbachBDH.weightEnergy n
      ≤ ((4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)))
          * (3 * (n : ℝ))) * (3 * (n : ℝ) * Real.log (n : ℝ)) := by
    apply mul_le_mul step1 hWE hWE0 (by positivity)
  have hBne : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ≠ 0 := by positivity
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  refine step2.trans (le_of_eq ?_)
  calc ((4 * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)))
        * (3 * (n : ℝ))) * (3 * (n : ℝ) * Real.log (n : ℝ))
      = 36 * (Q n : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ 2
          / ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ))) * Real.log (n : ℝ) := by
        field_simp
        ring
    _ = 36 * (Q n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) * Real.log (n : ℝ) := by rw [hid]

/-- hLS（大筛截断，最终成立）：|J n (shellHi n A_n)| ≤ εn，A_n = ⌊n^{1/5}⌋。 -/
theorem largeSieve_shellHi_budget :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |J n (shellHi n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)| ≤ e * (n : ℝ) := by
  intro e he
  obtain ⟨Nb, hNb⟩ := budget_ninths e he
  refine ⟨max (2 ^ 64) Nb, fun n hn _hev => ?_⟩
  have hn64 : 2 ^ 64 ≤ n := le_trans (le_max_left _ _) hn
  have hnb : Nb ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn64
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set A : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ with hAdef
  have hA1 : 1 ≤ A := by
    rw [hAdef]
    apply Nat.le_floor
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 5 : ℝ) := (Real.one_rpow _).symm
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow zero_le_one hnR (by norm_num)
  have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h32 : (32 : ℝ) ≤ (n : ℝ) := by
      have h1 : (32 : ℕ) ≤ n := le_trans (by norm_num) hn64
      exact_mod_cast h1
    have h2 : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
  have hA2 : (n : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (A : ℝ) := by
    have hlt : (n : ℝ) ^ (1 / 5 : ℝ) < (A : ℝ) + 1 := by
      rw [hAdef]
      exact Nat.lt_floor_add_one _
    linarith
  have hJ := J_abs_le_integral n (shellHi n A)
  have hL1 := shiftedSpectrum_integrated n A hA1 hn1
  have harith := shiftedSpectrum_bound_arith (A := A) hn64 hA1 hA2
  have hb := hNb n hnb
  have hmain : |J n (shellHi n A)| ≤ e * (n : ℝ) := by
    calc |J n (shellHi n A)| ≤ ∫ t in (0 : ℝ)..1, ‖(shellHi n A).indicator (F n) t‖ := hJ
      _ ≤ _ := hL1
      _ ≤ 36 * (Q n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) * Real.log (n : ℝ) := harith
      _ ≤ e * (n : ℝ) := by
          have hM : 0 ≤ (Q n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (29 / 30 : ℝ) := by positivity
          nlinarith [hb, hM]
  exact hmain

/-! ## 11b. hMF 真证：模型区下界 `modelShell.re ≥ −εn`

路线（修正说明）：不使用「标准带宽 windowModel + 环带质量绝对值和」的分解——
环带质量绝对值求和不是 o(n)（量级为 Θ(n) 甚至更大），必须依赖 Ramanujan 系数
`coefficient q n` 的前缀抵消。这里改用已构建 olean 的
`Conjectures.Goldbach.FrontierGrhMediumZones` 中的**无条件**定理
`GoldbachGRHSignedModel.harmonic_suffix_floor`（FrontierGrhMediumZones.lean:9859），
再配合 M3（模型实部展开）、M5（Abel 加权尾和）、M1（`kerMass n w ≤ n+1`）直接得到下界。
-/

/-- 外部无条件定理 `harmonic_suffix_floor` 的 `bandF` 形式（通过 `bandF_eq_BandTail` 桥接）。 -/
theorem harmonic_suffix_floor_bandF (e : ℝ) (he : 0 < e) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n X : ℕ, Even n → K ≤ X →
      -e ≤ ∑ q ∈ Finset.Ioc K X, bandF n q / (q : ℝ) := by
  obtain ⟨K₀, hK⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor e he
  refine ⟨K₀, fun K hK' n X hn hKX => ?_⟩
  have h := hK K hK' n X hn hKX
  simpa only [bandF_eq_BandTail] using h

/-- `bandF n q / q = Re coefficient(q,n)`（q>0）。 -/
theorem bandF_div (n q : ℕ) (hq : (q : ℝ) ≠ 0) :
    bandF n q / (q : ℝ) = (coefficient q n).re := by
  rw [bandF]
  field_simp

/-- 模型实部的 Ioc 形式（M3 的重新索引）。 -/
theorem modelShell_re_Ioc (n A : ℕ) :
    (modelShell n A).re =
      ∑ q ∈ Finset.Ioc (Q n) A,
        (bandF n q / (q : ℝ)) * kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
  have hIoc : Finset.Ioc (Q n) A = Finset.Icc (Q n + 1) A := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [modelShell_re n A, ← hIoc]
  apply Finset.sum_congr rfl
  intro q hq
  have hq1 : Q n < q := (Finset.mem_Ioc.mp hq).1
  have hq0 : (q : ℝ) ≠ 0 := by
    have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_trans (one_le_Q n) (le_of_lt hq1))
    exact_mod_cast hqpos.ne'
  rw [bandF_div n q hq0]

set_option maxHeartbeats 2000000 in
/-- **hMF（真证）**：模型区下界。存在 N，使 n ≥ N 且 n 偶时
`−(e n) ≤ (modelShell n ⌊n^{1/5}⌋).re`。 -/
theorem modelShell_floor (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (modelShell n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).re := by
  obtain ⟨K₀, hK⟩ := harmonic_suffix_floor_bandF (e / 2) (by positivity)
  refine ⟨max (2 ^ max K₀ 1) 4, ?_⟩
  intro n hn hev
  set A : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ with hA
  have hn4 : 4 ≤ n := le_trans (le_max_right (2 ^ max K₀ 1) 4) hn
  have hn1 : 1 ≤ n := by omega
  have hnN : 2 ^ max K₀ 1 ≤ n := le_trans (le_max_left (2 ^ max K₀ 1) 4) hn
  have hQK : K₀ ≤ Q n := by
    have hlog : max K₀ 1 ≤ Nat.log 2 (n + 2) := by
      rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)]
      exact le_trans hnN (by omega)
    have h1 : K₀ ≤ Nat.log 2 (n + 2) := le_trans (le_max_left _ _) hlog
    unfold Q
    exact h1.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (Nat.log 2 (n + 2)))
  rw [modelShell_re_Ioc n A]
  by_cases hQA : Q n + 1 ≤ A
  · have hab : Q n ≤ A := by omega
    have hprefix : ∀ i : ℕ, Q n ≤ i → i ≤ A →
        -(e / 2) ≤ ∑ j ∈ Finset.Ioc (Q n) i, bandF n j / (j : ℝ) := by
      intro i hi hiA
      exact hK (Q n) hQK n i hev hi
    have hw0 : ∀ i : ℕ, Q n ≤ i →
        0 ≤ kerMass n (Wcut n / ((i : ℝ) * (n : ℝ))) := by
      intro i hi
      apply kerMass_nonneg n
      unfold Wcut
      positivity
    have hmono : ∀ i : ℕ, Q n ≤ i →
        kerMass n (Wcut n / (((i + 1 : ℕ) : ℝ) * (n : ℝ))) ≤
          kerMass n (Wcut n / ((i : ℝ) * (n : ℝ))) := by
      intro i hi
      refine kerMass_mono (by unfold Wcut; positivity) ?_ n
      unfold Wcut
      have hiR : (0 : ℝ) < (i : ℝ) := by
        have hi0 : 0 < i := lt_of_lt_of_le Nat.zero_lt_one (le_trans (one_le_Q n) hi)
        exact_mod_cast hi0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      omega
    have habel := abel_weighted_tail (fun j => bandF n j / (j : ℝ))
      (fun j => kerMass n (Wcut n / ((j : ℝ) * (n : ℝ)))) (Q n) A (e / 2)
      hab (by positivity) hw0 hmono hprefix
    have hmass : kerMass n (Wcut n / ((Q n : ℝ) * (n : ℝ))) ≤ (n : ℝ) + 1 := by
      apply kerMass_le n (by unfold Wcut; positivity) ?_
      unfold Wcut
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hQn : (0 : ℝ) < (Q n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_Q n)
      rw [show (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((Q n : ℝ) * (n : ℝ))
          = (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) by field_simp]
      have h16 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)
      have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hhalf : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · nlinarith [hn4R]
      have h6 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) / 2 := by
        refine h16.trans ?_
        rw [hsqrt]
        exact hhalf
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      nlinarith [h6]
    have h2 : (e / 2) * kerMass n (Wcut n / ((Q n : ℝ) * (n : ℝ))) ≤ e * (n : ℝ) := by
      have hstep1 : (e / 2) * kerMass n (Wcut n / ((Q n : ℝ) * (n : ℝ))) ≤
          (e / 2) * ((n : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left hmass
        positivity
      have hstep2 : (e / 2) * ((n : ℝ) + 1) ≤ e * (n : ℝ) := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        calc (e / 2) * ((n : ℝ) + 1) = e * (((n : ℝ) + 1) / 2) := by ring
          _ ≤ e * (n : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ he.le
              linarith
      linarith
    set t : ℝ := (e / 2) * kerMass n (Wcut n / ((Q n : ℝ) * (n : ℝ))) with ht
    have habel' : -t ≤ ∑ q ∈ Finset.Ioc (Q n) A,
        (bandF n q / (q : ℝ)) * kerMass n (Wcut n / ((q : ℝ) * (n : ℝ))) := by
      rw [ht]
      exact habel
    have h2' : t ≤ e * (n : ℝ) := by
      rw [ht]
      exact h2
    linarith [habel', h2']
  · have hempty : Finset.Ioc (Q n) A = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod : (0 : ℝ) ≤ e * (n : ℝ) := mul_nonneg he.le hnn
    linarith


def shellHiFrozen (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ < q ∧ q ≤ Q₁ n ∧ (1 : ℕ) ≤ q ∧ a ≤ q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

def modelShell3 (n A B : ℕ) : ℂ :=
  Finset.sum (Finset.Ioc A B) (fun q =>
    Finset.sum ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
      (fun a => ∫ t in ((a : ℝ) / (q : ℝ) - Wcut n / ((q : ℝ) * (n : ℝ)))..
          ((a : ℝ) / (q : ℝ) + Wcut n / ((q : ℝ) * (n : ℝ))),
        ((ram q 1 / (q.totient : ℂ)) * K n (t - (a : ℝ) / (q : ℝ))) ^ 2
          * E (-(n : ℝ) * t)))

theorem modelShell3_eq_modelShell (n A : ℕ) : modelShell3 n (Q n) A = modelShell n A := by
  have h : Finset.Ioc (Q n) A = Finset.Icc (Q n + 1) A := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simp only [modelShell3, modelShell, h]

theorem shellHiFrozen_eq (n : ℕ) :
    shellHiFrozen n = shellHi n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
  ext t
  simp only [shellHiFrozen, shellHi, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, a, h1, h2, h3, h4, h5, h6⟩
    exact ⟨q, a, h1, h2, h4, h5, h6⟩
  · rintro ⟨q, a, h1, h2, h4, h5, h6⟩
    have h0 : 0 ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ := Nat.zero_le _
    exact ⟨q, a, h1, h2, by omega, h4, h5, h6⟩

end

end GoldbachInnerFloor

open MeasureTheory intervalIntegral Complex

theorem Conjectures.Cuts.Task5aa871ac442c97a2fb9b9b80 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℝ := fun (x7 : ℕ) => (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), ⌊(↑x8 : ℝ) ^ (1 / 5 : ℝ)⌋₊ < x10 ∧ x10 ≤ x6 x8 ∧ (1 : ℕ) ≤ x10 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ x7 x8 / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℕ → ℂ := fun (x9 x10 : ℕ) => ∑ x11 ∈ Finset.range x9 with x11.Coprime x9, x2 ((↑x10 : ℝ) * (↑x11 : ℝ) / (↑x9 : ℝ)); have x10 : ℕ → ℝ → ℂ := fun (x10 : ℕ) (x11 : ℝ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ)), x2 ((↑x12 : ℝ) * x11); have x11 : ℕ → ℕ → ℕ → ℂ := fun (x11 x12 x13 : ℕ) => ∑ x14 ∈ Finset.Ioc x12 x13, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14, ∫ (x16 : ℝ) in (↑x15 : ℝ) / (↑x14 : ℝ) - x7 x11 / ((↑x14 : ℝ) * (↑x11 : ℝ))..(↑x15 : ℝ) / (↑x14 : ℝ) + x7 x11 / ((↑x14 : ℝ) * (↑x11 : ℝ)), (x9 x14 (1 : ℕ) / (↑x14.totient : ℂ) * x10 x11 (x16 - (↑x15 : ℝ) / (↑x14 : ℝ))) ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x16); have x12 : ℕ → Set ℝ → ℝ := fun (x12 : ℕ) (x13 : Set ℝ) => (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x13.indicator (x5 x12) x14).re; ∀ (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℕ), ∀ (x16 : ℕ), x15 ≤ x16 → Even x16 → -(x13 * (↑x16 : ℝ)) ≤ x12 x16 (x8 x16) + (x11 x16 (x4 x16) ⌊(↑x16 : ℝ) ^ (1 / 5 : ℝ)⌋₊).re := by
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ GoldbachInnerFloor.J n (GoldbachInnerFloor.shellHiFrozen n) +
      (GoldbachInnerFloor.modelShell3 n (GoldbachInnerFloor.Q n) ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).re
  intro e he
  obtain ⟨NL, hL⟩ := GoldbachInnerFloor.largeSieve_shellHi_budget (e / 2) (by positivity)
  obtain ⟨NM, hM⟩ := GoldbachInnerFloor.modelShell_floor (e / 2) (by positivity)
  refine ⟨max NL NM, fun n hn hev => ?_⟩
  have hNL : NL ≤ n := le_trans (le_max_left _ _) hn
  have hNM : NM ≤ n := le_trans (le_max_right _ _) hn
  have hJ := hL n hNL hev
  have hM' := hM n hNM hev
  rw [GoldbachInnerFloor.shellHiFrozen_eq n,
    GoldbachInnerFloor.modelShell3_eq_modelShell n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊]
  have h1 := (abs_le.mp hJ).1
  linarith
