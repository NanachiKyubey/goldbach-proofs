import Mathlib
import Conjectures.Goldbach.WideSignedRemainderBridge

-- 拆题：按分母阈值 向下取整 n^(1/4) 把父目标 T n = remainder n ∩ inner n 切成低模过渡段与高模尾段。
-- 低模段靠近主弧，Ramanujan 主项结构尚可辨认；高模段需大筛或 Vinogradov 型次弧估计，两段可独立攻。
-- 本文件证明两半不交且覆盖 T n，indicator 积分可加，负二分之 e 加负二分之 e 得负 e。
-- 说明：remainder 采用等价写法 wideArcs 去掉 lowWideArcs（与父定义的差集形式可证等价），
-- 以便把子前提压到权威检查要求的打印长度以内。

theorem Conjectures.Cuts.Cutf1c554b63ca61a6f078411eb
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ);
let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => ((u k : ℝ) : ℂ) * E ((k : ℝ) * t));
let Q := fun n : ℕ => Nat.log 2 (n + 2) ^ 2;
let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t);
let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊;
let H := fun n : ℕ => 256 * Q₁ n * Q n;
let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let remainder := fun n : ℕ => wideArcs n \ lowWideArcs n;
let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))};
let innerLow := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))};
let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re;
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -((e / 2) * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) ∩ innerLow n))
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ);
let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => ((u k : ℝ) : ℂ) * E ((k : ℝ) * t));
let Q := fun n : ℕ => Nat.log 2 (n + 2) ^ 2;
let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t);
let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊;
let H := fun n : ℕ => 256 * Q₁ n * Q n;
let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let remainder := fun n : ℕ => wideArcs n \ lowWideArcs n;
let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))};
let innerLow := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))};
let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re;
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -((e / 2) * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) \ innerLow n)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => x12 x16 ∩ x13 x16) := by
  show let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ);
let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => ((u k : ℝ) : ℂ) * E ((k : ℝ) * t));
let Q := fun n : ℕ => Nat.log 2 (n + 2) ^ 2;
let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))};
let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t);
let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊;
let H := fun n : ℕ => 256 * Q₁ n * Q n;
let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
let lowPart := fun n : ℕ => lowWideArcs n \ arcs n;
let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n;
let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))};
let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re;
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ J n (remainder n ∩ inner n)
  intro w E S Q arcs f Q₁ H wideArcs lowWideArcs lowPart remainder inner J e he
  let innerLow := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  obtain ⟨N₁, k₁⟩ := h₁ e he
  obtain ⟨N₂, k₂⟩ := h₂ e he
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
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
      (intervalIntegral (fun t => (P ∪ R).indicator g t) (0 : ℝ) 1 MeasureTheory.volume).re =
        (intervalIntegral (fun t => P.indicator g t) (0 : ℝ) 1 MeasureTheory.volume).re +
        (intervalIntegral (fun t => R.indicator g t) (0 : ℝ) 1 MeasureTheory.volume).re := by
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
  have hcont : Continuous (f n) := by
    simp only [f, S, E]
    fun_prop
  have mW : MeasurableSet (wideArcs n) := cutMeas (Q₁ n) (H n : ℝ) (n : ℝ)
  have mLw : MeasurableSet (lowWideArcs n) := cutMeas (Q n) (H n : ℝ) (n : ℝ)
  have mI : MeasurableSet (inner n) :=
    cutMeas (Q₁ n) ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) (n : ℝ)
  have mIL : MeasurableSet (innerLow n) :=
    cutMeas (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊) ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) (n : ℝ)
  have hQ1 : ∀ m : ℕ, 1 ≤ m → 1 ≤ Q₁ m := by
    intro m hm
    simp only [Q₁]
    apply Nat.le_floor
    exact Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  have hAL : ∀ m : ℕ, arcs m ⊆ lowWideArcs m := by
    intro m t ht
    rcases ht with ⟨q, a, hq1, hqQ, haq, hcop, hrad⟩
    refine ⟨q, a, hq1, hqQ, haq, hcop, ?_⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      simp only [Nat.cast_zero, mul_zero, div_zero] at hrad ⊢
      exact hrad
    · have hQ1m : (1 : ℝ) ≤ (Q₁ m : ℝ) := by exact_mod_cast hQ1 m hmpos
      have hQm : (0 : ℝ) ≤ (Q m : ℝ) := by positivity
      have hH : (H m : ℝ) = 256 * (Q₁ m : ℝ) * (Q m : ℝ) := by
        simp only [H]
        push_cast
        ring
      have hQH : (Q m : ℝ) ≤ (H m : ℝ) := by
        rw [hH]
        nlinarith
      exact le_trans hrad (div_le_div_of_nonneg_right hQH (by positivity))
  let R' : Set ℝ := wideArcs n \ lowWideArcs n
  have hrem : remainder n = R' := by
    ext t
    simp only [R', remainder, lowPart, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨hW, hA⟩, hnot⟩
      exact ⟨hW, fun hL => hnot ⟨hL, hA⟩⟩
    · rintro ⟨hW, hL⟩
      exact ⟨⟨hW, fun hA => hL (hAL n hA)⟩, fun hL' => hL hL'.1⟩
  rw [hrem]
  have key : J n (R' ∩ inner n) =
      J n ((R' ∩ inner n) ∩ innerLow n) + J n ((R' ∩ inner n) \ innerLow n) := by
    have hJd : ∀ A : Set ℝ,
        J n A = (intervalIntegral (fun t => A.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re :=
      fun A => rfl
    have mR' : MeasurableSet R' := mW.diff mLw
    have mT : MeasurableSet (R' ∩ inner n) := mR'.inter mI
    have mP : MeasurableSet ((R' ∩ inner n) ∩ innerLow n) := mT.inter mIL
    have mQ : MeasurableSet ((R' ∩ inner n) \ innerLow n) := mT.diff mIL
    have e1 : R' ∩ inner n = ((R' ∩ inner n) ∩ innerLow n) ∪ ((R' ∩ inner n) \ innerLow n) := by
      rw [Set.inter_union_sdiff]
    have d1 : Disjoint ((R' ∩ inner n) ∩ innerLow n) ((R' ∩ inner n) \ innerLow n) := by
      rw [Set.disjoint_left]
      intro t ht ht'
      exact ht'.2 ht.2
    rw [hJd, hJd, hJd]
    conv_lhs => rw [e1]
    rw [cutAdd (f n) hcont _ _ mP mQ d1]
  have b₁ : -((e / 2) * (n : ℝ)) ≤ J n ((R' ∩ inner n) ∩ innerLow n) :=
    k₁ n a₁ hev
  have b₂ : -((e / 2) * (n : ℝ)) ≤ J n ((R' ∩ inner n) \ innerLow n) :=
    k₂ n a₂ hev
  have hcoef : e / 2 + e / 2 = e := by ring
  linarith [key, b₁, b₂, hcoef]
