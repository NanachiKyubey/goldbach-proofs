import Mathlib

-- L-goldbach-frontier-skirt-medium-moduli 的切分方案（cuttable）与组合证明。
-- 本文件不证明冻结命题本身，而是把它拆成两条彼此独立、且都严格弱于原命题的数学输入。
-- child 1 zh: 冻结裙边带里到有理中心的距离不超过 Q 乘 n 的六分之一次幂再除以 qn 的靠近部分，其积分实部最终不小于负的 eps n。
-- child 1 en: Eventual minus eps n real-part floor on the near-centre slice of the frozen skirt band.
-- child 2 zh: 同一冻结裙边带里该半径之外的远心壳层，其积分实部同样最终不小于负的 eps n；这里刻意保留符号，只取带符号的单侧下界，不取绝对值。
-- child 2 en: Eventual minus eps n signed real-part floor on the far-centre shell of the same band, with no absolute value taken.
-- 相对平台已有的 Cut62980a041e742cbfb3fd5d16，远心侧由范数界弱化为带符号单侧界，故本文件的前提严格弱于那份切分的前提。
-- 组合证明只用到三件事：指示函数在集合不交并表示下的线性、区间积分对两个可积被积函数的加性、以及复数实部的加性。

theorem Conjectures.Cuts.Cut89b8bbee321fbe0b8fa23a6c
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let band := fun n : ℕ => (wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n); let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (intervalIntegral (fun t => (band n ∩ inner n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re)
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let band := fun n : ℕ => (wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n); let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (intervalIntegral (fun t => (band n \ inner n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re)
    : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let remSkirt := fun n : ℕ => intervalIntegral (fun t => ((wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (remSkirt n).re) := by
  intro w E S Q arcs f Q₁ H midArcs wideArcs lowWideArcs remSkirt
  let band := fun n : ℕ => (wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)
  let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}
  let I := fun (n : ℕ) (A : Set ℝ) => intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume
  let J := fun (n : ℕ) (A : Set ℝ) => (I n A).re
  change (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ J n (band n ∩ inner n)) at h₁
  change (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ J n (band n \ inner n)) at h₂
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ J n (band n)
  have hMeasGen (n D : ℕ) (R : ℝ) : MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ R / ((q : ℝ) * (n : ℝ))} := by
    have hset : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ R / ((q : ℝ) * (n : ℝ))} =
        ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ | 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ Nat.Coprime a q} ∩ {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ R / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, hq, hD, ha, hc, ht⟩
        exact ⟨q, a, ⟨hq, hD, ha, hc⟩, ht⟩
      · rintro ⟨q, a, ⟨hq, hD, ha, hc⟩, ht⟩
        exact ⟨q, a, hq, hD, ha, hc, ht⟩
    rw [hset]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have mArcs : ∀ n : ℕ, MeasurableSet (arcs n) := fun n => hMeasGen n (Q n) ((Q n : ℝ))
  have mMid : ∀ n : ℕ, MeasurableSet (midArcs n) := fun n => hMeasGen n (Q₁ n) ((Q n : ℝ))
  have mWide : ∀ n : ℕ, MeasurableSet (wideArcs n) := fun n => hMeasGen n (Q₁ n) ((H n : ℝ))
  have mLow : ∀ n : ℕ, MeasurableSet (lowWideArcs n) := fun n => hMeasGen n (Q n) ((H n : ℝ))
  have mInner : ∀ n : ℕ, MeasurableSet (inner n) := fun n => hMeasGen n (Q₁ n) ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))
  have hAdd (n : ℕ) (X Y : Set ℝ) (hX : MeasurableSet X) (hY : MeasurableSet Y) (hdisj : Disjoint X Y) :
      J n (X ∪ Y) = J n X + J n Y := by
    have hf : Continuous (f n) := by
      simp only [f, S, E]
      fun_prop
    have hInt (U : Set ℝ) (hU : MeasurableSet U) :
        IntervalIntegrable (U.indicator (f n)) MeasureTheory.volume 0 1 := by
      have h := hf.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
      exact h.indicator hU
    have hFun : (fun t => (X ∪ Y).indicator (f n) t) =
        fun t => X.indicator (f n) t + Y.indicator (f n) t := by
      funext t
      rw [Set.indicator_union_of_disjoint hdisj]
    unfold J I
    rw [hFun, intervalIntegral.integral_add (hInt X hX) (hInt Y hY), Complex.add_re]
  intro e he
  obtain ⟨N₁, hN₁⟩ := h₁ (e / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (e / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn hEven => ?_⟩
  have mB : MeasurableSet (band n) := ((mWide n).diff (mMid n)).diff ((mLow n).diff (mArcs n))
  have mBinner : MeasurableSet (band n ∩ inner n) := mB.inter (mInner n)
  have mBout : MeasurableSet (band n \ inner n) := mB.diff (mInner n)
  have hpart : (band n ∩ inner n) ∪ (band n \ inner n) = band n := by
    ext t
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro ht
      by_cases h : t ∈ inner n
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
  have hdisj : Disjoint (band n ∩ inner n) (band n \ inner n) :=
    Set.disjoint_left.mpr fun _ ht ht' => ht'.2 ht.2
  have hadd := hAdd n (band n ∩ inner n) (band n \ inner n) mBinner mBout hdisj
  rw [hpart] at hadd
  have h₁n : -(e / 2 * (n : ℝ)) ≤ (I n (band n ∩ inner n)).re := by
    simpa only [J] using hN₁ n (by omega) hEven
  have h₂n : -(e / 2 * (n : ℝ)) ≤ (I n (band n \ inner n)).re := by
    simpa only [J] using hN₂ n (by omega) hEven
  rw [hadd]
  simp only [J]
  linarith only [h₁n, h₂n]
