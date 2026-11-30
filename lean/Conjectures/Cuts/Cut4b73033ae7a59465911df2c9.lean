import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

-- child 1 zh: 对有分母与偶目标互素的窄弧见证的点，证明原掩膜内的积分下界。
-- child 1 en: Bound the masked inner contribution on points with a narrow-arc witness whose denominator is coprime to the target.
-- child 2 zh: 对所有窄弧见证的分母均与偶目标不互素的点，证明互补部分的积分下界。
-- child 2 en: Bound the complementary masked inner contribution where every narrow-arc witness has denominator sharing a factor with the target.
theorem Conjectures.Cuts.Cut4b73033ae7a59465911df2c9
    (hcoprime : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
  let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
  let arc := fun (n cap : ℕ) (width : ℝ) => {t : ℝ | ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ width / ((q : ℝ) * (n : ℝ))}
  let arcs := fun n : ℕ => arc n (Q n) (Q n)
  let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
  let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let H := fun n : ℕ => 256 * Q₁ n * Q n
  let wideArcs := fun n : ℕ => arc n (Q₁ n) (H n)
  let lowWideArcs := fun n : ℕ => arc n (Q n) (H n)
  let lowPart := fun n : ℕ => lowWideArcs n \ arcs n
  let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n
  let inner := fun n : ℕ => arc n (Q₁ n) ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))
  let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re
  let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n)
  let coprimeInner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
    (1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q) ∧ Nat.Coprime q n ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  floor (fun n => (remainder n ∩ inner n) ∩ coprimeInner n))
    (hshared : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
  let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
  let arc := fun (n cap : ℕ) (width : ℝ) => {t : ℝ | ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ width / ((q : ℝ) * (n : ℝ))}
  let arcs := fun n : ℕ => arc n (Q n) (Q n)
  let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
  let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let H := fun n : ℕ => 256 * Q₁ n * Q n
  let wideArcs := fun n : ℕ => arc n (Q₁ n) (H n)
  let lowWideArcs := fun n : ℕ => arc n (Q n) (H n)
  let lowPart := fun n : ℕ => lowWideArcs n \ arcs n
  let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n
  let inner := fun n : ℕ => arc n (Q₁ n) ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))
  let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re
  let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n)
  let coprimeInner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
    (1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q) ∧ Nat.Coprime q n ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  floor (fun n => (remainder n ∩ inner n) \ coprimeInner n)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n ∩ inner n)) := by
  intro w E S Q arcs f Q₁ H wideArcs lowWideArcs lowPart remainder inner J floor ε hε
  have measurableRationalArcs (P : ℕ → ℕ → Prop) (radius : ℕ → ℝ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ, P q a ∧ |t - (a : ℝ) / (q : ℝ)| ≤ radius q} := by
    have arcs_eq :
        {t : ℝ | ∃ q a : ℕ, P q a ∧ |t - (a : ℝ) / (q : ℝ)| ≤ radius q} =
          ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ | P q a} ∩
            {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ radius q} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [arcs_eq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))

  have integralRealPartPartition (f : ℝ → ℂ) (hcontinuous : Continuous f)
      (target mask : Set ℝ) (htarget : MeasurableSet target) (hmask : MeasurableSet mask) :
      (∫ t in (0 : ℝ)..1, target.indicator f t).re =
        (∫ t in (0 : ℝ)..1, (target ∩ mask).indicator f t).re +
        (∫ t in (0 : ℝ)..1, (target \ mask).indicator f t).re := by
    have integrable (s : Set ℝ) (hs : MeasurableSet s) :
        IntervalIntegrable (s.indicator f) MeasureTheory.volume 0 1 := by
      have hf := hcontinuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf ⊢
      exact hf.indicator hs
    have disjoint : Disjoint (target ∩ mask) (target \ mask) :=
      Set.disjoint_left.mpr fun _ hin hout => hout.2 hin.2
    have partition : target.indicator f =
        (fun t => (target ∩ mask).indicator f t + (target \ mask).indicator f t) := by
      rw [← Set.indicator_union_of_disjoint disjoint, Set.inter_union_sdiff]
    conv_lhs => rw [partition]
    rw [intervalIntegral.integral_add (integrable _ (htarget.inter hmask))
      (integrable _ (htarget.diff hmask)), Complex.add_re]
  obtain ⟨N₁, h₁⟩ := hcoprime (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hshared (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn heven => ?_⟩
  let mask : Set ℝ := {t : ℝ | ∃ q a : ℕ,
    (1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q) ∧ Nat.Coprime q n ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  have measArcs (cap : ℕ) (width : ℝ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ width / ((q : ℝ) * (n : ℝ))} := by
    simpa only [and_assoc] using
      measurableRationalArcs (fun q a => 1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧ Nat.Coprime a q)
        (fun q => width / ((q : ℝ) * (n : ℝ)))
  have m₀ : MeasurableSet (arcs n) := measArcs (Q n) (Q n)
  have mw : MeasurableSet (wideArcs n) := measArcs (Q₁ n) (H n)
  have ml : MeasurableSet (lowWideArcs n) := measArcs (Q n) (H n)
  have mi : MeasurableSet (inner n) := measArcs (Q₁ n) ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))
  have mm : MeasurableSet mask := by
    simpa only [mask, and_assoc] using
      measurableRationalArcs
        (fun q a => (1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q) ∧ Nat.Coprime q n)
        (fun q => (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q : ℝ) * (n : ℝ)))
  have mf : Continuous (f n) := by
    simp only [f, S, E]
    fun_prop
  have hsum : J n (remainder n ∩ inner n) =
      J n ((remainder n ∩ inner n) ∩ mask) + J n ((remainder n ∩ inner n) \ mask) :=
    integralRealPartPartition (f n) mf _ mask (((mw.diff m₀).diff (ml.diff m₀)).inter mi) mm
  have b₁ : -(ε / 2 * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) ∩ mask) :=
    h₁ n ((le_max_left _ _).trans hn) heven
  have b₂ : -(ε / 2 * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) \ mask) :=
    h₂ n ((le_max_right _ _).trans hn) heven
  change -(ε * (n : ℝ)) ≤ J n (remainder n ∩ inner n)
  linarith
