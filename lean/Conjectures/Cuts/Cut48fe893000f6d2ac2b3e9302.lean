import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open MeasureTheory

-- child 1 zh: 同一周期小弧补集上的真素数平方主项实部至少为负八倍 n 除以五。
-- child 1 en: The prime-only square on the original domain has real part at least minus eight fifths of n.
-- child 2 zh: 同域带负频相位的高次素数幂混合误差，其复积分的模不超过 n 除以五。
-- child 2 en: The norm of the phased mixed and higher-power error integral is at most one fifth of n.
theorem Conjectures.Cuts.Cut48fe893000f6d2ac2b3e9302
    (hMain :
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let P := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc 1 n with k.Prime, (Real.log k : ℂ) * E ((k : ℝ)*t)
      let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))}
      let D := fun n : ℕ => Set.Icc (0 : ℝ) 1 \ arcs n
      ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) →
        -(8/5 : ℝ)*(n : ℝ) ≤ (integral (volume.restrict (D n)) (fun t => (P n t)^2 * E (-(n : ℝ)*t))).re)
    (hError :
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let P := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc 1 n with k.Prime, (Real.log k : ℂ) * E ((k : ℝ)*t)
      let U := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc 1 n with IsPrimePow k ∧ ¬k.Prime, (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ)*t)
      let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))}
      let D := fun n : ℕ => Set.Icc (0 : ℝ) 1 \ arcs n
      ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) →
        ‖integral (volume.restrict (D n)) (fun t => (2 * P n t * U n t + (U n t)^2) * E (-(n : ℝ)*t))‖ ≤ (n : ℝ)/5) :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (α : ℝ) => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*E ((k:ℝ)*α); let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))}; ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) → -(9/5:ℝ)*(n:ℝ) ≤ (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 \ arcs n)) (fun t => (S n t)^2*E (-(n:ℝ)*t))).re := by
  classical
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let S := fun (n : ℕ) (α : ℝ) => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*E ((k:ℝ)*α)
  let P := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc 1 n with k.Prime, (Real.log k : ℂ) * E ((k : ℝ)*t)
  let U := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc 1 n with IsPrimePow k ∧ ¬k.Prime, (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ)*t)
  let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))}
  let D := fun n : ℕ => Set.Icc (0 : ℝ) 1 \ arcs n
  have splitS (n : ℕ) (t : ℝ) : S n t = P n t + U n t := by
    simp only [S, P, U, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · by_cases hpow : IsPrimePow k
      · simp [hp, hpow]
      · simp [hp, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  have measArcs (n : ℕ) : MeasurableSet (arcs n) := by
    simp only [arcs, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun z => ?_
    have keep (b : Prop) (f : ℝ → Prop) (hf : MeasurableSet {t | f t}) :
        MeasurableSet {t | b ∧ f t} := by
      by_cases h : b <;> simp [h, hf]
    apply keep; apply keep; apply keep; apply keep
    exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have cE : Continuous E := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have cPhase (a : ℝ) : Continuous (fun t : ℝ => E (a*t)) :=
    cE.comp (continuous_const.mul continuous_id)
  have cSum (K : Finset ℕ) (w : ℕ → ℂ) :
      Continuous (fun t : ℝ => ∑ k ∈ K, w k * E ((k : ℝ)*t)) :=
    continuous_finsetSum K fun k _ => continuous_const.mul (cPhase (k : ℝ))
  change ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) →
    -(9/5 : ℝ)*(n : ℝ) ≤ (integral (volume.restrict (D n)) (fun t => (S n t)^2 * E (-(n:ℝ)*t))).re
  intro n hn hd hu
  let μ := volume.restrict (D n)
  let A := fun t : ℝ => (P n t)^2 * E (-(n:ℝ)*t)
  let B := fun t : ℝ => (2 * P n t * U n t + (U n t)^2) * E (-(n:ℝ)*t)
  have hm : MeasurableSet (D n) := measurableSet_Icc.diff (measArcs n)
  have hsub : D n ⊆ Set.Icc (0:ℝ) 1 := fun _ h => h.1
  have integr (f : ℝ → ℂ) (hf : Continuous f) : Integrable f μ :=
    hf.continuousOn.integrableOn_of_subset_isCompact isCompact_Icc hm hsub
      (measure_ne_top_of_subset hsub isCompact_Icc.measure_ne_top)
  have cp : Continuous (P n) := cSum _ (fun k => (Real.log k : ℂ))
  have cu : Continuous (U n) := cSum _ (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
  have iA : Integrable A μ := integr A ((cp.pow 2).mul (cPhase (-(n : ℝ))))
  have iB : Integrable B μ := integr B
    ((((continuous_const.mul cp).mul cu).add (cu.pow 2)).mul (cPhase (-(n : ℝ))))
  have expand : (fun t : ℝ => (S n t)^2 * E (-(n:ℝ)*t)) = (fun t => A t + B t) := by
    funext t
    dsimp only [A, B]
    rw [splitS n t]
    ring
  have main_bound : -(8/5 : ℝ)*(n : ℝ) ≤ (integral μ A).re := hMain n hn hd hu
  have error_bound : ‖integral μ B‖ ≤ (n : ℝ)/5 := hError n hn hd hu
  have lower := (abs_le.mp ((Complex.abs_re_le_norm (integral μ B)).trans error_bound)).1
  change -(9/5 : ℝ)*(n : ℝ) ≤ (integral μ (fun t => (S n t)^2 * E (-(n:ℝ)*t))).re
  rw [expand, integral_add iA iB, Complex.add_re]
  linarith only [main_bound, lower]
