import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

-- Parent: L-goldbach-cut-fa76d3f5212899596b866b79.
-- Li and Liu, arXiv 2610.26756v1, Proposition 4.1 and equations 13–16.
-- Discussion 6024 by jiyideshenke identifies the mean-square obstruction.
-- The first premise is independent of the target frequency. The second uses
-- just the Möbius/totient model, so it has no prime exponential sum.
-- child 1 zh: 在冻结主弧上，将平滑素数和替换为有理主项时，控制二次误差的绝对积分为 o(X)，与目标频率无关。
-- child 1 en: Bound the integrated quadratic replacement error for the smoothed sum and the Möbius/totient model by o(X), independently of the target frequency.
-- child 2 zh: 在同一主弧上，对有理主项平方的傅里叶系数建立统一正线性下界。
-- child 2 en: Give a uniform positive linear lower bound for the Fourier coefficients of the squared rational model on the same major arcs.

set_option maxHeartbeats 1400000 in
theorem Conjectures.Cuts.Cut380dc1f7162ede9313055efd
    (hError :
      let S := fun (X : ℕ) (t : ℝ) =>
        ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
          (Real.log (p : ℝ) * (Real.smoothTransition (16*((p : ℝ)/X)-1) *
            Real.smoothTransition (15-16*((p : ℝ)/X))) : ℝ) •
            fourier (p : ℤ) (t : AddCircle (1 : ℝ));
      let A := fun (κ : ℝ) (X : ℕ) =>
        ⋃ (q : ℕ) (a : ℤ), if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ)^κ ∧ Nat.Coprime a.natAbs q then
          Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X)) else ∅;
      let T := fun (X : ℕ) (β : ℝ) =>
        ∑ m ∈ Finset.range (X+1),
          (Real.smoothTransition (16*((m : ℝ)/X)-1) *
            Real.smoothTransition (15-16*((m : ℝ)/X))) •
            fourier (m : ℤ) (β : AddCircle (1 : ℝ));
      let V := fun (κ : ℝ) (X : ℕ) (t : ℝ) =>
        ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ)^κ⌋₊,
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            (Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X))).indicator
              (fun u => (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                T X (u-(a : ℝ)/q)) t;
      ∀ κ : ℝ, (4/9 : ℝ) < κ → κ < (9/20 : ℝ) →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
          (∫ t in (0 : ℝ)..1, (A κ X).indicator (fun u =>
            2 * ‖V κ X u‖ * ‖S X u - V κ X u‖ + ‖S X u - V κ X u‖^2) t) ≤ ε * X)
    (hModel :
      let A := fun (κ : ℝ) (X : ℕ) =>
        ⋃ (q : ℕ) (a : ℤ), if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ)^κ ∧ Nat.Coprime a.natAbs q then
          Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X)) else ∅;
      let T := fun (X : ℕ) (β : ℝ) =>
        ∑ m ∈ Finset.range (X+1),
          (Real.smoothTransition (16*((m : ℝ)/X)-1) *
            Real.smoothTransition (15-16*((m : ℝ)/X))) •
            fourier (m : ℤ) (β : AddCircle (1 : ℝ));
      let V := fun (κ : ℝ) (X : ℕ) (t : ℝ) =>
        ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ)^κ⌋₊,
          ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
            (Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X))).indicator
              (fun u => (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                T X (u-(a : ℝ)/q)) t;
      ∀ κ : ℝ, (4/9 : ℝ) < κ → κ < (9/20 : ℝ) → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
        ∀ X ≥ N, ∀ n ∈ Finset.Ioc (X/2) X, Even n →
          c * X ≤ (fourierCoeffOn zero_lt_one
            ((A κ X).indicator (fun u => (V κ X u)^2)) (n : ℤ)).re) : (
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ x10 ∈ Finset.Ioc (x8 / (2 : ℕ)) x8, Even x10 → x6 * (↑x8 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x2 x3 x8).indicator fun (x13 : ℝ) => x1 x8 x13 ^ (2 : ℕ)) (↑x10 : ℤ)).re
) := by
  classical
  let S := fun (X : ℕ) (t : ℝ) =>
    ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
      (Real.log (p : ℝ) * (Real.smoothTransition (16*((p : ℝ)/X)-1) *
        Real.smoothTransition (15-16*((p : ℝ)/X))) : ℝ) •
        fourier (p : ℤ) (t : AddCircle (1 : ℝ))
  let A := fun (κ : ℝ) (X : ℕ) =>
    ⋃ (q : ℕ) (a : ℤ), if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ)^κ ∧ Nat.Coprime a.natAbs q then
      Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X)) else ∅
  let T := fun (X : ℕ) (β : ℝ) =>
    ∑ m ∈ Finset.range (X+1),
      (Real.smoothTransition (16*((m : ℝ)/X)-1) *
        Real.smoothTransition (15-16*((m : ℝ)/X))) •
        fourier (m : ℤ) (β : AddCircle (1 : ℝ))
  let V := fun (κ : ℝ) (X : ℕ) (t : ℝ) =>
    ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ)^κ⌋₊,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => Nat.Coprime a q),
        (Set.Icc ((a : ℝ)/q-(X : ℝ)^κ/(q*X)) ((a : ℝ)/q+(X : ℝ)^κ/(q*X))).indicator
          (fun u => (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            T X (u-(a : ℝ)/q)) t
  intro x1 x2 κ hκlo hκhi
  -- The local prime sum uses scalar multiplication, equivalent to the frozen cast.
  have hS_eq : x1 = S := by
    funext X t
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.real_smul]
  have hA_eq : x2 = A := rfl
  obtain ⟨c,hc,N₁,hmain⟩ := hModel κ hκlo hκhi
  obtain ⟨N₂,herr⟩ := hError κ hκlo hκhi (c/2) (by positivity)
  refine ⟨c/2, by positivity, max N₁ N₂, ?_⟩
  intro X hX n hn heven
  rw [hS_eq,hA_eq]
  let U : ℝ → ℂ := (A κ X).indicator (S X)
  let W : ℝ → ℂ := (A κ X).indicator (V κ X)
  let e : ℝ → ℂ := fun t => U t - W t
  let phase : ℝ → ℂ := fun t => fourier (-(n : ℤ)) (t : AddCircle ((1 : ℝ)-0))
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hA : MeasurableSet (A κ X) := by
    unfold A
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    split <;> simp [measurableSet_Icc]
  have phaseContinuous (m : ℤ) :
      Continuous (fun t : ℝ => fourier m (t : AddCircle (1 : ℝ))) :=
    (fourier m).continuous.comp (AddCircle.continuous_mk' _)
  have boundedContinuous (f : ℝ → ℂ) (hf : Continuous f) : MemLp f ∞ μ := by
    obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hf.continuousOn
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  have hU : MemLp U ∞ μ := by
    apply MemLp.indicator hA.nullMeasurableSet
    apply boundedContinuous
    apply continuous_finsetSum
    intro p _
    have hc : Continuous (fun _ : ℝ => (Real.log (p : ℝ) *
        (Real.smoothTransition (16*((p : ℝ)/X)-1) *
         Real.smoothTransition (15-16*((p : ℝ)/X))) : ℝ)) := continuous_const
    exact hc.smul (phaseContinuous (p : ℤ))
  have hW : MemLp W ∞ μ := by
    apply MemLp.indicator hA.nullMeasurableSet
    unfold V
    apply memLp_finsetSum
    intro q _
    apply memLp_finsetSum
    intro a _
    apply MemLp.indicator measurableSet_Icc.nullMeasurableSet
    apply boundedContinuous
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro m _
    have hc : Continuous (fun _ : ℝ => Real.smoothTransition (16*((m : ℝ)/X)-1) *
         Real.smoothTransition (15-16*((m : ℝ)/X))) := continuous_const
    have hs : Continuous (fun u : ℝ => u - (a : ℝ)/q) :=
      continuous_id.sub continuous_const
    exact hc.smul ((phaseContinuous (m : ℤ)).comp hs)
  have hE : MemLp e ∞ μ := hU.sub hW
  have hphase : MemLp phase ∞ μ := boundedContinuous _
    ((fourier (-(n : ℤ))).continuous.comp (AddCircle.continuous_mk' _))
  have hUSq : MemLp (U * U) ∞ μ := hU.mul hU
  have hWSq : MemLp (W * W) ∞ μ := hW.mul hW
  have intervalMem {F : Type} [NormedAddCommGroup F] {f : ℝ → F}
      (hf : MemLp f ∞ μ) : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf.integrable le_top
  let g : ℝ → ℂ := fun t => phase t * (U t ^ 2 - W t ^ 2)
  let b : ℝ → ℝ := fun t => 2 * ‖W t‖ * ‖e t‖ + ‖e t‖^2
  have hG : MemLp g ∞ μ := by
    have h : MemLp (phase * (U * U - W * W)) ∞ μ :=
      hphase.mul (hUSq.sub hWSq)
    have heq : phase * (U * U - W * W) = g := by
      funext t
      simp [g,pow_two]
    exact heq ▸ h
  have hB : MemLp b ∞ μ := by
    let eu : ℝ → ℝ := fun t => ‖e t‖
    let w2 : ℝ → ℝ := fun t => 2 * ‖W t‖
    have he : MemLp eu ∞ μ := hE.norm
    have hw : MemLp w2 ∞ μ := hW.norm.const_mul 2
    have hcross : MemLp (w2 * eu) ∞ μ := hw.mul he
    have hsq : MemLp (eu * eu) ∞ μ := he.mul he
    have heq : w2 * eu + eu * eu = b := by
      funext t
      simp [w2,eu,b,pow_two]
    exact heq ▸ (hcross.add hsq)
  have h_norm (t : ℝ) : ‖phase t‖ = 1 := by
    simp [phase, fourier_apply]
  have h_point (t : ℝ) : ‖g t‖ ≤ b t := by
    have factor : U t ^ 2 - W t ^ 2 = (2 : ℂ) * W t * e t + e t ^ 2 := by
      dsimp [e]
      ring
    calc
      ‖g t‖ = ‖U t ^ 2 - W t ^ 2‖ := by simp [g,h_norm]
      _ ≤ ‖(2 : ℂ) * W t * e t‖ + ‖e t ^ 2‖ := by rw [factor]; exact norm_add_le _ _
      _ = b t := by simp [b,norm_pow]
  have hB_eq : b = (A κ X).indicator (fun u =>
      2 * ‖V κ X u‖ * ‖S X u - V κ X u‖ + ‖S X u - V κ X u‖^2) := by
    funext t
    by_cases ht : t ∈ A κ X <;> simp [b,e,U,W,ht]
  have transfer :
      ‖∫ t in (0 : ℝ)..1, g t‖ ≤ (c/2) * (X : ℝ) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, b t :=
        intervalIntegral.integral_mono_on (by norm_num) (intervalMem hG.norm)
          (intervalMem hB) (fun t _ => h_point t)
      _ ≤ _ := by rw [hB_eq]; exact herr X ((le_max_right _ _).trans hX)
  have maskSquare (f : ℝ → ℂ) :
      (A κ X).indicator (fun t => f t ^ 2) = (fun t => ((A κ X).indicator f t)^2) := by
    funext t
    by_cases ht : t ∈ A κ X <;> simp [ht]
  have readCoeff (f : ℝ → ℂ) :
      fourierCoeffOn zero_lt_one f (n : ℤ) = ∫ t in (0 : ℝ)..1, phase t * f t := by
    rw [fourierCoeffOn_eq_integral]
    rw [show (1 : ℝ) / ((1 : ℝ)-0) = 1 by norm_num, one_smul]
    simp only [phase, smul_eq_mul]
  have hIntU : IntervalIntegrable (fun t => phase t * (U t)^2) volume 0 1 := by
    rw [show (fun t => phase t * (U t)^2) = phase * (U * U) by ext t; simp [pow_two]]
    exact intervalMem (hphase.mul hUSq)
  have hIntW : IntervalIntegrable (fun t => phase t * (W t)^2) volume 0 1 := by
    rw [show (fun t => phase t * (W t)^2) = phase * (W * W) by ext t; simp [pow_two]]
    exact intervalMem (hphase.mul hWSq)
  have hCoeff :
      fourierCoeffOn zero_lt_one ((A κ X).indicator (fun t => (S X t)^2)) (n : ℤ) -
      fourierCoeffOn zero_lt_one ((A κ X).indicator (fun t => (V κ X t)^2)) (n : ℤ) =
        ∫ t in (0 : ℝ)..1, g t := by
    rw [maskSquare, maskSquare, readCoeff, readCoeff, ← intervalIntegral.integral_sub hIntU hIntW]
    simp only [g, mul_sub, U, W]
  have low := hmain X ((le_max_left _ _).trans hX) n hn heven
  have hRe := (neg_abs_le (∫ t in (0 : ℝ)..1, g t).re).trans'
    (neg_le_neg ((Complex.abs_re_le_norm _).trans transfer))
  rw [← hCoeff, Complex.sub_re] at hRe
  linarith only [low,hRe]
