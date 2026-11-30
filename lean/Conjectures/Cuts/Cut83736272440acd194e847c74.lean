import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open AddCircle Complex Filter Finset MeasureTheory Set Polynomial
open scoped BigOperators ComplexConjugate Topology

-- Sparse quartic moment from local R181b, equation (2), following Althöfer, Chen, Perelli and Pintz, arXiv:2611.09386, §3.
-- Smooth major-arc setup from Huixi Li and Zhixin Liu, arXiv:2610.26756, §4.
-- Fourier orthogonality and dyadic summation adapt Conjectures.Cuts.Cut90177f1f8f2af69673ae6bfc.

-- child 1 zh: 用同一平滑权和分母截止 X^(2/5)，主弧平方的每个上半尺度偶数傅里叶系数具有正线性下界。
-- child 1 en: Positive linear major-arc square coefficients for upper-half even targets with the exact smooth weight and denominator cutoff X^(2/5).
-- child 2 zh: 用同一平滑权和弧分割，在次弧振幅大于 X^(3/4) 的部分证四次矩 O(X^(5/2+δ))。
-- child 2 en: Fourth moment O(X^(5/2+δ)) on the high-amplitude part of the complementary arcs, for the same weight and cutoff.
-- child 3 zh: 任意四次整系数多项式在稀疏支撑上的指数和八次矩至多 C N^(1+δ)|A|^4。
-- child 3 en: The quartic sparse polynomial eighth moment bound C N^(1+δ)|A|^4 on the unit circle.

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem Conjectures.Cuts.Cut83736272440acd194e847c74
    (hMajor :
      letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
      let C := AddCircle (1 : ℝ)
      let S := fun (X : ℕ) (t : C) =>
        ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
          ((Real.log (p:ℝ)*(Real.smoothTransition (16*((p:ℝ)/X)-1) *
            Real.smoothTransition (15-16*((p:ℝ)/X))):ℝ):ℂ)*fourier (p:ℤ) t
      let A := fun (X : ℕ) => {t : C | ∃ i ∈
        ((Finset.Icc 1 ⌊(X:ℝ)^(2/5:ℝ)⌋₊) ×ˢ Finset.range ⌊(X:ℝ)^(2/5:ℝ)⌋₊).filter
          (fun (i : ℕ × ℕ) => i.2 < i.1 ∧ i.2.Coprime i.1),
        |((AddCircle.equivIoc 1 (-1/2) (t - (((i.2:ℝ)/i.1:ℝ):C))) : ℝ)| ≤
          (X:ℝ)^(2/5:ℝ)/((i.1:ℝ)*X)}

      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ∈ Finset.Ioc (X/2) X, Even m →
        c*X ≤ (fourierCoeff ((A X).indicator (fun t : C => (S X t)^2)) (m:ℤ)).re)
    (hMinor :
      letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
      let C := AddCircle (1 : ℝ)
      let S := fun (X : ℕ) (t : C) =>
        ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
          ((Real.log (p:ℝ)*(Real.smoothTransition (16*((p:ℝ)/X)-1) *
            Real.smoothTransition (15-16*((p:ℝ)/X))):ℝ):ℂ)*fourier (p:ℤ) t
      let A := fun (X : ℕ) => {t : C | ∃ i ∈
        ((Finset.Icc 1 ⌊(X:ℝ)^(2/5:ℝ)⌋₊) ×ˢ Finset.range ⌊(X:ℝ)^(2/5:ℝ)⌋₊).filter
          (fun (i : ℕ × ℕ) => i.2 < i.1 ∧ i.2.Coprime i.1),
        |((AddCircle.equivIoc 1 (-1/2) (t - (((i.2:ℝ)/i.1:ℝ):C))) : ℝ)| ≤
          (X:ℝ)^(2/5:ℝ)/((i.1:ℝ)*X)}

      ∀ δ : ℝ, 0<δ → ∃ D : ℝ, 0<D ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (∫ t in (A X)ᶜ ∩ {t | (X:ℝ)^(3/4:ℝ) < ‖S X t‖},
          ‖S X t‖^4 ∂AddCircle.haarAddCircle) ≤ D*(X:ℝ)^(5/2+δ))
    (hEighth : letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
      ∀ (P : Polynomial ℤ), P.natDegree = 4 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N:ℤ) →
        ∀ k : ℤ, k ≠ 0 →
          (∫ t : AddCircle (1:ℝ), ‖∑ n ∈ A, fourier (k*P.eval n) t‖^8
            ∂AddCircle.haarAddCircle) ≤ C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4) :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (1 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ (x10 x11 x12 : ℕ),                       x10 = (1 : ℕ) →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x18 : ℕ → Prop := fun (x18 : ℕ) =>                                   have x19 : ℤ := (2 : ℤ) * Polynomial.eval (↑x18) x1;                                   ↑x10 ∣ x19 - ↑x11 - ↑x12 ∧ ¬∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ ↑x20 + ↑x21 = x19 ∧ x20 % x10 = x11 ∧ x21 % x10 = x12;                                 ∀ [x19 : DecidablePred x18], ↑(Finset.filter x18 (Finset.Icc (1 : ℕ) x8)).card ≤ x7 * ↑x8 ^ ((3 / 4 : ℝ) + x4) := by
  classical
  let Circle := AddCircle (1:ℝ)
  letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure Circle := AddCircle.haarAddCircle
  let weight (u : ℝ) : ℝ := Real.smoothTransition (16*u-1)*Real.smoothTransition (15-16*u)

  let primeWave (X : ℕ) (t : Circle) : ℂ :=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,
      ((Real.log (p:ℝ)*weight ((p:ℝ)/X):ℝ):ℂ)*fourier (p:ℤ) t

  let arcIndices (Q : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter (fun i => i.2 < i.1 ∧ i.2.Coprime i.1)

  let position (i : ℕ × ℕ) (t : Circle) : ℝ :=
    (AddCircle.equivIoc 1 (-1/2) (t - (((i.2:ℝ)/i.1:ℝ):Circle)) : ℝ)

  let major (X : ℕ) : Set Circle :=
    {t | ∃ i ∈ arcIndices ⌊(X:ℝ)^(2/5:ℝ)⌋₊,
      |position i t| ≤ (X:ℝ)^(2/5:ℝ)/((i.1:ℝ)*X)}

  have position_measurable (i : ℕ × ℕ) : Measurable (position i) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1:ℝ) (-1/2)).measurable.comp
      (measurable_id.sub measurable_const))

  have major_measurable (X : ℕ) : MeasurableSet (major X) := by
    have hEq : major X =
        ⋃ i ∈ arcIndices ⌊(X:ℝ)^(2/5:ℝ)⌋₊,
          {t | |position i t| ≤ (X:ℝ)^(2/5:ℝ)/((i.1:ℝ)*X)} := by
      ext t
      simp [major]
    rw [hEq]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
      measurableSet_le (by
        simpa only [Function.comp_def, Real.norm_eq_abs] using
          (continuous_norm.measurable.comp (position_measurable i))) measurable_const))

  have primeWave_continuous (X : ℕ) : Continuous (primeWave X) := by
    apply continuous_finsetSum
    intro p hp
    exact continuous_const.mul ((fourier (p:ℤ)).continuous)

  let exceptional (P : Polynomial ℤ) (n : ℕ) : Prop :=
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ) = 2*P.eval (n:ℤ)

  let polynomialPacket (P : Polynomial ℤ) (A : Finset ℕ) (t : Circle) : ℂ :=
    ∑ n ∈ A, fourier (-2*P.eval (n:ℤ)) t

  have polynomialPacket_continuous (P : Polynomial ℤ) (A : Finset ℕ) :
      Continuous (polynomialPacket P A) := by
    exact continuous_finsetSum _ (fun n _ => (fourier (-2*P.eval (n:ℤ))).continuous)

  have prime_square_coeff_zero {X : ℕ} (P : Polynomial ℤ) {m : ℕ} (hm : exceptional P m) :
      fourierCoeff (fun t : Circle => (primeWave X t)^2) (2*P.eval (m:ℤ)) = 0 := by
    classical
    let S := (range (X+1)).filter Nat.Prime
    let w (n : ℕ) : ℂ := ((Real.log (n:ℝ)*weight ((n:ℝ)/X):ℝ):ℂ)
    let F (y : ℕ × ℕ) (t : Circle) : ℂ :=
      (w y.1 * w y.2) * fourier ((y.1:ℤ)+(y.2:ℤ)) t
    have hExp : (fun t : Circle => (primeWave X t)^2) = ∑ y ∈ S.product S, F y := by
      funext t
      change ((∑ p ∈ S, w p*fourier (p:ℤ) t)^2) = _
      rw [sq,Finset.sum_mul_sum,Finset.sum_apply,
        show (∑ y ∈ S.product S, F y t) = ∑ p ∈ S, ∑ q ∈ S, F (p,q) t from Finset.sum_product ..]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      simp only [F,fourier_add]
      ring
    have hI (y : ℕ × ℕ) : Integrable (F y) μ :=
      (continuous_const.mul (fourier ((y.1:ℤ)+(y.2:ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hExp,fourierCoeff.sum _ _ (fun y _ => hI y),Finset.sum_apply]
    apply sum_eq_zero
    rintro ⟨p,q⟩ hpq
    have hp := (mem_filter.mp (mem_product.mp hpq).1).2
    have hq := (mem_filter.mp (mem_product.mp hpq).2).2
    have hNe : 2*P.eval (m:ℤ) ≠ (p:ℤ)+q := fun he => hm ⟨p,q,hp,hq,he.symm⟩
    calc
      _ = (w p * w q) * fourierCoeff (fourier ((p:ℤ)+(q:ℤ))) (2*P.eval (m:ℤ)) :=
        fourierCoeff.const_mul (T := (1:ℝ)) _ _ _
      _ = 0 := by rw [fourierCoeff_fourier, Pi.single_eq_of_ne hNe, mul_zero]

  have continuous_integrable {F : Circle → ℂ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

  have exceptional_count_le_covariance (X : ℕ) (P : Polynomial ℤ) (A : Finset ℕ)
      (G : Set Circle) (hG : MeasurableSet G) (c : ℝ)
      (hBad : ∀ m ∈ A, exceptional P m)
      (hFloor : ∀ m ∈ A, c*X ≤ (fourierCoeff (G.indicator (fun t : Circle => (primeWave X t)^2))
        (2*P.eval (m:ℤ))).re) :
      c*X*(A.card:ℝ) ≤
        ∫ t in Gᶜ, ‖primeWave X t‖^2 * ‖polynomialPacket P A t‖ ∂μ := by
    let F (m : ℕ) (t : Circle) := fourier (-(2*P.eval (m:ℤ))) t * (primeWave X t)^2
    have hF (m) : Continuous (F m) := ((fourier _).continuous).mul ((primeWave_continuous X).pow 2)
    have hI (m) : Integrable (F m) μ := continuous_integrable (hF m)
    have hMajor (m : ℕ) : (∫ t in G, F m t ∂μ) =
        fourierCoeff (G.indicator (fun t : Circle => (primeWave X t)^2)) (2*P.eval (m:ℤ)) := by
      rw [←integral_indicator hG,fourierCoeff]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by by_cases ht : t ∈ G <;> simp [F,ht,smul_eq_mul])
    have hOpp (m : ℕ) (hm : m ∈ A) : (∫ t in G, F m t ∂μ) = -(∫ t in Gᶜ, F m t ∂μ) := by
      have hh := integral_add_compl hG (hI m)
      have hZero : (∫ t : Circle, F m t ∂μ) = 0 := by
        simpa only [fourierCoeff,F,smul_eq_mul] using prime_square_coeff_zero (X:=X) P (hBad m hm)
      rw [hZero] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hSum : (∑ m ∈ A, ∫ t in G, F m t ∂μ) =
        -∫ t in Gᶜ, (primeWave X t)^2*polynomialPacket P A t ∂μ := by
      calc
        _ = ∑ m ∈ A, -(∫ t in Gᶜ, F m t ∂μ) := by
          apply sum_congr rfl
          intro m hm
          exact hOpp m hm
        _ = -(∑ m ∈ A, ∫ t in Gᶜ, F m t ∂μ) := sum_neg_distrib _
        _ = _ := by
          congr 1
          rw [←integral_finsetSum A (fun m _ => (hI m).integrableOn)]
          apply integral_congr_ae
          exact ae_of_all _ (fun t => by
            change (∑ m ∈ A, F m t) =
              (primeWave X t)^2 * ∑ m ∈ A, fourier (-2*P.eval (m:ℤ)) t
            rw [mul_sum]
            apply sum_congr rfl
            intro m hm
            simp only [F]
            rw [neg_mul,mul_comm])
    calc
      _ = ∑ _m ∈ A, c*X := by simp [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ m ∈ A, (∫ t in G, F m t ∂μ).re := sum_le_sum (fun m hm => by rw [hMajor]; exact hFloor m hm)
      _ = (∑ m ∈ A, ∫ t in G, F m t ∂μ).re := by
        change (∑ m ∈ A, Complex.reCLM (∫ t in G, F m t ∂μ)) =
          Complex.reCLM (∑ m ∈ A, ∫ t in G, F m t ∂μ)
        rw [map_sum]
      _ ≤ ‖∑ m ∈ A, ∫ t in G, F m t ∂μ‖ := re_le_norm _
      _ = ‖∫ t in Gᶜ, (primeWave X t)^2*polynomialPacket P A t ∂μ‖ := by rw [hSum,norm_neg]
      _ ≤ _ := by
        exact (norm_integral_le_integral_norm (μ:=μ.restrict Gᶜ)
          (fun t => (primeWave X t)^2*polynomialPacket P A t)).trans_eq
          (integral_congr_ae (ae_of_all _ (fun t => by
            change ‖(primeWave X t)^2*polynomialPacket P A t‖ =
               ‖primeWave X t‖^2 * ‖polynomialPacket P A t‖
            rw [norm_mul,norm_pow])))

  have rpow_rpow_eq {x r s t : ℝ} (hx : 0 ≤ x) (h : r*s=t) :
      (x^r)^s = x^t := by rw [← Real.rpow_mul hx,h]

  have mixed_holder_eight {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (F K : α → ℝ) (hF : ∀ a, 0 ≤ F a) (hK : ∀ a, 0 ≤ K a)
      (hF₀ : MemLp F (ENNReal.ofReal (8/7)) μ) (hK₀ : MemLp K (ENNReal.ofReal 8) μ)
      (hF₂ : MemLp (fun a => F a ^ (2/7:ℝ)) (ENNReal.ofReal 7) μ)
      (hF₆ : MemLp (fun a => F a ^ (6/7:ℝ)) (ENNReal.ofReal (7/6)) μ) :
      (∫ a, F a*K a ∂μ) ≤
        (∫ a, (F a)^2 ∂μ)^(1/8:ℝ)*(∫ a, F a ∂μ)^(3/4:ℝ)*(∫ a, (K a)^8 ∂μ)^(1/8:ℝ) := by
    have p₁ : (8/7:ℝ).HolderConjugate 8 := by norm_num [Real.holderConjugate_iff]
    have p₂ : (7:ℝ).HolderConjugate (7/6) := by norm_num [Real.holderConjugate_iff]
    have f₁ : 0 ≤ᵐ[μ] F := ae_of_all _ hF
    have k₁ : 0 ≤ᵐ[μ] K := ae_of_all _ hK
    have f₂ : 0 ≤ᵐ[μ] (fun a => F a^(2/7:ℝ)) := ae_of_all _ (fun a => Real.rpow_nonneg (hF a) _)
    have f₆ : 0 ≤ᵐ[μ] (fun a => F a^(6/7:ℝ)) := ae_of_all _ (fun a => Real.rpow_nonneg (hF a) _)
    have h₁ := integral_mul_le_Lp_mul_Lq_of_nonneg p₁ f₁ k₁ hF₀ hK₀
    have h₂ := integral_mul_le_Lp_mul_Lq_of_nonneg p₂ f₂ f₆ hF₂ hF₆
    have expand (a : α) : F a^(2/7:ℝ)*F a^(6/7:ℝ) = F a^(8/7:ℝ) := by
      rw [← Real.rpow_add_of_nonneg (hF a) (by norm_num) (by norm_num)]
      norm_num
    have hp₂ (a : α) : (F a^(2/7:ℝ))^(7:ℝ) = (F a)^2 := by
      rw [rpow_rpow_eq (hF a) (show (2/7:ℝ)*7=2 by norm_num)]
      norm_num
    have hp₆ (a : α) : (F a^(6/7:ℝ))^(7/6:ℝ) = F a := by
      rw [rpow_rpow_eq (hF a) (show (6/7:ℝ)*(7/6)=1 by norm_num),Real.rpow_one]
    simp only [expand,hp₂,hp₆] at h₂
    have h₂' := Real.rpow_le_rpow (integral_nonneg (fun a => Real.rpow_nonneg (hF a) _)) h₂
      (show 0 ≤ (7/8:ℝ) by norm_num)
    have I₂ : 0 ≤ ∫ a, (F a)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have I₁ : 0 ≤ ∫ a, F a ∂μ := integral_nonneg hF
    rw [Real.mul_rpow (Real.rpow_nonneg I₂ _) (Real.rpow_nonneg I₁ _),
      rpow_rpow_eq I₂ (show (1/7:ℝ)*(7/8)=1/8 by norm_num),
      rpow_rpow_eq I₁ (show (1/(7/6):ℝ)*(7/8)=3/4 by norm_num)] at h₂'
    have ht : (1/(8/7):ℝ)=7/8 := by norm_num
    rw [ht] at h₁
    have hg (a : α) : (K a)^(8:ℝ) = (K a)^8 := by norm_num
    simp only [hg] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂' (Real.rpow_nonneg
      (integral_nonneg (fun a => pow_nonneg (hK a) _)) _))

  have count_from_normalized_bound {N ε C c Z : ℝ} (hN : 0 < N) (_hC : 0 ≤ C)
      (hc : 0 < c) (hZ : 0 ≤ Z)
      (h : c*Z ≤ C*N^(3/8+ε/2)*Real.sqrt Z) : Z ≤ (C/c)^2*N^(3/4+ε) := by
    by_cases hz : Z = 0
    · simpa only [hz] using (show 0 ≤ (C/c)^2*N^(3/4+ε) by positivity)
    have hs : 0 < Real.sqrt Z := Real.sqrt_pos.2 (lt_of_le_of_ne hZ (Ne.symm hz))
    have h₁ : c*Real.sqrt Z ≤ C*N^(3/8+ε/2) := by
      apply (mul_le_mul_iff_left₀ hs).mp
      convert h using 1
      rw [mul_assoc,← pow_two,Real.sq_sqrt hZ]
    have h₂ : Real.sqrt Z ≤ (C/c)*N^(3/8+ε/2) := by
      apply (mul_le_mul_iff_left₀ hc).mp
      calc
        _ = c*Real.sqrt Z := mul_comm _ _
        _ ≤ C*N^(3/8+ε/2) := h₁
        _ = (C/c)*N^(3/8+ε/2)*c := by rw [mul_right_comm,div_mul_cancel₀ _ hc.ne']
    have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2
    rw [Real.sq_sqrt hZ,mul_pow,← Real.rpow_mul_natCast hN.le] at H
    have hExp : (3/8+ε/2)*(↑(2:ℕ):ℝ) = 3/4+ε := by push_cast; ring
    rwa [hExp] at H

  have quartic_count_from_moments {X N b c D₂ D₄ D₈ δ ε Z : ℝ}
      (hX : 0 < X) (hN : 1 ≤ N) (hb : 0 ≤ b) (hScale : X ≤ b*N^4)
      (hc : 0 < c) (h₂ : 0 ≤ D₂) (h₄ : 0 ≤ D₄) (h₈ : 0 ≤ D₈) (hZ : 0 ≤ Z)
      (hδ : 0 ≤ δ) (hε : 29*δ ≤ 4*ε)
      (hmix : c*X*Z ≤ (D₄*X^(5/2+δ))^(1/8:ℝ)*(D₂*X^(1+δ))^(3/4:ℝ)*
        (D₈*N^(1+δ)*Z^4)^(1/8:ℝ)) :
      Z ≤ ((D₄^(1/8:ℝ)*D₂^(3/4:ℝ)*D₈^(1/8:ℝ)*b^(1/16+7*δ/8))/c)^2*N^(3/4+ε) := by
    let u : ℝ := 1/16+7*δ/8
    let v : ℝ := (1+δ)/8
    let D := D₄^(1/8:ℝ)*D₂^(3/4:ℝ)*D₈^(1/8:ℝ)
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hN' : 0 < N := by linarith only [hN]
    have hroot : (Z^4)^(1/8:ℝ) = Real.sqrt Z := by
      rw [← Real.rpow_natCast_mul hZ, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hx : X^((5/2+δ)*(1/8:ℝ))*X^((1+δ)*(3/4:ℝ)) = X*X^u := by
      rw [← Real.rpow_add hX,show (5/2+δ)*(1/8:ℝ)+(1+δ)*(3/4:ℝ)=1+u by dsimp only [u]; ring,
        Real.rpow_add hX,Real.rpow_one]
    have hR : (D₄*X^(5/2+δ))^(1/8:ℝ)*(D₂*X^(1+δ))^(3/4:ℝ)*
        (D₈*N^(1+δ)*Z^4)^(1/8:ℝ) = X*(D*X^u*N^v*Real.sqrt Z) := by
      rw [Real.mul_rpow h₄ (by positivity),Real.mul_rpow h₂ (by positivity),
        Real.mul_rpow (by positivity : 0 ≤ D₈*N^(1+δ)) (pow_nonneg hZ _),
        Real.mul_rpow h₈ (by positivity),hroot,← Real.rpow_mul hX.le,← Real.rpow_mul hX.le,
        ← Real.rpow_mul hN'.le]
      dsimp only [D,v]
      rw [show ((1+δ)*(1/8:ℝ)) = (1+δ)/8 by ring]
      linear_combination D₄^(1/8:ℝ)*D₂^(3/4:ℝ)*D₈^(1/8:ℝ)*N^((1+δ)/8)*Real.sqrt Z*hx
    have hX' : X^u ≤ b^u*N^(4*u) := by
      have h := Real.rpow_le_rpow hX.le hScale hu
      rw [Real.mul_rpow hb (by positivity),← Real.rpow_natCast_mul hN'.le] at h
      norm_num at h
      exact h
    have hNpow : N^(4*u)*N^v ≤ N^(3/8+ε/2) := by
      rw [← Real.rpow_add hN']
      apply Real.rpow_le_rpow_of_exponent_le hN
      dsimp only [u,v]
      linarith only [hε]
    have hNormalized : c*Z ≤ (D*b^u)*N^(3/8+ε/2)*Real.sqrt Z := by
      have hRed : c*Z ≤ D*X^u*N^v*Real.sqrt Z := by
        rw [hR,show c*X*Z=X*(c*Z) by ring] at hmix
        exact (mul_le_mul_iff_right₀ hX).mp hmix
      calc
        _ ≤ D*X^u*N^v*Real.sqrt Z := hRed
        _ ≤ D*(b^u*N^(4*u))*N^v*Real.sqrt Z := by gcongr
        _ = (D*b^u)*(N^(4*u)*N^v)*Real.sqrt Z := by ring
        _ ≤ _ := by gcongr
    exact count_from_normalized_bound hN' (by positivity) hc hZ hNormalized

  let bridgeExceptional (P : Polynomial ℤ) (n : ℕ) : Prop :=
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ) = 2*P.eval (n:ℤ)

  let bridgeCount (P : Polynomial ℤ) (F : Finset ℕ) : ℕ := by
    classical
    exact (F.filter (bridgeExceptional P)).card

  have initial_count_of_upper_half (P : Polynomial ℤ) (s A : ℝ) (K : ℕ) (hs : 0 < s)
      (h : ∀ X : ℕ, K ≤ X → (bridgeCount P (Finset.Ioc (X/2) X) : ℝ) ≤ A*(X:ℝ)^s) :
      ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, (bridgeCount P (Finset.Icc 1 X) : ℝ) ≤ D*(X:ℝ)^s := by
    classical
    let r : ℝ := (1/2:ℝ)^s
    have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
    let D := max ((K:ℝ)+1) (A/(1-r))
    have hK : (K:ℝ)+1 ≤ D := le_max_left _ _
    have hD : 0 < D := lt_of_lt_of_le (by positivity) hK
    have hA : A ≤ D*(1-r) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
    refine ⟨D,hD,?_⟩
    intro X
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hX : X = 0
      · simp [bridgeCount,hX,Real.zero_rpow hs.ne']
      have hone : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
      by_cases hlarge : K ≤ X
      · have hprev := ih (X/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hX) (by decide : 1 < 2))
        have hsub : (Finset.Icc 1 X).filter (bridgeExceptional P) ⊆
            (Finset.Icc 1 (X/2)).filter (bridgeExceptional P) ∪ (Finset.Ioc (X/2) X).filter (bridgeExceptional P) := by
          intro n hn
          simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc] at *
          by_cases hhalf : n ≤ X/2
          · exact Or.inl ⟨⟨hn.1.1,hhalf⟩,hn.2⟩
          · exact Or.inr ⟨⟨lt_of_not_ge hhalf,hn.1.2⟩,hn.2⟩
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcast : ((X/2:ℕ):ℝ)*2 ≤ (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self X 2
        have hpow : ((X/2:ℕ):ℝ)^s ≤ (X:ℝ)^s*r := by
          dsimp only [r]
          rw [← Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hs.le
        calc
          _ ≤ (bridgeCount P (Finset.Icc 1 (X/2)) : ℝ) + bridgeCount P (Finset.Ioc (X/2) X) := by
            unfold bridgeCount
            exact_mod_cast hcard
          _ ≤ D*((X/2:ℕ):ℝ)^s+A*(X:ℝ)^s := add_le_add hprev (h X hlarge)
          _ ≤ D*((X:ℝ)^s*r)+A*(X:ℝ)^s := add_le_add (mul_le_mul_of_nonneg_left hpow hD.le) le_rfl
          _ = (D*r+A)*(X:ℝ)^s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
      · have hcount : bridgeCount P (Finset.Icc 1 X) ≤ X := by
          unfold bridgeCount
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Nat.card_Icc]
          omega
        calc
          _ ≤ (X:ℝ) := by exact_mod_cast hcount
          _ ≤ D := by have hxk : (X:ℝ) ≤ K := by exact_mod_cast (show X ≤ K by omega)
                      linarith only [hxk,hK]
          _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hone hs.le) hD.le

  have modulus_one_exception_iff (P : Polynomial ℤ) (m d a b : ℕ)
      (hd : d = 1) (ha : a < d) (hb : b < d) :
      (↑d ∣ (2:ℤ)*P.eval (m:ℤ)-(a:ℤ)-(b:ℤ) ∧
        ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ)+(q : ℤ) = (2:ℤ)*P.eval (m:ℤ) ∧ p % d=a ∧ q % d=b)
        ↔ bridgeExceptional P m := by
    subst d
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [bridgeExceptional,Nat.mod_one]

  have frozen_from_index_blocks
      (h : ∀ P : Polynomial ℤ, P.natDegree = 4 → 0 < P.leadingCoeff →
        ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
          (bridgeCount P (Finset.Ioc (N/2) N) : ℝ) ≤ A*(N:ℝ)^(3/4+ε)) :
      ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ (x9 x10 x11 : ℕ),                     x9 = (1 : ℕ) →                       x10 < x9 →                         x11 < x9 →                           x10.Coprime x9 →                             x11.Coprime x9 →                               have x17 : ℕ → Prop := fun (x17 : ℕ) =>                                 have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17) x1;                                 ↑x9 ∣ x18 - ↑x10 - ↑x11 ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ ↑x19 + ↑x20 = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11;                               ∀ [x18 : DecidablePred x17], ↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card ≤ x6 * ↑x7 ^ ((3 / 4 : ℝ) + x4) := by
    intro P hP hLead ε hε
    obtain ⟨A,K,hA⟩ := h P hP hLead ε hε
    obtain ⟨D,hD,hbound⟩ := initial_count_of_upper_half P (3/4+ε) A K (by positivity) hA
    refine ⟨D,hD,?_⟩
    intro N _ d a b hd ha hb _ _ bad dec
    let p (m : ℕ) := ↑d ∣ (2:ℤ)*P.eval (m:ℤ)-(a:ℤ)-(b:ℤ) ∧
        ¬∃ r s : ℕ, r.Prime ∧ s.Prime ∧ (r:ℤ)+(s:ℤ) = (2:ℤ)*P.eval (m:ℤ) ∧ r % d=a ∧ s % d=b
    change (↑(@Finset.filter ℕ p dec (Finset.Icc 1 N)).card : ℝ) ≤ _
    have hEq : @Finset.filter ℕ p dec (Finset.Icc 1 N) =
        (Finset.Icc 1 N).filter (bridgeExceptional P) := by
      ext m
      simp only [Finset.mem_filter,p,modulus_one_exception_iff P m d a b hd ha hb]
    rw [hEq]
    simpa only [bridgeCount] using hbound N

  let naturalTarget (P : Polynomial ℤ) (n : ℕ) : ℕ := (2*P.eval (n:ℤ)).toNat

  have target_bounds (P : Polynomial ℤ) (hP : P.natDegree = 4) (hLead : 0 < P.leadingCoeff) :
      ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ n ≥ K,
        n^4 ≤ naturalTarget P n ∧ naturalTarget P n ≤ C*n^4 ∧
        (naturalTarget P n:ℤ) = 2*P.eval (n:ℤ) := by
    let B : ℕ := ∑ j ∈ range 4, (P.coeff j).natAbs
    let L : ℕ := P.leadingCoeff.natAbs
    let C : ℕ := 2*(L+B)
    let K : ℕ := max 1 (2*B)
    have hL : (L:ℤ) = P.leadingCoeff := by
      exact Int.natAbs_of_nonneg hLead.le
    have hL1 : 1 ≤ L := by exact_mod_cast (show (1:ℤ) ≤ (L:ℤ) by omega)
    refine ⟨C,K,by dsimp [C]; omega,le_max_left _ _,?_⟩
    intro n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnB : 2*B ≤ n := (le_max_right _ _).trans hn
    have hnZ : (1:ℤ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0:ℤ) ≤ n := by omega
    have hB0 : (0:ℤ) ≤ B := by positivity
    let T : ℤ := ∑ j ∈ range 4, P.coeff j * (n:ℤ)^j
    have hEval : P.eval (n:ℤ) = T + P.leadingCoeff*(n:ℤ)^4 := by
      rw [Polynomial.eval_eq_sum_range, hP,sum_range_succ,←hP,Polynomial.coeff_natDegree]
      rw [hP]
    have hSumAbs : (∑ j ∈ range 4, |P.coeff j|) = (B:ℤ) := by
      unfold B
      push_cast
      rfl
    have hSmall (j : ℕ) (hj : j ∈ range 4) : |P.coeff j*(n:ℤ)^j| ≤ |P.coeff j| * (n:ℤ)^3 := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hn0 _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hnZ (by have hj' := mem_range.mp hj; omega)) (abs_nonneg _)
    have hMinus : -T ≤ (B:ℤ)*(n:ℤ)^3 := by
      unfold T
      rw [←hSumAbs,sum_mul,←sum_neg_distrib]
      apply sum_le_sum
      intro j hj
      exact (neg_le_abs _).trans (hSmall j hj)
    have hLow : -(B:ℤ)*(n:ℤ)^3 ≤ T := by
      rw [neg_mul]
      exact neg_le.mpr hMinus
    have hHigh : T ≤ (B:ℤ)*(n:ℤ)^3 := by
      rw [←hSumAbs, sum_mul]
      exact sum_le_sum (fun j hj => (le_abs_self _).trans (hSmall j hj))
    have h2B : (2:ℤ)*B ≤ n := by exact_mod_cast hnB
    have hLoMul := mul_le_mul_of_nonneg_right h2B (pow_nonneg hn0 3)
    have hLeadOne : (1:ℤ) ≤ P.leadingCoeff := by omega
    have hLoLead := mul_le_mul_of_nonneg_right hLeadOne (pow_nonneg hn0 4)
    have hLo : (n:ℤ)^4 ≤ 2*P.eval (n:ℤ) := by
      rw [hEval]
      nlinarith only [hLow,hLoMul,hLoLead]
    have hHiMul : (B:ℤ)*(n:ℤ)^3 ≤ (B:ℤ)*(n:ℤ)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnZ (by decide)) hB0
    have hHi : 2*P.eval (n:ℤ) ≤ (C:ℤ)*(n:ℤ)^4 := by
      unfold C
      push_cast
      rw [hL,hEval]
      nlinarith only [hHigh,hHiMul]
    have hCast : (naturalTarget P n:ℤ) = 2*P.eval (n:ℤ) :=
      Int.toNat_of_nonneg ((pow_nonneg hn0 4).trans hLo)
    refine ⟨?_,?_,hCast⟩
    · exact_mod_cast (hLo.trans_eq hCast.symm)
    · rw [←hCast] at hHi
      exact_mod_cast hHi

  have upper_half_target_above_base {P : Polynomial ℤ} {N n : ℕ}
      (hn : n ∈ Finset.Ioc (N/2) N) (hLo : n^4 ≤ naturalTarget P n) :
      N^4/16 < naturalTarget P n := by
    have h : N < 2*n := by have q := (Finset.mem_Ioc.mp hn).1; omega
    have hPow : N^4 < (2*n)^4 := pow_lt_pow_left₀ h (Nat.zero_le _) (by decide)
    rw [mul_pow] at hPow
    norm_num at hPow
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)

  have power_windows_cover (B T J : ℕ) (hB : B < T) (hT : T ≤ 2^J*B) :
      ∃ j < J, T ∈ Finset.Ioc ((2^(j+1)*B)/2) (2^(j+1)*B) := by
    induction J with
    | zero => simp at hT; omega
    | succ J ih =>
      by_cases h : T ≤ 2^J*B
      · obtain ⟨j,hj,hj'⟩ := ih h
        exact ⟨j,by omega,hj'⟩
      · refine ⟨J,Nat.lt_succ_self _,Finset.mem_Ioc.mpr ⟨?_,hT⟩⟩
        rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        exact lt_of_not_ge h

  let MajorFloor : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ∈ Finset.Ioc (X/2) X, Even m →
      c*X ≤ (fourierCoeff ((major X).indicator (fun t : Circle => (primeWave X t)^2)) (m:ℤ)).re

  let MinorHigh : Prop :=
    ∀ δ : ℝ, 0<δ → ∃ D : ℝ, 0<D ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∫ t in (major X)ᶜ ∩ {t | (X:ℝ)^(3/4:ℝ) < ‖primeWave X t‖},
        ‖primeWave X t‖^4 ∂μ) ≤ D*(X:ℝ)^(5/2+δ)

  let Eighth : Prop :=
    ∀ (P : Polynomial ℤ), P.natDegree = 4 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N:ℤ) →
        ∀ k : ℤ, k ≠ 0 →
          (∫ t : Circle, ‖∑ n ∈ A, fourier (k*P.eval n) t‖^8 ∂μ) ≤ C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4

  have prime_square_integral (X : ℕ) (hX : 1 ≤ X) :
      (∫ t : Circle, ‖primeWave X t‖^2 ∂μ) ≤ 2*(X:ℝ)*(Real.log X)^2 := by
    let S := (range (X+1)).filter Nat.Prime
    let w (n : ℕ) := Real.log (n:ℝ)*weight ((n:ℝ)/X)
    let G : C(Circle,ℂ) := ∑ p ∈ S, (w p:ℂ) • fourier (p:ℤ)
    have hEq : primeWave X = G := by
      funext t
      unfold primeWave G
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,w,S]
    have ho := (orthonormal_fourier (T := (1:ℝ))).comp (fun k : ℕ => (k:ℤ)) Nat.cast_injective
    have h := ho.inner_sum (fun p => (w p:ℂ)) (fun p => (w p:ℂ)) S
    have hp : (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ) G =
        ∑ p ∈ S, (w p:ℂ) • fourierLp (T := (1:ℝ)) 2 (p:ℤ) := by
      simp [G,fourierLp]
      rfl
    simp only [Function.comp_apply] at h
    rw [←hp,ContinuousMap.inner_toLp] at h
    have hi : Integrable (fun t : Circle => G t * conj (G t)) μ :=
      (G.continuous.mul G.continuous.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hr := congrArg (RCLike.re : ℂ → ℝ) h
    rw [←integral_re hi] at hr
    have hParse : (∫ t : Circle, ‖G t‖^2 ∂μ) = ∑ p ∈ S, (w p)^2 := by
      simpa [Complex.mul_conj,Complex.normSq_eq_norm_sq,pow_two] using hr
    rw [hEq,hParse]
    have hLog := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX)
    have hW (x : ℝ) : 0 ≤ weight x ∧ weight x ≤ 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
          (Real.smoothTransition.le_one _)⟩
    have hpLe (p : ℕ) (hh : p∈S) : p≤X := by
      have := mem_range.mp (mem_filter.mp hh).1
      omega
    calc
      _ ≤ ∑ _p ∈ S, (Real.log X)^2 := by
        apply sum_le_sum
        intro p hh
        have hp := (mem_filter.mp hh).2
        have hnonneg := Real.log_natCast_nonneg p
        have hlog := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hp.pos)
          (show (p:ℝ)≤X by exact_mod_cast hpLe p hh)
        exact pow_le_pow_left₀ (mul_nonneg hnonneg (hW _).1)
          ((mul_le_of_le_one_right hnonneg (hW _).2).trans hlog) 2
      _ = (S.card:ℝ)*(Real.log X)^2 := by simp [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hC : (S.card:ℝ) ≤ (X:ℝ)+1 := by
          exact_mod_cast (show S.card≤X+1 from (card_filter_le _ _).trans_eq (card_range _))
        exact hC.trans (by linarith [show (1:ℝ) ≤ X by exact_mod_cast hX])

  have smaller_integral {f : Circle → ℝ} (hNonneg : ∀ t, 0 ≤ f t) (hF : Integrable f μ)
      (E : Set Circle) : (∫ t in E,f t ∂μ) ≤ ∫ t,f t ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ hNonneg) hF

  have eventual_two_moment {δ : ℝ} (hδ : 0<δ) :
      ∃ K : ℕ, ∀ X ≥ K, 1 ≤ X ∧
        (∫ t : Circle, ‖primeWave X t‖^2 ∂μ) ≤ 2*(X:ℝ)^(1+δ) := by
    have hL := ((isLittleO_log_rpow_rpow_atTop 2 hδ).bound (show (0:ℝ)<1 by norm_num)).natCast_atTop
    have hAll : ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧
        (∫ t : Circle, ‖primeWave X t‖^2 ∂μ) ≤ 2*(X:ℝ)^(1+δ) := by
      filter_upwards [eventually_ge_atTop (1:ℕ),hL] with X hX hlog
      refine ⟨hX,(prime_square_integral X hX).trans ?_⟩
      have hx : (0:ℝ)<X := by exact_mod_cast hX
      have hn : (Real.log X)^2 ≤ (X:ℝ)^δ := by
        exact (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs,Real.rpow_two,one_mul,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hlog)
      rw [Real.rpow_add hx,Real.rpow_one]
      calc
        _ ≤ 2*(X:ℝ)*(X:ℝ)^δ := by gcongr
        _ = _ := by ring
    exact eventually_atTop.mp hAll

  have full_minor_fourth (hMinor : MinorHigh) {δ : ℝ} (hδ : 0<δ) :
      ∃ D : ℝ, 0<D ∧ ∃ K : ℕ, ∀ X ≥ K,
        (∫ t in (major X)ᶜ, ‖primeWave X t‖^4 ∂μ) ≤ D*(X:ℝ)^(5/2+δ) := by
    obtain ⟨D,hD,M,hM⟩ := hMinor δ hδ
    obtain ⟨K,hK⟩ := eventual_two_moment hδ
    refine ⟨D+2,by positivity,max M K,?_⟩
    intro X hX
    have hTwoMoment := hK X ((le_max_right _ _).trans hX)
    have hX₁ := hTwoMoment.1
    have h₂ := hTwoMoment.2
    have hx : (0:ℝ)<X := by exact_mod_cast hX₁
    let E := (major X)ᶜ
    let H := {t : Circle | (X:ℝ)^(3/4:ℝ) < ‖primeWave X t‖}
    have hH : MeasurableSet H := (isOpen_lt continuous_const (primeWave_continuous X).norm).measurableSet
    have hE : MeasurableSet E := (major_measurable X).compl
    let f (t : Circle) := ‖primeWave X t‖^4
    let g (t : Circle) := ‖primeWave X t‖^2
    have hf : Integrable f μ := (((primeWave_continuous X).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    have hg : Integrable g μ := (((primeWave_continuous X).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    have hSplit : (∫ t in E, f t ∂μ) = (∫ t in E∩H, f t ∂μ) + ∫ t in E∩Hᶜ, f t ∂μ := by
      have hh := integral_add_compl (μ:=μ.restrict E) hH (hf.integrableOn (s:=E))
      rw [Measure.restrict_restrict hH,Measure.restrict_restrict hH.compl] at hh
      rw [Set.inter_comm E H, Set.inter_comm E Hᶜ]
      exact hh.symm
    have hLow (t : Circle) (ht : t∈ E∩Hᶜ) : f t ≤ (X:ℝ)^(3/2:ℝ)*g t := by
      have hT : ‖primeWave X t‖ ≤ (X:ℝ)^(3/4:ℝ) := le_of_not_gt ht.2
      have hPower : ((X:ℝ)^(3/4:ℝ))^2 = (X:ℝ)^(3/2:ℝ) := by
        rw [←Real.rpow_mul_natCast hx.le]
        congr 1
        norm_num
      unfold f g
      rw [←hPower,show (4:ℕ)=2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT 2) (sq_nonneg _)
    have hLowInt : (∫ t in E∩Hᶜ, f t ∂μ) ≤ 2*(X:ℝ)^(5/2+δ) := by
      calc
        _ ≤ ∫ t in E∩Hᶜ, (X:ℝ)^(3/2:ℝ)*g t ∂μ :=
          setIntegral_mono_on hf.integrableOn (hg.const_mul _).integrableOn (hE.inter hH.compl) hLow
        _ = (X:ℝ)^(3/2:ℝ) * ∫ t in E∩Hᶜ, g t ∂μ := integral_const_mul _ _
        _ ≤ (X:ℝ)^(3/2:ℝ)*(2*(X:ℝ)^(1+δ)) := mul_le_mul_of_nonneg_left
          ((smaller_integral (fun _ => sq_nonneg _) hg _).trans h₂) (by positivity)
        _ = _ := by rw [←mul_left_comm,←Real.rpow_add hx]; congr 2; ring
    change (∫ t in E,f t ∂μ) ≤ _
    rw [hSplit]
    exact (add_le_add (hM X ((le_max_left _ _).trans hX)) hLowInt).trans_eq (by ring)

  have continuous_packet_memLp {E : Set Circle} {f : Circle → ℝ}
      (hf : Continuous f) (p : ENNReal) : MemLp f p (μ.restrict E) :=
    (hf.memLp_of_hasCompactSupport (μ:=μ) (p:=p) (HasCompactSupport.of_compactSpace _)).restrict E

  have count_with_window_moments (P : Polynomial ℤ) (A : Finset ℕ) (X : ℕ)
      (c : ℝ) (hBad : ∀ n ∈ A, exceptional P n)
      (hFloor : ∀ n ∈ A, c*X ≤ (fourierCoeff ((major X).indicator
        (fun t : Circle => (primeWave X t)^2)) (2*P.eval (n:ℤ))).re) :
      c*X*(A.card:ℝ) ≤
        (∫ t in (major X)ᶜ, ‖primeWave X t‖^4 ∂μ)^(1/8:ℝ) *
        (∫ t : Circle, ‖primeWave X t‖^2 ∂μ)^(3/4:ℝ) *
        (∫ t : Circle, ‖polynomialPacket P A t‖^8 ∂μ)^(1/8:ℝ) := by
    let F (t : Circle) := ‖primeWave X t‖^2
    let K (t : Circle) := ‖polynomialPacket P A t‖
    let E := (major X)ᶜ
    have hFC : Continuous F := (primeWave_continuous X).norm.pow 2
    have hKC : Continuous K := (polynomialPacket_continuous P A).norm
    have hF t : 0 ≤ F t := sq_nonneg _
    have hK t : 0 ≤ K t := norm_nonneg _
    have h₂C : Continuous (fun t => F t^(2/7:ℝ)) := hFC.rpow_const (fun _ => Or.inr (by norm_num))
    have h₆C : Continuous (fun t => F t^(6/7:ℝ)) := hFC.rpow_const (fun _ => Or.inr (by norm_num))
    have hHold := mixed_holder_eight (μ.restrict E) F K hF hK
      (continuous_packet_memLp hFC _) (continuous_packet_memLp hKC _)
      (continuous_packet_memLp h₂C _) (continuous_packet_memLp h₆C _)
    have hIntF : Integrable F μ := hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntK : Integrable (fun t => K t ^ 8) μ :=
      (hKC.pow 8).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF₂ : (∫ t in E, F t^2 ∂μ) = ∫ t in E, ‖primeWave X t‖^4 ∂μ := by
      simp only [F,←pow_mul]
    rw [hF₂] at hHold
    refine (exceptional_count_le_covariance X P A (major X) (major_measurable X) c hBad hFloor).trans (hHold.trans ?_)
    have hN₁ : 0 ≤ ∫ t in E, F t ∂μ := integral_nonneg hF
    have hN₂ : 0 ≤ ∫ t in E, K t^8 ∂μ := integral_nonneg (fun t => pow_nonneg (hK t) _)
    have hN₄ : 0 ≤ ∫ t in E, ‖primeWave X t‖^4 ∂μ := integral_nonneg (fun _ => by positivity)
    have hDom₁ := Real.rpow_le_rpow hN₁ (smaller_integral hF hIntF E) (by norm_num : (0:ℝ)≤3/4)
    have hDom₂ := Real.rpow_le_rpow hN₂ (smaller_integral (fun t => pow_nonneg (hK t) _) hIntK E)
      (by norm_num : (0:ℝ)≤1/8)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hDom₁ (Real.rpow_nonneg hN₄ _)) hDom₂
      (Real.rpow_nonneg hN₂ _) (by positivity)

  have conditional_upper_half (hMajor : MajorFloor) (hMinor : MinorHigh) (hEighth : Eighth)
      (P : Polynomial ℤ) (hP : P.natDegree = 4) (hLead : 0 < P.leadingCoeff)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ A : ℝ, ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
        (bridgeCount P (Finset.Ioc (N/2) N):ℝ) ≤ A*(N:ℝ)^(3/4+ε) := by
    obtain ⟨c,hc,K₁,hFloor⟩ := hMajor
    let δ : ℝ := ε/100
    have hδ : 0<δ := by unfold δ; positivity
    obtain ⟨D₄,hD₄,K₄,hFourth⟩ := full_minor_fourth hMinor hδ
    obtain ⟨K₂,hSecond⟩ := eventual_two_moment hδ
    obtain ⟨D₈,hD₈,hE₈⟩ := hEighth P hP δ hδ
    obtain ⟨C,K,hC,hK,hTarget⟩ := target_bounds P hP hLead
    let J := 32*C
    let b : ℝ := (2^J:ℕ)
    let A₀ : ℝ := ((D₄^(1/8:ℝ)*2^(3/4:ℝ)*D₈^(1/8:ℝ)*b^(1/16+7*δ/8))/c)^2
    let M := 1+K₁+K₂+K₄
    refine ⟨J*A₀,4+2*K+16*M,?_⟩
    intro N hN
    let B := N^4/16
    have hN₁ : 1 ≤ N := by omega
    have hNpow : N ≤ N^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hN₁ (show (1:ℕ)≤4 by decide)
    have hB : M ≤ B := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
      exact (by omega : M*16 ≤ N).trans hNpow
    have hB₁ : 1 ≤ B := (by unfold M; omega : 1≤M).trans hB
    have hN4 : N^4 ≤ 32*B := by
      have h := Nat.div_add_mod (N^4) 16
      have hi := Nat.mod_lt (N^4) (by decide : 0<16)
      change 16*B + N^4 % 16 = N^4 at h
      omega
    let E := (Finset.Ioc (N/2) N).filter (exceptional P)
    let X (j : ℕ) := 2^(j+1)*B
    let F (j : ℕ) := E.filter (fun n => naturalTarget P n ∈ Finset.Ioc (X j/2) (X j))
    have hTarget' (n : ℕ) (hn : n ∈ E) :
        n^4 ≤ naturalTarget P n ∧ naturalTarget P n ≤ C*n^4 ∧
        (naturalTarget P n:ℤ) = 2*P.eval (n:ℤ) := by
      have hn' := (Finset.mem_Ioc.mp (mem_filter.mp hn).1).1
      exact hTarget n (by omega)
    have hCover : E ⊆ (range J).biUnion F := by
      intro n hn
      obtain ⟨hLo,hHi,_⟩ := hTarget' n hn
      have hE := (mem_filter.mp hn).1
      have hBlt : B < naturalTarget P n := upper_half_target_above_base hE hLo
      have hUp : naturalTarget P n ≤ 2^J*B := by
        calc
          _ ≤ C*n^4 := hHi
          _ ≤ C*N^4 := by gcongr; exact (Finset.mem_Ioc.mp hE).2
          _ ≤ C*(32*B) := by gcongr
          _ = J*B := by unfold J; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (show J < 2^J from Nat.lt_two_pow_self).le
      obtain ⟨j,hj,hw⟩ := power_windows_cover B (naturalTarget P n) J hBlt hUp
      exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨hn,hw⟩⟩
    have hPer (j : ℕ) (hj : j∈range J) : ((F j).card:ℝ) ≤ A₀*(N:ℝ)^(3/4+ε) := by
      have hXlo : B ≤ X j :=
        le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide : (1:ℕ)≤2))
      have hXR : (X j:ℝ) ≤ b*(N:ℝ)^4 := by
        have hj' : j+1 ≤ J := mem_range.mp hj
        have hh : X j ≤ (2^J:ℕ)*N^4 :=
          Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hj') (Nat.div_le_self _ _)
        change (X j:ℝ) ≤ ((2^J:ℕ):ℝ)*(N:ℝ)^4
        exact_mod_cast hh
      have hXpos : (0:ℝ) < X j := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hB₁.trans hXlo))
      have hBad (n : ℕ) (hn : n∈F j) : exceptional P n := (mem_filter.mp (mem_filter.mp hn).1).2
      have hMajorCoef (n : ℕ) (hn : n∈F j) :
          c*X j ≤ (fourierCoeff ((major (X j)).indicator (fun t : Circle => (primeWave (X j) t)^2))
            (2*P.eval (n:ℤ))).re := by
        have hCast := (hTarget' n (mem_filter.mp hn).1).2.2
        have hEven : Even (naturalTarget P n) := by
          have hp0 : 0 ≤ P.eval (n:ℤ) := by linarith only [hCast,Int.natCast_nonneg (naturalTarget P n)]
          refine ⟨(P.eval (n:ℤ)).toNat,?_⟩
          apply Int.ofNat_inj.mp
          push_cast
          rw [hCast,Int.toNat_of_nonneg hp0]
          ring
        rw [←hCast]
        exact hFloor _ ((by unfold M; omega : K₁≤M).trans (hB.trans hXlo)) _ (mem_filter.mp hn).2 hEven
      have h₄ := hFourth _ ((by unfold M; omega : K₄≤M).trans (hB.trans hXlo))
      have h₂ := (hSecond _ ((by unfold M; omega : K₂≤M).trans (hB.trans hXlo))).2
      let e : ℕ ↪ ℤ := ⟨fun n => (n:ℤ),Nat.cast_injective⟩
      let A := (F j).map e
      have hA : A ⊆ Finset.Icc 1 (N:ℤ) := by
        intro a ha
        obtain ⟨n,hn,rfl⟩ := mem_map.mp ha
        have hh := Finset.mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
        change (n:ℤ) ∈ Finset.Icc 1 (N:ℤ)
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show 1≤n by omega),by exact_mod_cast hh.2⟩
      have h₈ : (∫ t : Circle, ‖polynomialPacket P (F j) t‖^8 ∂μ) ≤
          D₈*(N:ℝ)^(1+δ)*((F j).card:ℝ)^4 := by
        simpa only [A,sum_map,card_map,e,Function.Embedding.coeFn_mk,polynomialPacket] using
          hE₈ N hN₁ A hA (-2) (by decide)
      have hMix := count_with_window_moments P (F j) (X j) c hBad hMajorCoef
      have hB4 : 0 ≤ ∫ t in (major (X j))ᶜ, ‖primeWave (X j) t‖^4 ∂μ := integral_nonneg (fun _ => by positivity)
      have hB2 : 0 ≤ ∫ t : Circle, ‖primeWave (X j) t‖^2 ∂μ := integral_nonneg (fun _ => by positivity)
      have hB8 : 0 ≤ ∫ t : Circle, ‖polynomialPacket P (F j) t‖^8 ∂μ := integral_nonneg (fun _ => by positivity)
      have hJoined := hMix.trans (mul_le_mul
        (mul_le_mul (Real.rpow_le_rpow hB4 h₄ (by norm_num : (0:ℝ)≤1/8))
          (Real.rpow_le_rpow hB2 h₂ (by norm_num : (0:ℝ)≤3/4)) (by positivity) (by positivity))
        (Real.rpow_le_rpow hB8 h₈ (by norm_num : (0:ℝ)≤1/8)) (by positivity) (by positivity))
      exact quartic_count_from_moments hXpos
        (by exact_mod_cast hN₁) (by unfold b; positivity) hXR hc (by norm_num)
        hD₄.le hD₈.le (Nat.cast_nonneg _) hδ.le (by unfold δ; linarith) hJoined
    have hCount : E.card ≤ ∑ j ∈ range J, (F j).card :=
      (Finset.card_le_card hCover).trans (card_biUnion_le)
    change (↑E.card:ℝ) ≤ _
    calc
      _ ≤ ∑ j ∈ range J, ((F j).card:ℝ) := by exact_mod_cast hCount
      _ ≤ ∑ _j ∈ range J, A₀*(N:ℝ)^(3/4+ε) := sum_le_sum hPer
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]

  have hMaj : MajorFloor := by
    rcases hMajor with ⟨c, hc, X₀, hFloor⟩
    exact ⟨c, hc, X₀, fun X hX m hm he => hFloor X hX m hm he⟩
  have hMin : MinorHigh := by
    intro δ hδ
    rcases hMinor δ hδ with ⟨D, hD, X₀, hMoment⟩
    exact ⟨D, hD, X₀, fun X hX => hMoment X hX⟩
  have hEight : Eighth := by
    intro P hP δ hδ
    rcases hEighth P hP δ hδ with ⟨D, hD, hMoment⟩
    exact ⟨D, hD, fun N hN A hA k hk => hMoment N hN A hA k hk⟩
  intro P hP hLead ε hε hεupper
  exact frozen_from_index_blocks (conditional_upper_half hMaj hMin hEight) P hP hLead ε hε
