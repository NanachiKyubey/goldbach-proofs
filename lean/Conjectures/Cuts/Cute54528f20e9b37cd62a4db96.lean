import Mathlib

open MeasureTheory

-- child 1 zh: 混合 Hölder 八次方不等式。仅无限制因子的四阶矩限于次弧，两个二阶矩和测试和的八阶矩取全区间。
-- child 1 en: Mixed eighth-power Hölder bound with a local fourth moment and global second and eighth moments.
-- child 2 zh: 一致选取删减集、主弧及素数权，使保留指标的主弧系数有单位下界，并以原指数控制互补弧及全区间的混合矩预算。
-- child 2 en: Uniform prime weights, major-arc coefficient floors, and a complementary mixed-moment budget with the original exponent.

theorem Conjectures.Cuts.Cute54528f20e9b37cd62a4db96
    (holder : ∀ (s : Set ℝ) (S R K : ℝ → ℂ), s ⊆ Set.Icc 0 1 →
      Continuous S → Continuous R → Continuous K →
      ‖∫ t in s, S t * R t * K t‖^8 ≤ (∫ t in s, ‖S t‖^4) *
        (∫ t in Set.Icc (0:ℝ) 1, ‖S t‖^2)^2 * (∫ t in Set.Icc (0:ℝ) 1, ‖R t‖^2)^4 *
        (∫ t in Set.Icc (0:ℝ) 1, ‖K t‖^8))
    (analytic : ∀ (P : Polynomial ℤ) (k : ℕ) (η : ℝ),
      P.natDegree = 4 ∧ 0 < P.leadingCoeff ∧ 0 < η →
      ∃ (C D : ℝ) (N : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ ∀ (M X d a b : ℕ),
      N ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ 16*(2*P.leadingCoeff.natAbs+1)*M^4 ∧
      2 ≤ d ∧ (d:ℝ) ≤ (1+Real.log M)^k ∧ a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d →
      let I := Set.Icc (0:ℝ) 1
      let Q := (Finset.range (X+1)).filter Nat.Prime
      let e := fun (j : ℤ) (t : ℝ) => Complex.exp ((j:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))
      ∃ (E : Finset ℕ) (H : Set ℝ) (w : ℕ → ℂ),
      let series := fun (U : Finset ℕ) (t : ℝ) => ∑ q ∈ U, w q * e q t
      let S := series Q
      let R := series (Q.filter fun p => p % d = a)
      let mom := fun (A : Set ℝ) (F : ℝ → ℂ) (j : ℕ) => ∫ t in A, ‖F t‖^j
      (E.card:ℝ) ≤ C*(M:ℝ)^(1/2+η/4:ℝ) ∧ MeasurableSet H ∧ H ⊆ I ∧
      mom (I \ H) S 4 * (mom I S 2)^2 * (mom I R 2)^4 ≤ D*(M:ℝ)^(2+η) ∧
      ∀ n ∈ Finset.Ico M (2*M), n ∉ E →
      let m := 2*P.eval (n:ℤ)
      (X:ℤ) < 2*m ∧ m ≤ X ∧ (d:ℤ) ∣ m-a-b →
      1 ≤ (∫ t in H, S t * R t * e (-m) t).re) : (∀ (x1 : Polynomial ℤ) (x2 : ℕ) (x3 : ℝ),   x1.natDegree = (4 : ℕ) ∧ (0 : ℤ) < x1.leadingCoeff ∧ (0 : ℝ) < x3 →     ∃ (x5 : ℝ) (x6 : ℝ) (x7 : ℕ),       (1 : ℝ) ≤ x5 ∧         (1 : ℝ) ≤ x6 ∧           ∀ (x8 x9 x10 x11 x12 : ℕ),             x7 ≤ x8 ∧ (2 : ℕ) ≤ x8 ∧ x8 ^ (4 : ℕ) ≤ x9 ∧ x9 ≤ (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ)) * x8 ^ (4 : ℕ) ∧ (2 : ℕ) ≤ x10 ∧ ↑x10 ≤ ((1 : ℝ) + Real.log ↑x8) ^ x2 ∧ x11 < x10 ∧ x12 < x10 ∧ x11.Coprime x10 ∧ x12.Coprime x10 →               have x14 : ℝ := ↑x8 ^ ((1 / 2 : ℝ) + x3 / (4 : ℝ));               ∃ (x15 : Finset ℕ),                 ↑x15.card ≤ x5 * x14 ∧                   ∀ x16 ⊆ Finset.Ico x8 ((2 : ℕ) * x8),                     Disjoint x16 x15 →                       x14 < ↑x16.card →                         (∀ x20 ∈ x16,                             have x22 : ℤ := (2 : ℤ) * Polynomial.eval (↑x20) x1;                             ↑x9 < (2 : ℤ) * x22 ∧ x22 ≤ ↑x9 ∧ ↑x10 ∣ x22 - ↑x11 - ↑x12 ∧ ¬∃ (x23 : ℕ) (x24 : ℕ), Nat.Prime x23 ∧ Nat.Prime x24 ∧ ↑x23 + ↑x24 = x22 ∧ x23 % x10 = x11) →                           ↑x16.card ^ (8 : ℕ) ≤ x6 * ↑x8 ^ ((2 : ℝ) + x3) * ∫ (x21 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x22 ∈ x16, Complex.exp (↑(-((2 : ℤ) * Polynomial.eval (↑x22) x1)) * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x21)‖ ^ (8 : ℕ)) := by
  classical
  let e (j : ℤ) (t : ℝ) := Complex.exp ((j:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))
  have orthogonality (T U B : Finset ℕ) (w v : ℕ → ℂ) (f : ℕ → ℤ)
      (miss : ∀ n ∈ B, ∀ p ∈ T, ∀ q ∈ U, (q : ℤ) + (p : ℤ) + f n ≠ 0) :
      (∫ t in Set.Icc (0 : ℝ) 1,
        (∑ q ∈ U, v q * e (q : ℤ) t) * (∑ p ∈ T, w p * e (p : ℤ) t) *
        (∑ n ∈ B, e (f n) t)) = 0 := by
    have mode_mul (k l : ℤ) (t : ℝ) : e k t * e l t = e (k + l) t := by
      dsimp [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have mean_zero (k : ℤ) (hk : k ≠ 0) : (∫ t in (0 : ℝ)..1, e k t) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      dsimp [e]
      rw [integral_exp_mul_complex
        (mul_ne_zero hk' (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))]
      simp [Complex.exp_int_mul_two_pi_mul_I]
    let S (t : ℝ) := ∑ q ∈ U, v q * e q t
    let R (t : ℝ) := ∑ p ∈ T, w p * e p t
    have contE (k : ℤ) : Continuous (e k) := by dsimp [e]; fun_prop
    have contS : Continuous S :=
      continuous_finsetSum _ fun q _ => continuous_const.mul (contE _)
    have contR : Continuous R :=
      continuous_finsetSum _ fun p _ => continuous_const.mul (contE _)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in (0 : ℝ)..1, S t * R t * (∑ n ∈ B, e (f n) t)) = 0
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (s := B) (f := fun n t => S t * R t * e (f n) t) (fun n _ =>
      ((contS.mul contR).mul (contE (f n))).intervalIntegrable ..)]
    apply Finset.sum_eq_zero
    intro n hn
    let term (q p : ℕ) (t : ℝ) := (v q * w p) * e ((q : ℤ) + (p : ℤ) + f n) t
    have hterm (q p : ℕ) : Continuous (term q p) :=
      continuous_const.mul (contE _)
    have factor (q p : ℕ) (t : ℝ) :
        (v q * e q t) * (w p * e p t) * e (f n) t = term q p t := by
      dsimp only [term]
      rw [← mode_mul, ← mode_mul]
      ring
    have expand (t : ℝ) : S t * R t * e (f n) t =
        ∑ q ∈ U, ∑ p ∈ T, term q p t := by
      dsimp only [S, R]
      simp only [Finset.sum_mul, Finset.mul_sum, factor]
      exact Finset.sum_comm
    simp_rw [expand]
    rw [intervalIntegral.integral_finsetSum (s := U) (f := fun q t => ∑ p ∈ T, term q p t) (fun q _ =>
      (continuous_finsetSum _ fun p _ => hterm q p).intervalIntegrable ..)]
    apply Finset.sum_eq_zero
    intro q hq
    rw [intervalIntegral.integral_finsetSum (s := T) (f := fun p => term q p) (fun p _ =>
      (hterm q p).intervalIntegrable ..)]
    apply Finset.sum_eq_zero
    intro p hp
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, mean_zero _ (miss n hn p hp q hq), mul_zero]
  have majorToMinor (B : Finset ℕ) (H : Set ℝ) (hH : MeasurableSet H)
      (hHI : H ⊆ Set.Icc 0 1) (S R : ℝ → ℂ) (K : ℕ → ℝ → ℂ)
      (cs : Continuous S) (cr : Continuous R) (ck : ∀ n, Continuous (K n))
      (zero : (∫ t in Set.Icc (0 : ℝ) 1, S t * R t * (∑ n ∈ B, K n t)) = 0)
      (floor : ∀ n ∈ B, 1 ≤ (∫ t in H, S t * R t * K n t).re) :
      (B.card : ℝ) ≤ ‖∫ t in Set.Icc (0 : ℝ) 1 \ H, S t * R t * (∑ n ∈ B, K n t)‖ := by
    let F (t : ℝ) := S t * R t * (∑ n ∈ B, K n t)
    have cF : Continuous F := (cs.mul cr).mul (continuous_finsetSum _ fun n _ => ck n)
    change (∫ t in Set.Icc (0 : ℝ) 1, F t) = 0 at zero
    change _ ≤ ‖∫ t in Set.Icc (0 : ℝ) 1 \ H, F t‖
    rw [setIntegral_sdiff hH (cF.continuousOn.integrableOn_compact isCompact_Icc) hHI,
      zero, zero_sub, norm_neg]
    have sum_eq : (∫ t in H, F t) = ∑ n ∈ B, ∫ t in H, S t * R t * K n t := by
      simp only [F, Finset.mul_sum]
      exact integral_finsetSum B fun n _ =>
        (((cs.mul cr).mul (ck n)).continuousOn.integrableOn_compact isCompact_Icc).mono_set hHI
    rw [sum_eq]
    calc
      _ = ∑ _n ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ B, (∫ t in H, S t * R t * K n t).re := Finset.sum_le_sum floor
      _ = (∑ n ∈ B, ∫ t in H, S t * R t * K n t).re := (Complex.re_sum ..).symm
      _ ≤ _ := Complex.re_le_norm _
  intro P k η hp
  obtain ⟨C,D,N,hC,hD,h⟩ := analytic P k η hp
  refine ⟨C,D,N,hC,hD,?_⟩
  intro M X d a b hpar
  obtain ⟨E,H,w,cap,hH,sub,budget,floor⟩ := h M X d a b hpar
  refine ⟨E,cap,?_⟩
  intro B hB hdisj _ bad
  let Q := (Finset.range (X+1)).filter Nat.Prime
  let T := Q.filter fun p => p % d = a
  let f (n : ℕ) := -(2 * P.eval (n:ℤ))
  let S (t : ℝ) := ∑ q ∈ Q, w q * e q t
  let R (t : ℝ) := ∑ p ∈ T, w p * e p t
  let K (t : ℝ) := ∑ n ∈ B, e (f n) t
  have ce (j : ℤ) : Continuous (e j) := by dsimp [e]; fun_prop
  have cs : Continuous S := continuous_finsetSum _ fun _ _ => continuous_const.mul (ce _)
  have cr : Continuous R := continuous_finsetSum _ fun _ _ => continuous_const.mul (ce _)
  have ck : Continuous K := continuous_finsetSum _ fun _ _ => ce _
  have zero := orthogonality T Q B w w f (by
    intro n hn p hpT q hqQ hz
    obtain ⟨hpQ,hpa⟩ := Finset.mem_filter.mp hpT
    apply (bad n hn).2.2.2
    refine ⟨p,q,(Finset.mem_filter.mp hpQ).2,(Finset.mem_filter.mp hqQ).2,?_,hpa⟩
    dsimp only [f] at hz
    omega)
  have lower := majorToMinor B H hH sub S R (fun n => e (f n)) cs cr (fun _ => ce _) zero (by
    intro n hn
    obtain ⟨h₁,h₂,h₃,_⟩ := bad n hn
    exact floor n (hB hn) (Finset.disjoint_left.mp hdisj hn) ⟨h₁,h₂,h₃⟩)
  have bound := holder (Set.Icc 0 1 \ H) S R K Set.sdiff_subset cs cr ck
  have pos : 0 ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖K t‖^8 :=
    integral_nonneg (fun t => pow_nonneg (norm_nonneg _) _)
  exact ((pow_le_pow_left₀ (Nat.cast_nonneg B.card) lower 8).trans bound).trans
    (mul_le_mul_of_nonneg_right budget pos)
