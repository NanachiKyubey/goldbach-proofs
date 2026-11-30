import Mathlib

open scoped BigOperators
open MeasureTheory Set

-- child 1 zh: 对任意正次数整系数多项式，冻结窄主弧的单位区间测度至多为十倍 M 的一次幂除以 M 的次数幂。
-- child 1 en: Bound the unit-interval measure of the frozen narrow major arcs by ten times M divided by M to the polynomial degree.
-- child 2 zh: 对三次或四次整系数多项式，仅在支撑大小的次数幂严格超过 M 的次数减一次幂时，证明冻结窄主弧的弱八阶矩估计。
-- child 2 en: Prove the frozen narrow-major-arc weak eighth-moment estimate in degrees three and four for supports above the geometric sparsity threshold.
theorem Conjectures.Cuts.Cut8da0489f907635836818db48
    (measure_bound : ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → ∀ (M : ℕ), 2 ≤ M →
  (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) 1)).real
    {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
      |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)| ≤ (M.sqrt : ℝ) / (M : ℝ)^P.natDegree}
    ≤ 10 * (M : ℝ) / (M : ℝ)^P.natDegree)
    (low : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree → x1.natDegree < (5 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (x6 : ℝ) ^ (x1.natDegree - 1) < (x8.card : ℝ) ^ x1.natDegree →                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  classical
  let unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
  
  letI : IsFiniteMeasure unitMeasure := by
    dsimp [unitMeasure]
    infer_instance
  
  let majorSet (L : ℤ) (Q : ℕ) (δ : ℝ) : Set ℝ :=
    {t | ∃ q : ℕ, 1≤q ∧ q≤Q ∧ ∃ a : ℤ, |(q:ℝ)*(L:ℝ)*t-a| ≤ δ}
  
  let polynomialMajor (P : Polynomial ℤ) (M : ℕ) : Set ℝ :=
    majorSet P.leadingCoeff M.sqrt ((M.sqrt:ℝ)/(M:ℝ)^P.natDegree)
  
  
  let MeasureBound : Prop :=
  ∀ (P : Polynomial ℤ), 1 ≤ P.natDegree → ∀ (M : ℕ), 2 ≤ M →
    (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) 1)).real
      {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
        |(q : ℝ) * (P.leadingCoeff : ℝ) * t - (a : ℝ)| ≤ (M.sqrt : ℝ) / (M : ℝ)^P.natDegree}
      ≤ 10 * (M : ℝ) / (M : ℝ)^P.natDegree
  
  let polynomialSum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
    ∑ n ∈ A, Complex.exp (2*(Real.pi:ℂ)*Complex.I*((P.eval (n:ℤ):ℤ):ℂ)*(t:ℂ))
  
  have polynomialSum_norm_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
      ‖polynomialSum P A t‖ ≤ A.card := by
    calc
      _ ≤ ∑ n ∈ A, ‖Complex.exp (2*(Real.pi:ℂ)*Complex.I*((P.eval (n:ℤ):ℤ):ℂ)*(t:ℂ))‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_exp]
  
  have major_weak_eight_basic (measure_bound : MeasureBound) (P : Polynomial ℤ) (hP : 1≤P.natDegree)
      (M : ℕ) (hM : 2≤M) (A : Finset ℕ) (lam : ℝ) (hlam : 0≤lam) :
      lam^8*unitMeasure.real ({t | lam≤‖polynomialSum P A t‖} ∩ polynomialMajor P M) ≤
        (10*(M:ℝ)/(M:ℝ)^P.natDegree)*(A.card:ℝ)^8 := by
    by_cases hlarge : (A.card:ℝ)<lam
    · have he : {t | lam≤‖polynomialSum P A t‖} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hb := polynomialSum_norm_le P A t
        exact (not_le_of_gt hlarge) (ht.trans hb)
      rw [he,empty_inter]
      simp only [measureReal_empty,mul_zero]
      positivity
    · have hsmall : lam≤(A.card:ℝ) := le_of_not_gt hlarge
      have hp := pow_le_pow_left₀ hlam hsmall 8
      have hm := measureReal_mono (μ := unitMeasure)
        (show {t | lam≤‖polynomialSum P A t‖} ∩ polynomialMajor P M ⊆ polynomialMajor P M from inter_subset_right)
        (measure_ne_top _ _)
      have hb := measure_bound P hP M hM
      calc
        _ ≤ (A.card:ℝ)^8*(10*(M:ℝ)/(M:ℝ)^P.natDegree) :=
          mul_le_mul hp (hm.trans hb) (measureReal_nonneg) (by positivity)
        _ = _ := by ring
  
  have major_weak_eight_high_degree (measure_bound : MeasureBound) (P : Polynomial ℤ) (hP : 5≤P.natDegree)
      (M : ℕ) (hM : 2≤M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
      (lam : ℝ) (hlam : 0≤lam) :
      lam^8*unitMeasure.real ({t | lam≤‖polynomialSum P A t‖} ∩ polynomialMajor P M) ≤
        10*(A.card:ℝ)^4 := by
    have hb := major_weak_eight_basic measure_bound P (by omega) M hM A lam hlam
    have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hm1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
    have hcardN : A.card≤M := by
      have hc := Finset.card_le_card hA
      simpa [Nat.card_Icc] using hc
    have hcard : (A.card:ℝ)≤M := by exact_mod_cast hcardN
    have hp := pow_le_pow_left₀ (show (0:ℝ)≤A.card by positivity) hcard 4
    have hprod : (M:ℝ)*(A.card:ℝ)^4 ≤ (M:ℝ)^P.natDegree := by
      calc
        _ ≤ (M:ℝ)*(M:ℝ)^4 := mul_le_mul_of_nonneg_left hp hm.le
        _ = (M:ℝ)^5 := by ring
        _ ≤ _ := pow_le_pow_right₀ hm1 hP
    have hr : 10*(M:ℝ)*(A.card:ℝ)^4/(M:ℝ)^P.natDegree ≤ 10 := by
      apply (div_le_iff₀ (pow_pos hm _)).mpr
      nlinarith only [hprod]
    calc
      _ ≤ (10*(M:ℝ)/(M:ℝ)^P.natDegree)*(A.card:ℝ)^8 := hb
      _ = (10*(M:ℝ)*(A.card:ℝ)^4/(M:ℝ)^P.natDegree)*(A.card:ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  
  
  have major_weak_eight_sparse (measure_bound : MeasureBound)
      (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (hlo : P.natDegree < 5)
      (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ)
      (hsmall : (A.card : ℝ)^P.natDegree ≤ (M : ℝ)^(P.natDegree-1))
      (lam : ℝ) (hlam : 0 ≤ lam) :
      lam^8*unitMeasure.real ({t | lam ≤ ‖polynomialSum P A t‖} ∩ polynomialMajor P M) ≤
        10*(A.card : ℝ)^(if P.natDegree=3 then 5 else 4) := by
    have hb := major_weak_eight_basic measure_bound P (by omega) M hM A lam hlam
    have hm : (0 : ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hd : P.natDegree-1+1=P.natDegree := by omega
    have hprod : (M : ℝ)*(A.card : ℝ)^P.natDegree ≤ (M : ℝ)^P.natDegree := by
      calc
        _ ≤ (M : ℝ)*(M : ℝ)^(P.natDegree-1) := mul_le_mul_of_nonneg_left hsmall hm.le
        _ = _ := by rw [mul_comm, ← pow_succ, hd]
    have hr : 10*(M : ℝ)*(A.card : ℝ)^P.natDegree/(M : ℝ)^P.natDegree ≤ 10 := by
      apply (div_le_iff₀ (pow_pos hm _)).mpr
      nlinarith only [hprod]
    have hex : P.natDegree+(if P.natDegree=3 then 5 else 4)=8 := by
      split_ifs <;> omega
    have hz : (A.card : ℝ)^8 = (A.card : ℝ)^P.natDegree * (A.card : ℝ)^(if P.natDegree=3 then 5 else 4) := by
      rw [← pow_add, hex]
    calc
      _ ≤ (10*(M : ℝ)/(M : ℝ)^P.natDegree)*(A.card : ℝ)^8 := hb
      _ = (10*(M : ℝ)*(A.card : ℝ)^P.natDegree/(M : ℝ)^P.natDegree)*(A.card : ℝ)^(if P.natDegree=3 then 5 else 4) := by rw [hz]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

  intro P hP ε hε
  by_cases hlo : P.natDegree < 5
  · obtain ⟨C,hC,hbound⟩ := low P hP hlo ε hε
    refine ⟨C+10,by linarith,?_⟩
    intro M hM A hA
    dsimp only
    intro j
    change ((2:ℝ)^j)^8*unitMeasure.real
      ({t | (2:ℝ)^j≤‖polynomialSum P A t‖} ∩ polynomialMajor P M) ≤
        (C+10)*(M:ℝ)^ε*(A.card:ℝ)^(if P.natDegree=3 then 5 else 4)
    by_cases hdense : (M : ℝ)^(P.natDegree-1)<(A.card : ℝ)^P.natDegree
    · have hb := hbound M hM A hA hdense j
      calc
        _ ≤ C*(M:ℝ)^ε*(A.card:ℝ)^(if P.natDegree=3 then 5 else 4) := hb
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : C≤C+10) (by positivity)) (by positivity)
    · have hb := major_weak_eight_sparse measure_bound P hP hlo M hM A
        (le_of_not_gt hdense) ((2:ℝ)^j) (by positivity)
      have hm : 1≤(M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
      have hc : (10 : ℝ) ≤ (C+10)*(M:ℝ)^ε := by
        calc
          _ ≤ C+10 := by linarith
          _ = (C+10)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm (by linarith)
      exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hP5 : 5 ≤ P.natDegree := by omega
  refine ⟨10,by norm_num,?_⟩
  intro M hM A hA
  dsimp only
  intro j
  change ((2:ℝ)^j)^8*unitMeasure.real
    ({t | (2:ℝ)^j≤‖polynomialSum P A t‖} ∩ polynomialMajor P M) ≤
      10*(M:ℝ)^ε*(A.card:ℝ)^(if P.natDegree=3 then 5 else 4)
  rw [if_neg (by omega : P.natDegree ≠ 3)]
  have hb := major_weak_eight_high_degree measure_bound P hP5 M hM A hA ((2:ℝ)^j) (by positivity)
  have hm : 1≤(M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
  have hs := mul_le_mul_of_nonneg_right hm (show (0:ℝ)≤10*(A.card:ℝ)^4 by positivity)
  nlinarith only [hb,hs]
