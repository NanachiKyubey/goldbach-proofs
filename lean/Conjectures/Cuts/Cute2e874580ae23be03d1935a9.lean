import Mathlib

-- child 1 zh: 单位区间去掉模数不超过 105 的大弧之后，指数和模长平方不超过 n 的那一片，积分实部不低于负十分之九倍的 n。
-- child 1 en: On the part of the complement of the arcs of modulus at most 105 where the squared norm of the exponential sum is at most n, the real part of the integral is at least minus nine tenths of n.
-- child 2 zh: 同一余集的其余部分，即指数和模长平方超过 n 的那一片，积分实部同样不低于负十分之九倍的 n。
-- child 2 en: On the rest of the same complement, where that squared norm exceeds n, the real part of the integral is again at least minus nine tenths of n.
-- 两片不交且并为全集，故实部可加，负十分之九加负十分之九还原成冻结的负五分之九。

theorem Conjectures.Cuts.Cute2e874580ae23be03d1935a9
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → -(9 / 10 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4) ∩ {x10 : ℝ | ‖x2 x4 x10‖ ^ (2 : ℕ) ≤ (x4 : ℝ)}, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re)
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → -(9 / 10 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4) \ {x10 : ℝ | ‖x2 x4 x10‖ ^ (2 : ℕ) ≤ (x4 : ℝ)}, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re) := by
  intro x1 x2 x3 n hn1 hn2 hn3 hn4
  change -(9 / 5 : ℝ) * (n : ℝ) ≤
    (∫ t in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n, x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t)).re
  have hx2 : Continuous (fun t : ℝ => x2 n t) := by
    simp only [x2, x1]
    fun_prop
  have hF : Continuous (fun t : ℝ => x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t)) := by
    simp only [x2, x1]
    fun_prop
  have hB : MeasurableSet {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)} := by
    have hc : Continuous (fun t : ℝ => ‖x2 n t‖ ^ (2 : ℕ)) := hx2.norm.pow 2
    exact (isClosed_le hc continuous_const).measurableSet
  have harc : MeasurableSet (x3 n) := by
    have hEq : x3 n = ⋃ (q : ℕ) (a : ℕ) (z : ℤ),
        {t : ℝ | (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ Nat.Coprime a q ∧
          |t - ((a : ℝ) / (q : ℝ) + (z : ℝ))| ≤ (105 : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [x3, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [hEq]
    refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a =>
      MeasurableSet.iUnion (fun z => ?_)))
    by_cases hP : ((1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ Nat.Coprime a q)
    · have hpiece : {t : ℝ | (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ Nat.Coprime a q ∧
          |t - ((a : ℝ) / (q : ℝ) + (z : ℝ))| ≤ (105 : ℝ) / ((q : ℝ) * (n : ℝ))}
          = Set.Icc (((a : ℝ) / (q : ℝ) + (z : ℝ)) - (105 : ℝ) / ((q : ℝ) * (n : ℝ)))
            (((a : ℝ) / (q : ℝ) + (z : ℝ)) + (105 : ℝ) / ((q : ℝ) * (n : ℝ))) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · intro h
          have h' := abs_le.mp h.2.2.2.2
          exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
        · intro h
          exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2,
            abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [hpiece]
      exact measurableSet_Icc
    · have hpiece : {t : ℝ | (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ Nat.Coprime a q ∧
          |t - ((a : ℝ) / (q : ℝ) + (z : ℝ))| ≤ (105 : ℝ) / ((q : ℝ) * (n : ℝ))} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hA, hB, hC, hD, hE⟩
          exact hP ⟨hA, hB, hC, hD⟩
        · intro h
          exact h.elim
      rw [hpiece]
      exact MeasurableSet.empty
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t))
      (Set.Icc (0 : ℝ) (1 : ℝ)) MeasureTheory.volume := hF.integrableOn_Icc
  have hsplit : (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n)
      = ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) ∩ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)})
        ∪ ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)}) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) ∩ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)})
      ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)}) := by
    rw [Set.disjoint_left]
    intro t ht hu
    exact hu.2 ht.2
  have hmid : MeasurableSet ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)}) :=
    (measurableSet_Icc.diff harc).diff hB
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t))
      ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) ∩ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)}) MeasureTheory.volume :=
    hint.mono_set (fun t ht => ht.1.1)
  have hi2 : MeasureTheory.IntegrableOn (fun t : ℝ => x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t))
      ((Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)}) MeasureTheory.volume :=
    hint.mono_set (fun t ht => ht.1.1)
  have hadd : (∫ t in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) ∩ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)},
        x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t))
      + (∫ t in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)},
        x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t))
      = (∫ t in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n, x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t)) := by
    rw [← MeasureTheory.setIntegral_union hdisj hmid hi1 hi2, ← hsplit]
  rw [← hadd, Complex.add_re]
  have e1 : -(9 / 10 : ℝ) * (n : ℝ) ≤
      (∫ t in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) ∩ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)},
        x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t)).re := h₁ n hn1 hn2 hn3 hn4
  have e2 : -(9 / 10 : ℝ) * (n : ℝ) ≤
      (∫ t in (Set.Icc (0 : ℝ) (1 : ℝ) \ x3 n) \ {t : ℝ | ‖x2 n t‖ ^ (2 : ℕ) ≤ (n : ℝ)},
        x2 n t ^ (2 : ℕ) * x1 (-(n : ℝ) * t)).re := h₂ n hn1 hn2 hn3 hn4
  linarith [e1, e2]
