import Mathlib

-- child 1 zh: 针对二进移位 2^b - 2^a 的素数加权指数和，在模数上限 Q(X) = log_2 X、半宽 Q(X)^2 / (q * X) 的主弧上，余弦相关积分对所有大于 1000000 的充分大 X 与双带指数一致满足下界 (1/2) * X。
-- child 1 en: On the logarithmic major arcs with modulus cutoff Q(X) = Nat.log 2 X and half-width Q(X)^2 / (q * X), the prime-weighted binary-shift cosine correlation integral satisfies the uniform lower bound (1/2) * X for all sufficiently large X > 1000000 and all separated-band exponents a, b.
-- child 2 zh: 在同一对数主弧的补集（次弧）上，素数加权二进移位余弦相关积分对所有大于 1000000 的充分大 X 与双带指数一致满足单侧下界 -(1/4) * X。
-- child 2 en: On the complementary minor arcs outside the same logarithmic major arcs, the prime-weighted binary-shift cosine correlation integral satisfies the uniform one-sided lower bound -(1/4) * X for all sufficiently large X > 1000000 and all separated-band exponents a, b.

theorem Conjectures.Cuts.Cutf05544caa9c2264a3063667b
    (h₁ :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let S := fun (X : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.Ico X (2 * X - 2 ^ (Nat.log 2 X / 2)),
          (w k : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)
      let Q := fun X : ℕ => Nat.log 2 X
      let M := fun X : ℕ =>
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q X : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ))}
      ∃ X₀ : ℕ, ∀ X ≥ max X₀ 3, 1000000 < X →
        ∀ a ∈ Finset.Icc 1 (Nat.log 2 X / 2 / 2),
        ∀ b ∈ Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2),
          (1 / 2 : ℝ) * (X : ℝ) ≤
            intervalIntegral
              ((M X).indicator
                (fun t => ‖S X t‖ ^ 2 * Real.cos (2 * Real.pi * ((2 ^ b - 2 ^ a : ℕ) : ℝ) * t)))
              (0 : ℝ) 1 MeasureTheory.volume)
    (h₂ :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let S := fun (X : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.Ico X (2 * X - 2 ^ (Nat.log 2 X / 2)),
          (w k : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)
      let Q := fun X : ℕ => Nat.log 2 X
      let M := fun X : ℕ =>
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q X : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ))}
      ∃ X₀ : ℕ, ∀ X ≥ max X₀ 3, 1000000 < X →
        ∀ a ∈ Finset.Icc 1 (Nat.log 2 X / 2 / 2),
        ∀ b ∈ Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2),
          -(1 / 4 : ℝ) * (X : ℝ) ≤
            intervalIntegral
              ((M X)ᶜ.indicator
                (fun t => ‖S X t‖ ^ 2 * Real.cos (2 * Real.pi * ((2 ^ b - 2 ^ a : ℕ) : ℝ) * t)))
              (0 : ℝ) 1 MeasureTheory.volume) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ Max.max x2 (3 : ℕ), (1000000 : ℕ) < x3 → ∀ x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x8 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x10 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x10 - (2 : ℕ) ^ x6) ∧ Nat.Prime (x10 - (2 : ℕ) ^ x8)}.card) := by
  dsimp only at h₁ h₂
  rcases h₁ with ⟨X₁, hmaj⟩
  rcases h₂ with ⟨X₂, hmin⟩
  refine ⟨(1 / 16 : ℝ), by norm_num, max X₁ X₂, ?_⟩
  intro X hX hXmil a ha b hb
  have hX1 : max X₁ 3 ≤ X := by omega
  have hX2 : max X₂ 3 ≤ X := by omega
  set L : ℕ := Nat.log 2 X / 2
  set h : ℕ := 2 ^ b - 2 ^ a
  set I : Finset ℕ := Finset.Ico X (2 * X - 2 ^ L)
  set w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  set S : ℝ → ℂ := fun t =>
    ∑ k ∈ I, (w k : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)
  set Q : ℕ := Nat.log 2 X
  set M : Set ℝ :=
    {t : ℝ | ∃ q r : ℕ, 1 ≤ q ∧ q ≤ Q ∧ r ≤ q ∧ Nat.Coprime r q ∧
      |t - (r : ℝ) / (q : ℝ)| ≤ (Q : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ))}
  set f : ℝ → ℝ := fun t => ‖S t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * t)
  have ha_mem := Finset.mem_Icc.mp ha
  have hb_mem := Finset.mem_Icc.mp hb
  have hab : a < b := by omega
  have hpow_le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab.le
  have h2L_le : 2 ^ L ≤ X := by
    have hL_le : L ≤ Nat.log 2 X := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by decide) hL_le).trans (Nat.pow_log_le_self 2 (by omega))
  have h2a_le : 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have hmeas : MeasurableSet M := by
    have heq : M = ⋃ (q : ℕ), ⋃ (r : ℕ),
        ⋃ (_ : 1 ≤ q ∧ q ≤ Q ∧ r ≤ q ∧ Nat.Coprime r q),
          {t : ℝ | |t - (r : ℝ) / (q : ℝ)| ≤ (Q : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ))} := by
      ext t
      simp only [M, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, r, hq1, hqQ, hrq, hcop, hdist⟩
        exact ⟨q, r, ⟨hq1, hqQ, hrq, hcop⟩, hdist⟩
      · rintro ⟨q, r, ⟨hq1, hqQ, hrq, hcop⟩, hdist⟩
        exact ⟨q, r, hq1, hqQ, hrq, hcop, hdist⟩
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  have hcont_S : Continuous S := by
    unfold S
    refine continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hcont_f : Continuous f := by
    unfold f
    exact (hcont_S.norm.pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_int : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) 1 :=
    hcont_f.intervalIntegrable 0 1
  have hf_on : MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf_int
  have hint₁ : IntervalIntegrable (M.indicator f) MeasureTheory.volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hf_on.indicator hmeas)
  have hint₂ : IntervalIntegrable (Mᶜ.indicator f) MeasureTheory.volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hf_on.indicator hmeas.compl)
  have hsplit :
      intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (M.indicator f) (0 : ℝ) 1 MeasureTheory.volume +
          intervalIntegral (Mᶜ.indicator f) (0 : ℝ) 1 MeasureTheory.volume := by
    rw [← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ M
    · simp [Set.indicator, ht, f]
    · simp [Set.indicator, ht, f]
  have hmaj_bound :
      (1 / 2 : ℝ) * (X : ℝ) ≤ intervalIntegral (M.indicator f) (0 : ℝ) 1 MeasureTheory.volume :=
    hmaj X hX1 hXmil a ha b hb
  have hmin_bound :
      -(1 / 4 : ℝ) * (X : ℝ) ≤ intervalIntegral (Mᶜ.indicator f) (0 : ℝ) 1 MeasureTheory.volume :=
    hmin X hX2 hXmil a ha b hb
  have hlow : (1 / 4 : ℝ) * (X : ℝ) ≤ intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume := by
    linarith
  have hcos_int : ∀ n : ℤ,
      intervalIntegral (fun t : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
        if n = 0 then (1 : ℝ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · simp only [hn, ↓reduceIte]
      set c : ℝ := 2 * Real.pi * (n : ℝ)
      have hc : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => Real.sin (c * u) / c) (Real.cos (c * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => c * u) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have h2 : HasDerivAt (fun u : ℝ => Real.sin (c * u)) (Real.cos (c * t) * c) t :=
          (Real.hasDerivAt_sin (c * t)).comp t h1
        have h3 := h2.div_const c
        simpa [mul_div_cancel_right₀ _ hc] using h3
      have hci : IntervalIntegrable (fun t : ℝ => Real.cos (c * t)) MeasureTheory.volume (0 : ℝ) 1 :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
      have hsin1 : Real.sin c = 0 := by
        have harg : c = ((2 * n : ℤ) : ℝ) * Real.pi := by
          simp only [c, Int.cast_mul, Int.cast_ofNat]
          ring
        rw [harg]
        exact Real.sin_int_mul_pi (2 * n)
      simp [hsin1]
  have hnorm_expand : ∀ t : ℝ,
      ‖S t‖ ^ 2 =
        ∑ k₁ ∈ I, ∑ k₂ ∈ I,
          w k₁ * w k₂ * Real.cos (2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t) := by
    intro t
    have hnsq : ‖S t‖ ^ 2 = (S t * starRingEnd ℂ (S t)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnsq]
    unfold S
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          -(((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hprod :
        ((w k₁ : ℂ) * Complex.exp (((2 * Real.pi * (k₁ : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
          ((w k₂ : ℂ) * Complex.exp (-(((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
          ((w k₁ * w k₂ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have hexp :
          Complex.exp (((2 * Real.pi * (k₁ : ℝ) * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (((2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((w k₁ : ℂ) * Complex.exp (((2 * Real.pi * (k₁ : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
            ((w k₂ : ℂ) * Complex.exp (-(((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
            ((w k₁ : ℂ) * (w k₂ : ℂ)) *
              (Complex.exp (((2 * Real.pi * (k₁ : ℝ) * t : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(((2 * Real.pi * (k₂ : ℝ) * t : ℝ) : ℂ) * Complex.I))) := by ring
        _ = ((w k₁ * w k₂ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
            rw [hexp, ← Complex.ofReal_mul]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hf_expand : ∀ t : ℝ,
      f t = ∑ k₁ ∈ I, ∑ k₂ ∈ I,
        (w k₁ * w k₂ / 2) *
          (Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) : ℤ) : ℝ) * t) +
           Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) := by
    intro t
    unfold f
    rw [hnorm_expand t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have hcm : ∀ x y : ℝ, Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by
      intro x y
      linarith [Real.cos_add x y, Real.cos_sub x y]
    have harg1 :
        2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t + 2 * Real.pi * (h : ℝ) * t =
          2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) : ℤ) : ℝ) * t := by
      push_cast
      ring
    have harg2 :
        2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t - 2 * Real.pi * (h : ℝ) * t =
          2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) : ℤ) : ℝ) * t := by
      push_cast
      ring
    calc
      w k₁ * w k₂ * Real.cos (2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t) *
          Real.cos (2 * Real.pi * (h : ℝ) * t) =
          (w k₁ * w k₂) *
            (Real.cos (2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t) *
              Real.cos (2 * Real.pi * (h : ℝ) * t)) := by ring
      _ = (w k₁ * w k₂) *
            ((Real.cos (2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t + 2 * Real.pi * (h : ℝ) * t) +
              Real.cos (2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) * t - 2 * Real.pi * (h : ℝ) * t)) / 2) := by
          rw [hcm]
      _ = (w k₁ * w k₂ / 2) *
            (Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) : ℤ) : ℝ) * t) +
             Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) := by
          rw [harg1, harg2]
          ring
  have hint_eq :
      intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume =
        ∑ k₂ ∈ I, if k₂ + h ∈ I then w (k₂ + h) * w k₂ else 0 := by
    have hstep1 :
        intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume =
          ∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) *
              ((if (k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) = 0 then (1 : ℝ) else 0) +
               (if (k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0 then (1 : ℝ) else 0)) := by
      rw [intervalIntegral.integral_congr (fun t _ => hf_expand t)]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
          · rw [hcos_int, hcos_int]
          · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
          · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
        · intro k₂ _
          exact (continuous_const.mul
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      · intro k₁ _
        refine Continuous.intervalIntegrable ?_ 0 1
        refine continuous_finsetSum _ fun k₂ _ => ?_
        exact continuous_const.mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    rw [hstep1]
    have hsplit_sum :
        (∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) *
              ((if (k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) = 0 then (1 : ℝ) else 0) +
               (if (k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0 then (1 : ℝ) else 0))) =
          (∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) * (if (k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) = 0 then (1 : ℝ) else 0)) +
          (∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) * (if (k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0 then (1 : ℝ) else 0)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hsym :
        (∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) * (if (k₁ : ℤ) - (k₂ : ℤ) + (h : ℤ) = 0 then (1 : ℝ) else 0)) =
          (∑ k₁ ∈ I, ∑ k₂ ∈ I,
            (w k₁ * w k₂ / 2) * (if (k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0 then (1 : ℝ) else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      have hcond : ((k₂ : ℤ) - (k₁ : ℤ) + (h : ℤ) = 0) ↔ ((k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0) := by
        omega
      rw [mul_comm (w k₂) (w k₁), if_congr hcond rfl rfl]
    rw [hsym, ← two_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have hterm : ∀ k₁ ∈ I,
        2 * ((w k₁ * w k₂ / 2) * (if (k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0 then (1 : ℝ) else 0)) =
          if k₁ = k₂ + h then w k₁ * w k₂ else 0 := by
      intro k₁ _
      have hcond : ((k₁ : ℤ) - (k₂ : ℤ) - (h : ℤ) = 0) ↔ (k₁ = k₂ + h) := by omega
      rw [if_congr hcond rfl rfl]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_ite_eq']
  set F : Finset ℕ := I.filter (fun k₂ => k₂ + h ∈ I ∧ Nat.Prime (k₂ + h) ∧ Nat.Prime k₂)
  set P : Finset ℕ := {x10 ∈ Finset.Ico X (2 * X) | Nat.Prime (x10 - 2 ^ a) ∧ Nat.Prime (x10 - 2 ^ b)}
  have hsum_F :
      (∑ k₂ ∈ I, if k₂ + h ∈ I then w (k₂ + h) * w k₂ else 0) =
        ∑ k₂ ∈ F, w (k₂ + h) * w k₂ := by
    have hsub : F ⊆ I := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
      have hmem := (Finset.mem_filter.mp hk₂).2
      simp only [hmem.1, ↓reduceIte]
    · intro k₂ hk₂ hnotF
      by_cases hIn : k₂ + h ∈ I
      · simp only [hIn, ↓reduceIte]
        have hnotBoth : ¬(Nat.Prime (k₂ + h) ∧ Nat.Prime k₂) := by
          intro hp
          exact hnotF (Finset.mem_filter.mpr ⟨hk₂, hIn, hp.1, hp.2⟩)
        by_cases hp1 : Nat.Prime (k₂ + h)
        · have hp2 : ¬Nat.Prime k₂ := fun h2 => hnotBoth ⟨hp1, h2⟩
          simp [w, hp2]
        · simp [w, hp1]
      · simp only [hIn, ↓reduceIte]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
  have hlog_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2X : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    linarith
  have hterm_le : ∀ k₂ ∈ F, w (k₂ + h) * w k₂ ≤ 4 * Real.log (X : ℝ) ^ 2 := by
    intro k₂ hk₂
    obtain ⟨hk₂I, hkhI, hp1, hp2⟩ := Finset.mem_filter.mp hk₂
    have hk₂_lt : k₂ < 2 * X :=
      lt_of_lt_of_le (Finset.mem_Ico.mp hk₂I).2 (Nat.sub_le (2 * X) (2 ^ L))
    have hkh_lt : k₂ + h < 2 * X :=
      lt_of_lt_of_le (Finset.mem_Ico.mp hkhI).2 (Nat.sub_le (2 * X) (2 ^ L))
    have h1_nonneg : 0 ≤ Real.log ((k₂ + h : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp1.one_lt.le)
    have h2_nonneg : 0 ≤ Real.log (k₂ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp2.one_lt.le)
    have h1_le : Real.log ((k₂ + h : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
      (Real.log_le_log (by exact_mod_cast hp1.pos) (by exact_mod_cast hkh_lt.le)).trans hlog2X
    have h2_le : Real.log (k₂ : ℝ) ≤ 2 * Real.log (X : ℝ) :=
      (Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast hk₂_lt.le)).trans hlog2X
    have hw1 : w (k₂ + h) = Real.log ((k₂ + h : ℕ) : ℝ) := by simp [w, hp1]
    have hw2 : w k₂ = Real.log (k₂ : ℝ) := by simp [w, hp2]
    rw [hw1, hw2]
    nlinarith
  have hsum_ub :
      (∑ k₂ ∈ F, w (k₂ + h) * w k₂) ≤ (F.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
    calc
      (∑ k₂ ∈ F, w (k₂ + h) * w k₂) ≤ ∑ _k₂ ∈ F, (4 * Real.log (X : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by simp
  have hcard_le : F.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun k₂ : ℕ => k₂ + 2 ^ b)
    · intro k₂ hk₂
      obtain ⟨hk₂I, hkhI, hp1, hp2⟩ := Finset.mem_filter.mp hk₂
      have hk₂_lo : X ≤ k₂ := (Finset.mem_Ico.mp hk₂I).1
      have hkh_hi : k₂ + h < 2 * X - 2 ^ L := (Finset.mem_Ico.mp hkhI).2
      have hsub_a : k₂ + 2 ^ b - 2 ^ a = k₂ + h := by omega
      have hsub_b : k₂ + 2 ^ b - 2 ^ b = k₂ := by omega
      have hm_lo : X ≤ k₂ + 2 ^ b := hk₂_lo.trans (Nat.le_add_right k₂ (2 ^ b))
      have hm_lt : k₂ + 2 ^ b < 2 * X := by
        have h1 : k₂ + 2 ^ b = k₂ + h + 2 ^ a := by omega
        have h2 : k₂ + h + 2 ^ a < (2 * X - 2 ^ L) + 2 ^ L :=
          Nat.add_lt_add_of_lt_of_le hkh_hi h2a_le
        have h3 : (2 * X - 2 ^ L) + 2 ^ L = 2 * X := Nat.sub_add_cancel (by omega)
        omega
      change k₂ + 2 ^ b ∈ P
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hm_lo, hm_lt⟩, by rw [hsub_a]; exact hp1, by rw [hsub_b]; exact hp2⟩
    · intro k₂ _ k₂' _ heq
      dsimp only at heq
      omega
  have hcard_le_R : (F.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard_le
  have hchain : (1 / 4 : ℝ) * (X : ℝ) ≤ (P.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
    calc
      (1 / 4 : ℝ) * (X : ℝ) ≤ intervalIntegral f (0 : ℝ) 1 MeasureTheory.volume := hlow
      _ = ∑ k₂ ∈ F, w (k₂ + h) * w k₂ := by rw [hint_eq, hsum_F]
      _ ≤ (F.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := hsum_ub
      _ ≤ (P.card : ℝ) * (4 * Real.log (X : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right hcard_le_R (by positivity)
  have hlog_sq_pos : 0 < Real.log (X : ℝ) ^ 2 := sq_pos_of_pos hlog_pos
  rw [div_le_iff₀ hlog_sq_pos]
  linarith
