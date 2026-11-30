import Mathlib

-- Salmensuu (2022) inside-progression circle-method cut for L-goldbach-prescribed-residues-square-root-moduli.
-- Substantively distinct from Cut67dae2ab2e1994c58a99d18e (combinatorial max-pair and Markov reduction):
-- here we prove orthogonality, Bessel inequality, and AM-GM inside the arithmetic progression, separating
-- the provable uniform major-arc floor (accessible via Salmensuu Prop. 3.2 and dyadic Bombieri-Vinogradov)
-- from the isolated single-class minor-arc fourth-moment barrier where Type-II M < q and q-resonant modes live.
-- child 1 zh: 在几乎所有平方根尺度模数上，对任意互素剩余类对证明同余类内圆法主弧积分在非极小偶数坐标上具有一致线性下界。
-- child 1 en: For almost all square-root-scale moduli and all reduced residue pairs, establish a uniform linear lower floor for the inside-progression major-arc integral on non-tiny even shifts.
-- child 2 zh: 在几乎所有平方根尺度模数上，对每个既约剩余类证明同余类内素数指数和的次弧四阶矩为 o((N/q)^3)。
-- child 2 en: For almost all square-root-scale moduli and every reduced residue class, bound the minor-arc fourth moment of the inside-progression prime exponential sum by o((N/q)^3).

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cutf8320ec80690595c0525384a
    (hMaj :
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (q a M : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (M + 1),
          ((if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * t)
      let maj := fun (Q M : ℕ) =>
        {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
          |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}
      ∀ B : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ A : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
        ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ) * (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) →
        ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) ∧
        ∀ q ∈ Finset.Icc 3 R, q ∉ T →
          ∀ a b : ℕ, a < q → b < q → Nat.Coprime a q → Nat.Coprime b q →
            let M := N / q
            let Q := (Nat.log 2 (N + 2)) ^ C
            ∃ U : Finset ℕ, U ⊆ Finset.range (M + 1) ∧ (U.card : ℝ) ≤ δ * (M : ℝ) ∧
              ∀ m ∈ Finset.range (M + 1), m ∉ U → Even (q * m + a + b) → δ * (M : ℝ) ≤ (m : ℝ) →
                (1 / 4 : ℝ) * (m : ℝ) ≤
                  (intervalIntegral (fun t => (maj Q M).indicator
                    (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                    (0 : ℝ) 1 MeasureTheory.volume).re)
    (hMin :
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (q a M : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (M + 1),
          ((if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * t)
      let maj := fun (Q M : ℕ) =>
        {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
          |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}
      ∀ B : ℕ, ∃ C A : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
        ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ) * (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) →
        ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) ∧
        ∀ q ∈ Finset.Icc 3 R, q ∉ T → ∀ a : ℕ, a < q → Nat.Coprime a q →
          let M := N / q
          let Q := (Nat.log 2 (N + 2)) ^ C
          intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
            (0 : ℝ) 1 MeasureTheory.volume ≤ δ * (M : ℝ) ^ 3) :
    (let missed := fun q a b n : ℕ => Even n ∧ n % q = (a+b) % q ∧ ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p+r=n ∧ p % q=a ∧ r % q=b; ∀ B : ℕ, ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ)*(Real.log (N : ℝ))^A ≤ Real.sqrt (N : ℝ) → ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ)*(Real.log (N : ℝ))^B ≤ (R : ℝ) ∧ ∀ q ∈ Finset.Icc 3 R, q ∉ T → ∀ a b : ℕ, a < q → b < q → Nat.Coprime a q → Nat.Coprime b q → (((@Finset.filter ℕ (missed q a b) (Classical.decPred (missed q a b)) (Finset.Icc 2 N)).card : ℝ)*(q : ℝ)) ≤ ε*(N : ℝ)) := by
  classical
  let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let w : ℕ → ℕ → ℕ → ℝ := fun q a k =>
    if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0
  let S : ℕ → ℕ → ℕ → ℝ → ℂ := fun q a M t =>
    ∑ k ∈ Finset.range (M + 1), (w q a k : ℂ) * E ((k : ℝ) * t)
  let maj : ℕ → ℕ → Set ℝ := fun Q M =>
    {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
      |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}

  -- Finite-sum linearity for intervalIntegral (Complex and Real)
  have hSumIntC : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun t => ∑ i ∈ s, F i t) MeasureTheory.volume 0 1 := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hF
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have hpt : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
        funext t
        exact Finset.sum_insert ha
      rw [hpt]
      exact hFa.add hFs

  have hIntSumC : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1) →
      intervalIntegral (fun t => ∑ i ∈ s, F i t) (0 : ℝ) 1 MeasureTheory.volume =
      ∑ i ∈ s, intervalIntegral (F i) (0 : ℝ) 1 MeasureTheory.volume := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hF
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1 :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hpt : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
        funext t
        exact Finset.sum_insert ha
      rw [hpt, intervalIntegral.integral_add hFa (hSumIntC s F hFs), Finset.sum_insert ha, ih hFs]

  have hSumIntR : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun t => ∑ i ∈ s, F i t) MeasureTheory.volume 0 1 := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hF
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have hpt : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
        funext t
        exact Finset.sum_insert ha
      rw [hpt]
      exact hFa.add hFs

  have hIntSumR : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1) →
      intervalIntegral (fun t => ∑ i ∈ s, F i t) (0 : ℝ) 1 MeasureTheory.volume =
      ∑ i ∈ s, intervalIntegral (F i) (0 : ℝ) 1 MeasureTheory.volume := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hF
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume 0 1 :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hpt : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
        funext t
        exact Finset.sum_insert ha
      rw [hpt, intervalIntegral.integral_add hFa (hSumIntR s F hFs), Finset.sum_insert ha, ih hFs]

  have hReInt : ∀ (F : ℝ → ℂ), IntervalIntegrable F MeasureTheory.volume 0 1 →
      IntervalIntegrable (fun t => (F t).re) MeasureTheory.volume 0 1 := by
    intro F hF
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hF ⊢
    exact Complex.reCLM.integrable_comp hF

  -- Basic properties of E
  have hE_add : ∀ x y : ℝ, E (x + y) = E x * E y := by
    intro x y
    dsimp [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE_conj : ∀ x : ℝ, star (E x) = E (-x) := by
    intro x
    dsimp [E]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hE_int : ∀ z : ℤ,
      intervalIntegral (fun t => E ((z : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
        if z = 0 then (1 : ℂ) else 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [E]
    · simp only [hz, ↓reduceIte]
      let c : ℂ := ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I
      have hc : c ≠ 0 := by
        dsimp [c]
        refine mul_ne_zero ?_ Complex.I_ne_zero
        exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hz)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (E ((z : ℝ) * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
            (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
        have h3 := h2.div_const c
        rw [mul_div_cancel_right₀ _ hc] at h3
        convert h3 using 1
        dsimp [E, c]
        congr 1
        push_cast
        ring
      have hcont : Continuous (fun t : ℝ => E ((z : ℝ) * t)) := by
        dsimp [E]
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have hexp1 : Complex.exp (c * (1 : ℂ)) = 1 := by
        dsimp [c]
        have heq : ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I * 1 =
            (z : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [heq]
        exact Complex.exp_int_mul_two_pi_mul_I z
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, sub_self]

  -- Measurability and monotonicity of major arcs
  have hMeasMaj : ∀ Q M : ℕ, MeasurableSet (maj Q M) := by
    intro Q M
    have hset : maj Q M =
        ⋃ d : ℕ, ⋃ c : ℕ,
          {t : ℝ | 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d} ∩
          {t : ℝ | |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)} := by
      ext t
      simp only [maj, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨d, c, h1, h2, h3, h4, h5⟩
        exact ⟨d, c, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨d, c, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨d, c, h1, h2, h3, h4, h5⟩
    rw [hset]
    refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun c => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))

  have hMajMono : ∀ {Q₁ Q₂ M : ℕ}, Q₁ ≤ Q₂ → maj Q₁ M ⊆ maj Q₂ M := by
    intro Q₁ Q₂ M hQ t ht
    rcases ht with ⟨d, c, h1, h2, h3, h4, h5⟩
    exact ⟨d, c, h1, h2.trans hQ, h3, h4,
      h5.trans (div_le_div_of_nonneg_right (by exact_mod_cast hQ) (Nat.cast_nonneg M))⟩

  -- Orthogonality of inside-AP product integral
  have hOrtho : ∀ (q a b M m : ℕ),
      intervalIntegral (fun t => S q a M t * S q b M t * E (-(m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
      ∑ k₁ ∈ Finset.range (M + 1), ∑ k₂ ∈ Finset.range (M + 1),
        if k₁ + k₂ = m then ((w q a k₁ * w q b k₂ : ℝ) : ℂ) else 0 := by
    intro q a b M m
    have hexpand : (fun t : ℝ => S q a M t * S q b M t * E (-(m : ℝ) * t)) =
        fun t : ℝ => ∑ k₁ ∈ Finset.range (M + 1), ∑ k₂ ∈ Finset.range (M + 1),
          ((w q a k₁ * w q b k₂ : ℝ) : ℂ) * E ((((k₁ + k₂ : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      funext t
      dsimp [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      have harg : ((((k₁ + k₂ : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) =
          ((k₁ : ℝ) * t + (k₂ : ℝ) * t) + (-(m : ℝ) * t) := by
        push_cast
        ring
      rw [harg, hE_add, hE_add, Complex.ofReal_mul]
      ring
    rw [hexpand, hIntSumC]
    · refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [hIntSumC]
      · refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [intervalIntegral.integral_const_mul, hE_int]
        by_cases hkm : k₁ + k₂ = m
        · have hz : ((k₁ + k₂ : ℤ) - (m : ℤ)) = 0 := by omega
          simp [hkm, hz]
        · have hz : ((k₁ + k₂ : ℤ) - (m : ℤ)) ≠ 0 := by omega
          simp [hkm, hz]
      · intro k₂ _
        have hcont : Continuous (fun t : ℝ =>
            ((w q a k₁ * w q b k₂ : ℝ) : ℂ) * E ((((k₁ + k₂ : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
          dsimp [E]
          fun_prop
        exact hcont.intervalIntegrable 0 1
    · intro k₁ _
      have hcont : Continuous (fun t : ℝ => ∑ k₂ ∈ Finset.range (M + 1),
          ((w q a k₁ * w q b k₂ : ℝ) : ℂ) * E ((((k₁ + k₂ : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
        dsimp [E]
        fun_prop
      exact hcont.intervalIntegrable 0 1

  -- Bessel inequality on [0, 1] for continuous function multiplied by indicator of measurable set
  have hBessel : ∀ (A : Set ℝ) (f : ℝ → ℂ) (M : ℕ),
      MeasurableSet A → Continuous f →
      (∑ m ∈ Finset.range (M + 1),
        ‖intervalIntegral (fun t => A.indicator (fun u => f u * E (-(m : ℝ) * u)) t)
          (0 : ℝ) 1 MeasureTheory.volume‖ ^ 2) ≤
      intervalIntegral (fun t => A.indicator (fun u => ‖f u‖ ^ 2) t)
        (0 : ℝ) 1 MeasureTheory.volume := by
    intro A f M hA hf
    let g : ℝ → ℂ := A.indicator f
    let c : ℕ → ℂ := fun m =>
      intervalIntegral (fun t => g t * E (-(m : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume
    have hc_eq : ∀ m : ℕ,
        intervalIntegral (fun t => A.indicator (fun u => f u * E (-(m : ℝ) * u)) t)
          (0 : ℝ) 1 MeasureTheory.volume = c m := by
      intro m
      dsimp [c, g]
      congr 1
      funext t
      by_cases ht : t ∈ A <;> simp [ht]
    simp_rw [hc_eq]
    have hg_int : ∀ h : ℝ → ℂ, Continuous h →
        IntervalIntegrable (fun t => g t * h t) MeasureTheory.volume 0 1 := by
      intro h hh
      have h1 : IntervalIntegrable (fun t => f t * h t) MeasureTheory.volume 0 1 :=
        (hf.mul hh).intervalIntegrable 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
      have heq : (fun t => g t * h t) = A.indicator (fun t => f t * h t) := by
        funext t
        by_cases ht : t ∈ A <;> simp [g, ht]
      rw [heq]
      exact h1.indicator hA
    have hg2_int : IntervalIntegrable (fun t => ‖g t‖ ^ 2) MeasureTheory.volume 0 1 := by
      have h1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume 0 1 :=
        (hf.norm.pow 2).intervalIntegrable 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
      have heq : (fun t => ‖g t‖ ^ 2) = A.indicator (fun t => ‖f t‖ ^ 2) := by
        funext t
        by_cases ht : t ∈ A <;> simp [g, ht]
      rw [heq]
      exact h1.indicator hA
    let P : ℝ → ℂ := fun t => ∑ m ∈ Finset.range (M + 1), c m * E ((m : ℝ) * t)
    have hP_cont : Continuous P := by
      dsimp [P, E]
      fun_prop
    have hCross_int : IntervalIntegrable (fun t => (g t * star (P t)).re) MeasureTheory.volume 0 1 :=
      hReInt _ (hg_int (fun t => star (P t)) hP_cont.star)
    have hP2_int : IntervalIntegrable (fun t => ‖P t‖ ^ 2) MeasureTheory.volume 0 1 :=
      (hP_cont.norm.pow 2).intervalIntegrable 0 1
    have hSub_eq : ∀ t : ℝ, ‖g t - P t‖ ^ 2 = ‖g t‖ ^ 2 - 2 * (g t * star (P t)).re + ‖P t‖ ^ 2 := by
      intro t
      rw [Complex.sq_norm (g t - P t), Complex.sq_norm (g t), Complex.sq_norm (P t)]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hNonneg : 0 ≤ intervalIntegral (fun t => ‖g t - P t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hIntExpand :
        intervalIntegral (fun t => ‖g t - P t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => ‖g t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume -
        2 * intervalIntegral (fun t => (g t * star (P t)).re) (0 : ℝ) 1 MeasureTheory.volume +
        intervalIntegral (fun t => ‖P t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume := by
      simp_rw [hSub_eq]
      rw [intervalIntegral.integral_add (hg2_int.sub (hCross_int.const_mul 2)) hP2_int,
        intervalIntegral.integral_sub hg2_int (hCross_int.const_mul 2),
        intervalIntegral.integral_const_mul]
    have hCross_val :
        intervalIntegral (fun t => (g t * star (P t)).re) (0 : ℝ) 1 MeasureTheory.volume =
        ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2 := by
      have hpt : (fun t => (g t * star (P t)).re) =
          fun t => ∑ m ∈ Finset.range (M + 1), (star (c m) * (g t * E (-(m : ℝ) * t))).re := by
        funext t
        dsimp [P]
        rw [map_sum (starRingEnd ℂ), Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsm : (starRingEnd ℂ) (c m * E ((m : ℝ) * t)) = star (c m) * E (-(m : ℝ) * t) := by
          rw [map_mul]
          change star (c m) * star (E ((m : ℝ) * t)) = _
          rw [hE_conj]
          congr 2
          ring
        rw [hsm]
        congr 1
        simp only [Complex.star_def]
        ring
      rw [hpt, hIntSumR]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : IntervalIntegrable (fun t => star (c m) * (g t * E (-(m : ℝ) * t)))
            MeasureTheory.volume 0 1 :=
          (hg_int (fun t => E (-(m : ℝ) * t)) (by dsimp [E]; fun_prop)).const_mul (star (c m))
        change intervalIntegral (fun t => Complex.reCLM (star (c m) * (g t * E (-(m : ℝ) * t))))
            (0 : ℝ) 1 MeasureTheory.volume = ‖c m‖ ^ 2
        rw [Complex.reCLM.intervalIntegral_comp_comm h1, intervalIntegral.integral_const_mul]
        change (star (c m) * c m).re = ‖c m‖ ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      · intro m _
        exact hReInt _ ((hg_int (fun t => E (-(m : ℝ) * t)) (by dsimp [E]; fun_prop)).const_mul (star (c m)))
    have hP2_val :
        intervalIntegral (fun t => ‖P t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2 := by
      have hpt : (fun t => ‖P t‖ ^ 2) = fun t => Complex.reCLM (P t * star (P t)) := by
        funext t
        rw [Complex.sq_norm, Complex.normSq_apply]
        change _ = (P t * star (P t)).re
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hPmul_int : IntervalIntegrable (fun t => P t * star (P t)) MeasureTheory.volume 0 1 :=
        (hP_cont.mul hP_cont.star).intervalIntegrable 0 1
      rw [hpt, Complex.reCLM.intervalIntegral_comp_comm hPmul_int]
      have hexpP : (fun t => P t * star (P t)) =
          fun t => ∑ m₁ ∈ Finset.range (M + 1), ∑ m₂ ∈ Finset.range (M + 1),
            (c m₁ * star (c m₂)) * E ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t) := by
        funext t
        dsimp [P]
        rw [map_sum (starRingEnd ℂ), Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        have hsm : (starRingEnd ℂ) (c m₂ * E ((m₂ : ℝ) * t)) = star (c m₂) * E (-((m₂ : ℝ) * t)) := by
          rw [map_mul]
          change star (c m₂) * star (E ((m₂ : ℝ) * t)) = _
          rw [hE_conj]
        rw [hsm]
        have harg : ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t) = (m₁ : ℝ) * t + -((m₂ : ℝ) * t) := by
          push_cast
          ring
        rw [harg, hE_add]
        simp only [Complex.star_def]
        ring
      rw [hexpP, hIntSumC]
      · have hsum_eval :
            (∑ m₁ ∈ Finset.range (M + 1), intervalIntegral (fun t => ∑ m₂ ∈ Finset.range (M + 1),
              (c m₁ * star (c m₂)) * E ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t))
              (0 : ℝ) 1 MeasureTheory.volume) =
            ∑ m₁ ∈ Finset.range (M + 1), (c m₁ * star (c m₁)) := by
          refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
          rw [hIntSumC]
          · have hinner :
                (∑ m₂ ∈ Finset.range (M + 1), intervalIntegral (fun t =>
                  (c m₁ * star (c m₂)) * E ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t))
                  (0 : ℝ) 1 MeasureTheory.volume) =
                ∑ m₂ ∈ Finset.range (M + 1), if m₂ = m₁ then c m₁ * star (c m₂) else 0 := by
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              rw [intervalIntegral.integral_const_mul, hE_int]
              by_cases hmeq : m₂ = m₁
              · subst hmeq
                simp
              · have hne : ((m₁ : ℤ) - (m₂ : ℤ)) ≠ 0 := by omega
                simp [hmeq, hne]
            rw [hinner, Finset.sum_ite_eq' _ m₁]
            simp only [hm₁, ↓reduceIte]
          · intro m₂ _
            have hcont : Continuous (fun t : ℝ =>
                (c m₁ * star (c m₂)) * E ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t)) := by
              dsimp [E]
              fun_prop
            exact hcont.intervalIntegrable 0 1
        rw [hsum_eval]
        change (∑ m₁ ∈ Finset.range (M + 1), c m₁ * star (c m₁)).re = _
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      · intro m₁ _
        have hcont : Continuous (fun t : ℝ => ∑ m₂ ∈ Finset.range (M + 1),
            (c m₁ * star (c m₂)) * E ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * t)) := by
          dsimp [E]
          fun_prop
        exact hcont.intervalIntegrable 0 1
    have hg2_eq : (fun t => ‖g t‖ ^ 2) = fun t => A.indicator (fun u => ‖f u‖ ^ 2) t := by
      funext t
      by_cases ht : t ∈ A <;> simp [g, ht]
    rw [hIntExpand, hCross_val, hP2_val, hg2_eq] at hNonneg
    linarith only [hNonneg]

  -- Main proof combining hMaj and hMin
  intro missed B
  obtain ⟨C₀, hMajC⟩ := hMaj (B + 1)
  obtain ⟨C₂, A₂, hMinB⟩ := hMin (B + 1)
  let C : ℕ := max C₀ C₂
  obtain ⟨A₁, hMajB⟩ := hMajC C (le_max_left C₀ C₂)
  refine ⟨max A₁ A₂, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hMajB (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hMinB (ε ^ 3 / 1024) (by positivity)
  let N₃ : ℕ := Nat.ceil (64 / ε ^ 2) + 1
  refine ⟨max (max N₁ N₂) (max 16 N₃), ?_⟩
  intro N R hN hR hscale
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge_16 : 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_ge_N3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hv
    norm_num at hv
    linarith only [hv]
  have hlog16 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_16
    have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16
    linarith only [hlog2, hpow, hmono]
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog16]
  have hlog0 : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog16]
  have hscale1 : (R : ℝ) * (Real.log (N : ℝ)) ^ A₁ ≤ Real.sqrt (N : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog1 (le_max_left A₁ A₂)) (Nat.cast_nonneg R)) hscale
  have hscale2 : (R : ℝ) * (Real.log (N : ℝ)) ^ A₂ ≤ Real.sqrt (N : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog1 (le_max_right A₁ A₂)) (Nat.cast_nonneg R)) hscale
  obtain ⟨T₁, hT₁sub, hT₁card, hGoodMaj⟩ := hN₁ N R hN_ge_N1 hR hscale1
  obtain ⟨T₂, hT₂sub, hT₂card, hGoodMin⟩ := hN₂ N R hN_ge_N2 hR hscale2
  let T : Finset ℕ := T₁ ∪ T₂
  have hTsub : T ⊆ Finset.Icc 3 R := Finset.union_subset hT₁sub hT₂sub
  have hTcard : (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) := by
    have hcu : (T.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le T₁ T₂
    have hlogB_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ B := pow_nonneg hlog0 B
    have hsum : (T.card : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) ≤ 2 * (R : ℝ) := by
      calc
        (T.card : ℝ) * (Real.log (N : ℝ)) ^ (B + 1)
            ≤ ((T₁.card : ℝ) + (T₂.card : ℝ)) * (Real.log (N : ℝ)) ^ (B + 1) :=
          mul_le_mul_of_nonneg_right hcu (pow_nonneg hlog0 (B + 1))
        _ = (T₁.card : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) +
            (T₂.card : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) := by ring
        _ ≤ (R : ℝ) + (R : ℝ) := add_le_add hT₁card hT₂card
        _ = 2 * (R : ℝ) := by ring
    have hstep : 2 * ((T.card : ℝ) * (Real.log (N : ℝ)) ^ B) ≤ 2 * (R : ℝ) := by
      calc
        2 * ((T.card : ℝ) * (Real.log (N : ℝ)) ^ B)
            = ((T.card : ℝ) * (Real.log (N : ℝ)) ^ B) * 2 := by ring
        _ ≤ ((T.card : ℝ) * (Real.log (N : ℝ)) ^ B) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog16 (mul_nonneg (Nat.cast_nonneg _) hlogB_nonneg)
        _ = (T.card : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * (R : ℝ) := hsum
    linarith only [hstep]
  refine ⟨T, hTsub, hTcard, ?_⟩
  intro q hq hqT a b ha hb hac hbc
  have hqT1 : q ∉ T₁ := fun h => hqT (Finset.mem_union_left T₂ h)
  have hqT2 : q ∉ T₂ := fun h => hqT (Finset.mem_union_right T₁ h)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqR : q ≤ R := (Finset.mem_Icc.mp hq).2
  have hqPos : 0 < q := by omega
  have hqSqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hpow1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (max A₁ A₂) := one_le_pow₀ hlog1
    calc
      (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
      _ = (R : ℝ) * 1 := (mul_one _).symm
      _ ≤ (R : ℝ) * (Real.log (N : ℝ)) ^ (max A₁ A₂) :=
        mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg R)
      _ ≤ Real.sqrt (N : ℝ) := hscale
  let M : ℕ := N / q
  let Q : ℕ := (Nat.log 2 (N + 2)) ^ C
  let Q₂ : ℕ := (Nat.log 2 (N + 2)) ^ C₂
  have hMpos : 0 < M := by
    have hqleN : q ≤ N := by
      have hsq : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
        calc
          (q : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg q) hqSqrt 2
          _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have hsq' : ((q * q : ℕ) : ℝ) ≤ (N : ℝ) := by
        simpa only [Nat.cast_mul, pow_two] using hsq
      have hqn : q * q ≤ N := by exact_mod_cast hsq'
      exact le_trans (Nat.le_mul_self q) hqn
    exact Nat.div_pos hqleN hqPos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hQ2_le_Q : Q₂ ≤ Q := by
    have hlog2pos : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    exact Nat.pow_le_pow_right hlog2pos (le_max_right C₀ C₂)
  obtain ⟨U, hUsub, hUcard, hUmaj⟩ := hGoodMaj q hq hqT1 a b ha hb hac hbc
  have hMin_mono : ∀ r : ℕ, r < q → Nat.Coprime r q →
      intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q r M u‖ ^ 4) t)
        (0 : ℝ) 1 MeasureTheory.volume ≤ (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := by
    intro r hr hrc
    have hbase := hGoodMin q hq hqT2 r hr hrc
    have hcontS : Continuous (fun u : ℝ => ‖S q r M u‖ ^ 4) := by
      have hScont : Continuous (S q r M) := by
        dsimp [S, E]
        fun_prop
      exact hScont.norm.pow 4
    have hint : ∀ K : ℕ, IntervalIntegrable
        (fun t => (maj K M)ᶜ.indicator (fun u => ‖S q r M u‖ ^ 4) t)
        MeasureTheory.volume 0 1 := by
      intro K
      have h1 := hcontS.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
      exact h1.indicator (hMeasMaj K M).compl
    have hle_int :
        intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q r M u‖ ^ 4) t)
          (0 : ℝ) 1 MeasureTheory.volume ≤
        intervalIntegral (fun t => (maj Q₂ M)ᶜ.indicator (fun u => ‖S q r M u‖ ^ 4) t)
          (0 : ℝ) 1 MeasureTheory.volume := by
      refine intervalIntegral.integral_mono_on zero_le_one (hint Q) (hint Q₂) fun t _ => ?_
      by_cases ht : t ∈ (maj Q M)ᶜ
      · have ht2 : t ∈ (maj Q₂ M)ᶜ := fun h => ht (hMajMono hQ2_le_Q h)
        simp [ht, ht2]
      · simp only [Set.indicator_of_notMem ht]
        by_cases ht2 : t ∈ (maj Q₂ M)ᶜ
        · simp only [Set.indicator_of_mem ht2]
          positivity
        · simp [ht2]
    exact hle_int.trans hbase
  have hMin_a := hMin_mono a ha hac
  have hMin_b := hMin_mono b hb hbc

  -- Minor-arc L^2 energy bound via Bessel + AM-GM
  let c : ℕ → ℂ := fun m =>
    intervalIntegral (fun t => (maj Q M)ᶜ.indicator
      (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
      (0 : ℝ) 1 MeasureTheory.volume
  have hContSa : Continuous (S q a M) := by
    dsimp [S, E]
    fun_prop
  have hContSb : Continuous (S q b M) := by
    dsimp [S, E]
    fun_prop
  have hBessel_ab := hBessel (maj Q M)ᶜ (fun u => S q a M u * S q b M u) M
    (hMeasMaj Q M).compl (hContSa.mul hContSb)
  have hInt_ab : IntervalIntegrable
      (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u * S q b M u‖ ^ 2) t)
      MeasureTheory.volume 0 1 := by
    have h1 := ((hContSa.mul hContSb).norm.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
    exact h1.indicator (hMeasMaj Q M).compl
  have hInt_4a : IntervalIntegrable
      (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
      MeasureTheory.volume 0 1 := by
    have h1 := (hContSa.norm.pow 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
    exact h1.indicator (hMeasMaj Q M).compl
  have hInt_4b : IntervalIntegrable
      (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q b M u‖ ^ 4) t)
      MeasureTheory.volume 0 1 := by
    have h1 := (hContSb.norm.pow 4).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
    exact h1.indicator (hMeasMaj Q M).compl
  have hAMGM_int :
      intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u * S q b M u‖ ^ 2) t)
        (0 : ℝ) 1 MeasureTheory.volume ≤
      (1 / 2 : ℝ) *
        (intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
          (0 : ℝ) 1 MeasureTheory.volume +
        intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q b M u‖ ^ 4) t)
          (0 : ℝ) 1 MeasureTheory.volume) := by
    rw [← intervalIntegral.integral_add hInt_4a hInt_4b, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hInt_ab
      ((hInt_4a.add hInt_4b).const_mul (1 / 2 : ℝ)) fun t _ => ?_
    by_cases ht : t ∈ (maj Q M)ᶜ
    · simp only [Set.indicator_of_mem ht, norm_mul, mul_pow]
      nlinarith only [sq_nonneg (‖S q a M t‖ ^ 2 - ‖S q b M t‖ ^ 2)]
    · simp [ht]
  have hL2_bound : (∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2) ≤ (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := by
    calc
      ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2
          ≤ intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u * S q b M u‖ ^ 2) t)
              (0 : ℝ) 1 MeasureTheory.volume := hBessel_ab
      _ ≤ (1 / 2 : ℝ) *
            (intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
              (0 : ℝ) 1 MeasureTheory.volume +
            intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q b M u‖ ^ 4) t)
              (0 : ℝ) 1 MeasureTheory.volume) := hAMGM_int
      _ ≤ (1 / 2 : ℝ) * ((ε ^ 3 / 1024) * (M : ℝ) ^ 3 + (ε ^ 3 / 1024) * (M : ℝ) ^ 3) := by
        linarith only [hMin_a, hMin_b]
      _ = (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := by ring

  -- Bound the set V of large minor-arc coordinates
  let V : Finset ℕ := (Finset.range (M + 1)).filter (fun m => (ε / 16) * (M : ℝ) ≤ ‖c m‖)
  have hVcard : (V.card : ℝ) ≤ (ε / 4) * (M : ℝ) := by
    have hVsum : (V.card : ℝ) * ((ε / 16) * (M : ℝ)) ^ 2 ≤ (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := by
      calc
        (V.card : ℝ) * ((ε / 16) * (M : ℝ)) ^ 2
            = ∑ _m ∈ V, ((ε / 16) * (M : ℝ)) ^ 2 := by simp
        _ ≤ ∑ m ∈ V, ‖c m‖ ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hε]) hMposR.le)
            (Finset.mem_filter.mp hm).2 2
        _ ≤ ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := hL2_bound
    have hdenom : 0 < ((ε / 16) * (M : ℝ)) ^ 2 :=
      sq_pos_of_pos (mul_pos (by linarith only [hε]) hMposR)
    have hright : ((ε / 4) * (M : ℝ)) * ((ε / 16) * (M : ℝ)) ^ 2 = (ε ^ 3 / 1024) * (M : ℝ) ^ 3 := by
      ring
    exact le_of_mul_le_mul_right (by linarith only [hVsum, hright]) hdenom

  -- Split missed targets into tiny (n < a + b) and shifted (n = q * m + a + b)
  let Smiss : Finset ℕ := @Finset.filter ℕ (missed q a b) (Classical.decPred (missed q a b)) (Finset.Icc 2 N)
  have hMemSmiss : ∀ n : ℕ, n ∈ Smiss → n ∈ Finset.Icc 2 N ∧ missed q a b n := by
    intro n hn
    exact (@Finset.mem_filter ℕ (missed q a b) (Classical.decPred (missed q a b)) (Finset.Icc 2 N) n).mp hn
  let Ssmall : Finset ℕ := Smiss.filter (fun n => n < a + b)
  let Smain : Finset ℕ := Smiss.filter (fun n => a + b ≤ n)
  have hSmiss_card : Smiss.card ≤ Ssmall.card + Smain.card := by
    have hsub : Smiss ⊆ Ssmall ∪ Smain := by
      intro n hn
      by_cases hlt : n < a + b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, Nat.le_of_not_lt hlt⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hSsmall_le : Ssmall.card ≤ 1 := by
    have hsub : Ssmall ⊆ {(a + b) % q} := by
      intro n hn
      obtain ⟨hmn, hlt⟩ := Finset.mem_filter.mp hn
      have hmod : n % q = (a + b) % q := (hMemSmiss n hmn).2.2.1
      rw [Finset.mem_singleton]
      have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have habdiv : a + b = q * ((a + b) / q) + (a + b) % q := (Nat.div_add_mod (a + b) q).symm
      have hqab : (a + b) / q ≤ 1 := by
        have hlt2 : (a + b) / q < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hqlt : n / q < (a + b) / q := by
        by_contra hge
        have h1 : (a + b) / q ≤ n / q := Nat.le_of_not_lt hge
        have h2 : q * ((a + b) / q) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
        omega
      have hnq0 : n / q = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_lt_of_le hqlt hqab))
      rw [hnq0, Nat.mul_zero, zero_add] at hdiv
      rw [hdiv, hmod]
    exact (Finset.card_le_card hsub).trans (by simp)

  -- Map Smain injectively into (range (⌊(ε/4)*M⌋₊ + 1)) ∪ U ∪ V
  let Wtiny : Finset ℕ := Finset.range (⌊(ε / 4) * (M : ℝ)⌋₊ + 1)
  have hSmain_le : Smain.card ≤ (Wtiny ∪ U ∪ V).card := by
    refine Finset.card_le_card_of_injOn (fun n => (n - (a + b)) / q) ?_ ?_
    · intro n hn
      obtain ⟨hmn, hge⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnIcc, hEven, hmod, hno⟩ := hMemSmiss n hmn
      have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
      let m : ℕ := (n - (a + b)) / q
      have hdvd : q ∣ (n - (a + b)) := by
        have h1 : n % q = (a + b) % q := hmod
        have h2 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        have h3 : a + b = q * ((a + b) / q) + (a + b) % q := (Nat.div_add_mod (a + b) q).symm
        refine ⟨n / q - (a + b) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hqmeq : q * m + a + b = n := by
        have hmul : q * m = n - (a + b) := Nat.mul_div_cancel' hdvd
        omega
      have hm_le : m ≤ M := by
        dsimp [M]
        exact (Nat.le_div_iff_mul_le hqPos).mpr (by rw [Nat.mul_comm]; omega)
      have hm_range : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      by_cases hsmall : (m : ℝ) < (ε / 4) * (M : ℝ)
      · have hmW : m ∈ Wtiny := by
          refine Finset.mem_range.mpr ?_
          have hfl : m ≤ ⌊(ε / 4) * (M : ℝ)⌋₊ := Nat.le_floor hsmall.le
          omega
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hmW)
      · by_cases hmU : m ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmU)
        · have hm_ge : (ε / 4) * (M : ℝ) ≤ (m : ℝ) := le_of_not_gt hsmall
          have hEven_m : Even (q * m + a + b) := by rwa [hqmeq]
          have hMaj_floor : (1 / 4 : ℝ) * (m : ℝ) ≤
              (intervalIntegral (fun t => (maj Q M).indicator
                (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                (0 : ℝ) 1 MeasureTheory.volume).re :=
            hUmaj m hm_range hmU hEven_m hm_ge
          have hFull_zero :
              intervalIntegral (fun t => S q a M t * S q b M t * E (-(m : ℝ) * t))
                (0 : ℝ) 1 MeasureTheory.volume = 0 := by
            rw [hOrtho]
            refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
            split_ifs with hkm
            · have hnotboth : ¬ (Nat.Prime (q * k₁ + a) ∧ Nat.Prime (q * k₂ + b)) := by
                rintro ⟨hp1, hp2⟩
                apply hno
                refine ⟨q * k₁ + a, q * k₂ + b, hp1, hp2, ?_, ?_, ?_⟩
                · rw [← hqmeq, ← hkm]
                  ring
                · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
                · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
              dsimp [w]
              by_cases hp1 : Nat.Prime (q * k₁ + a)
              · have hp2 : ¬ Nat.Prime (q * k₂ + b) := fun h => hnotboth ⟨hp1, h⟩
                simp [hp1, hp2]
              · simp [hp1]
            · rfl
          have hSplit_zero :
              (intervalIntegral (fun t => (maj Q M).indicator
                (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                (0 : ℝ) 1 MeasureTheory.volume).re + (c m).re = 0 := by
            have hFcont : Continuous (fun u : ℝ => S q a M u * S q b M u * E (-(m : ℝ) * u)) :=
              (hContSa.mul hContSb).mul (by dsimp [E]; fun_prop)
            have hInt1 : IntervalIntegrable
                (fun t => (maj Q M).indicator
                  (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                MeasureTheory.volume 0 1 := by
              have h1 := hFcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
              exact h1.indicator (hMeasMaj Q M)
            have hInt2 : IntervalIntegrable
                (fun t => (maj Q M)ᶜ.indicator
                  (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                MeasureTheory.volume 0 1 := by
              have h1 := hFcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
              exact h1.indicator (hMeasMaj Q M).compl
            have hAdd :
                intervalIntegral (fun t => (maj Q M).indicator
                  (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                  (0 : ℝ) 1 MeasureTheory.volume + c m =
                intervalIntegral (fun t => S q a M t * S q b M t * E (-(m : ℝ) * t))
                  (0 : ℝ) 1 MeasureTheory.volume := by
              dsimp [c]
              rw [← intervalIntegral.integral_add hInt1 hInt2]
              congr 1
              funext t
              by_cases ht : t ∈ maj Q M <;> simp [ht]
            have hre := congrArg Complex.re (hAdd.trans hFull_zero)
            simpa using hre
          have hcm_norm : (ε / 16) * (M : ℝ) ≤ ‖c m‖ := by
            have h1 : (ε / 16) * (M : ℝ) ≤ -(c m).re := by
              linarith only [hm_ge, hMaj_floor, hSplit_zero]
            have h2 : -(c m).re ≤ |(c m).re| := neg_le_abs _
            have h3 : |(c m).re| ≤ ‖c m‖ := Complex.abs_re_le_norm (c m)
            linarith only [h1, h2, h3]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_range, hcm_norm⟩)
    · intro n₁ hn₁ n₂ hn₂ hdiv_eq
      dsimp only at hdiv_eq
      obtain ⟨hmn₁, hge₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨hmn₂, hge₂⟩ := Finset.mem_filter.mp hn₂
      have hmod₁ : n₁ % q = (a + b) % q := (hMemSmiss n₁ hmn₁).2.2.1
      have hmod₂ : n₂ % q = (a + b) % q := (hMemSmiss n₂ hmn₂).2.2.1
      have hdvd₁ : q ∣ (n₁ - (a + b)) := by
        have h2 : n₁ = q * (n₁ / q) + n₁ % q := (Nat.div_add_mod n₁ q).symm
        have h3 : a + b = q * ((a + b) / q) + (a + b) % q := (Nat.div_add_mod (a + b) q).symm
        refine ⟨n₁ / q - (a + b) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd₂ : q ∣ (n₂ - (a + b)) := by
        have h2 : n₂ = q * (n₂ / q) + n₂ % q := (Nat.div_add_mod n₂ q).symm
        have h3 : a + b = q * ((a + b) / q) + (a + b) % q := (Nat.div_add_mod (a + b) q).symm
        refine ⟨n₂ / q - (a + b) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hm₁ : q * ((n₁ - (a + b)) / q) = n₁ - (a + b) := Nat.mul_div_cancel' hdvd₁
      have hm₂ : q * ((n₂ - (a + b)) / q) = n₂ - (a + b) := Nat.mul_div_cancel' hdvd₂
      rw [hdiv_eq] at hm₁
      omega

  -- Combine all cardinality bounds
  have hWtiny_card : (Wtiny.card : ℝ) ≤ (ε / 4) * (M : ℝ) + 1 := by
    dsimp [Wtiny]
    rw [Finset.card_range]
    push_cast
    have hfl : (⌊(ε / 4) * (M : ℝ)⌋₊ : ℝ) ≤ (ε / 4) * (M : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith only [hε]) hMposR.le)
    linarith only [hfl]
  have hSmiss_bound : (Smiss.card : ℝ) ≤ (3 / 4 : ℝ) * ε * (M : ℝ) + 2 := by
    have h1 : Smiss.card ≤ 1 + (Wtiny.card + U.card + V.card) := by
      have hu := (Finset.card_union_le (Wtiny ∪ U) V).trans
        (Nat.add_le_add_right (Finset.card_union_le Wtiny U) V.card)
      omega
    have h1R : (Smiss.card : ℝ) ≤ 1 + ((Wtiny.card : ℝ) + (U.card : ℝ) + (V.card : ℝ)) := by
      exact_mod_cast h1
    linarith only [h1R, hWtiny_card, hUcard, hVcard]
  have hMq_le_N : (M : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
    have : M * q ≤ N := Nat.div_mul_le_self N q
    exact_mod_cast this
  have hTail : 2 * Real.sqrt (N : ℝ) ≤ (ε / 4) * (N : ℝ) := by
    have hN3_le : (64 / ε ^ 2 : ℝ) ≤ (N : ℝ) := by
      have hceil : (64 / ε ^ 2 : ℝ) ≤ (Nat.ceil (64 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (64 / ε ^ 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil (64 / ε ^ 2) ≤ N by omega)
      linarith only [hceil, hcast]
    have hsqrt_ge : 8 / ε ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (by norm_num) hε.le)]
      refine Real.sqrt_le_sqrt ?_
      have hsq8 : (8 / ε) ^ 2 = 64 / ε ^ 2 := by ring
      linarith only [hN3_le, hsq8]
    have hmul : (ε / 4) * (8 / ε) * Real.sqrt (N : ℝ) ≤ (ε / 4) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (ε / 4) * (8 / ε) ≤ (ε / 4) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_ge (by linarith only [hε])
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have hsimp1 : (ε / 4) * (8 / ε) * Real.sqrt (N : ℝ) = 2 * Real.sqrt (N : ℝ) := by
      have hεne : ε ≠ 0 := hε.ne'
      field_simp [hεne]
      ring
    have hsimp2 : (ε / 4) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (ε / 4) * (N : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    linarith only [hmul, hsimp1, hsimp2]
  calc
    (Smiss.card : ℝ) * (q : ℝ)
        ≤ ((3 / 4 : ℝ) * ε * (M : ℝ) + 2) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hSmiss_bound (Nat.cast_nonneg q)
    _ = (3 / 4 : ℝ) * ε * ((M : ℝ) * (q : ℝ)) + 2 * (q : ℝ) := by ring
    _ ≤ (3 / 4 : ℝ) * ε * (N : ℝ) + 2 * Real.sqrt (N : ℝ) := by
      have h1 : (3 / 4 : ℝ) * ε * ((M : ℝ) * (q : ℝ)) ≤ (3 / 4 : ℝ) * ε * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hMq_le_N (by linarith only [hε])
      linarith only [h1, hqSqrt]
    _ ≤ (3 / 4 : ℝ) * ε * (N : ℝ) + (ε / 4) * (N : ℝ) := by linarith only [hTail]
    _ = ε * (N : ℝ) := by ring
