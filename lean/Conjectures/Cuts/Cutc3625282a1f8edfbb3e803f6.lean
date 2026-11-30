import Mathlib

-- child 1 zh: 冻结平方根弧带上素数指数和与冯曼戈尔特指数和之差的平方积分为 o(n / log n)（素数幂误差迁移，可由帕塞瓦尔恒等式直接证明）
-- child 1 en: On the frozen square-root band, the integrated squared difference between the prime exponential sum and the von Mangoldt exponential sum is o(n / log n) (prime-power transfer, directly accessible via Parseval)
-- child 2 zh: 冻结平方根弧带上冯曼戈尔特指数和与固定有理模型之差的平方积分为 o(n / log n)（解析核心）
-- child 2 en: On the frozen square-root band, the integrated squared error of the von Mangoldt exponential sum against the fixed rational model is o(n / log n) (analytic core)

theorem Conjectures.Cuts.Cutc3625282a1f8edfbb3e803f6
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
      have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));
      have x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;
      have x9 : ℕ → ℕ → ℕ → Set ℝ := fun (x9 x10 x11 : ℕ) =>
        {x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x9 * x7 ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x4 : ℝ))};
      have x10 : ℕ → Set ℝ := fun (x10 : ℕ) =>
        {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ x11 ∈ x9 x10 x12 x13};
      have x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);
      have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);
      have x14 : ℝ → ℂ := fun (x14 : ℝ) =>
        ∑ x15 ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime x15 then Real.log (↑x15 : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑x15 : ℝ) * x14);
      have x15v : ℝ → ℂ := fun (t : ℝ) =>
        ∑ k ∈ Finset.range (x4 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x12 ((↑k : ℝ) * t);
      ∫ (t : ℝ) in x11, ‖x14 t - x15v t‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
      have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));
      have x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;
      have x9 : ℕ → ℕ → ℕ → Set ℝ := fun (x9 x10 x11 : ℕ) =>
        {x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x9 * x7 ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x4 : ℝ))};
      have x10 : ℕ → Set ℝ := fun (x10 : ℕ) =>
        {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ x11 ∈ x9 x10 x12 x13};
      have x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);
      have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);
      have x13 : ℝ → ℂ := fun (x13 : ℝ) =>
        ∑ x14 ∈ Finset.Icc (1 : ℕ) x8, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14,
          (x9 x8 x14 x15).indicator (fun (x16 : ℝ) =>
            (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℂ) / (↑x14.totient : ℂ) *
              ∑ x17 ∈ Finset.range (x4 + (1 : ℕ)), x12 ((↑x17 : ℝ) * (x16 - (↑x15 : ℝ) / (↑x14 : ℝ)))) x13;
      have x15v : ℝ → ℂ := fun (t : ℝ) =>
        ∑ k ∈ Finset.range (x4 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x12 ((↑k : ℝ) * t);
      ∫ (t : ℝ) in x11, ‖x15v t - x13 t‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
      have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));
      have x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;
      have x9 : ℕ → ℕ → ℕ → Set ℝ := fun (x9 x10 x11 : ℕ) =>
        {x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x9 * x7 ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x4 : ℝ))};
      have x10 : ℕ → Set ℝ := fun (x10 : ℕ) =>
        {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ x11 ∈ x9 x10 x12 x13};
      have x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);
      have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);
      have x13 : ℝ → ℂ := fun (x13 : ℝ) =>
        ∑ x14 ∈ Finset.Icc (1 : ℕ) x8, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14,
          (x9 x8 x14 x15).indicator (fun (x16 : ℝ) =>
            (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℂ) / (↑x14.totient : ℂ) *
              ∑ x17 ∈ Finset.range (x4 + (1 : ℕ)), x12 ((↑x17 : ℝ) * (x16 - (↑x15 : ℝ) / (↑x14 : ℝ)))) x13;
      have x14 : ℝ → ℂ := fun (x14 : ℝ) =>
        ∑ x15 ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime x15 then Real.log (↑x15 : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑x15 : ℝ) * x14);
      ∫ (x15 : ℝ) in x11, ‖x14 x15 - x13 x15‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ))) := by
  intro x1 hx1
  obtain ⟨N₁, hN₁⟩ := h₁ (x1 / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (x1 / 4) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro x4 hx4 heven
  dsimp only
  set x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ))
  set x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊
  set x9 : ℕ → ℕ → ℕ → Set ℝ := fun (q_cut q a : ℕ) =>
    {t : ℝ | |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * q_cut * x7 ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑x4 : ℝ))}
  set x10 : ℕ → Set ℝ := fun (q_cut : ℕ) =>
    {t : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ q_cut ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ x9 q_cut q a}
  set x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊)
  set x12 : ℝ → ℂ := fun (t : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * t) : ℂ) * Complex.I)
  set x13 : ℝ → ℂ := fun (t : ℝ) =>
    ∑ q ∈ Finset.Icc (1 : ℕ) x8, ∑ a ∈ Finset.range (q + (1 : ℕ)) with a.Coprime q,
      (x9 x8 q a).indicator (fun (u : ℝ) =>
        (↑((ArithmeticFunction.moebius : ℕ → ℤ) q) : ℂ) / (↑q.totient : ℂ) *
          ∑ k ∈ Finset.range (x4 + (1 : ℕ)), x12 ((↑k : ℝ) * (u - (↑a : ℝ) / (↑q : ℝ)))) t
  set x14 : ℝ → ℂ := fun (t : ℝ) =>
    ∑ k ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑k : ℝ) * t)
  set x15v : ℝ → ℂ := fun (t : ℝ) =>
    ∑ k ∈ Finset.range (x4 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x12 ((↑k : ℝ) * t)
  have hx12_cont : Continuous x12 := by
    unfold x12
    fun_prop
  have hx12_norm : ∀ t : ℝ, ‖x12 t‖ = 1 := by
    intro t
    unfold x12
    exact Complex.norm_exp_ofReal_mul_I _
  have hx14_meas : Measurable x14 := by
    unfold x14
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact measurable_const.mul (hx12_cont.measurable.comp (measurable_const.mul measurable_id))
  have hx15v_meas : Measurable x15v := by
    unfold x15v
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact measurable_const.mul (hx12_cont.measurable.comp (measurable_const.mul measurable_id))
  have hx13_meas : Measurable x13 := by
    unfold x13
    refine Finset.measurable_sum _ (fun q _ => ?_)
    refine Finset.measurable_sum _ (fun a _ => ?_)
    have hset : MeasurableSet (x9 x8 q a) := by
      unfold x9
      exact isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const |>.measurableSet
    refine Measurable.indicator ?_ hset
    refine measurable_const.mul (Finset.measurable_sum _ (fun k _ => ?_))
    exact hx12_cont.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))
  have hx14_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖x14 t‖ ≤ C := by
    refine ⟨∑ k ∈ Finset.range (x4 + 1), ‖(↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ)‖, fun t => ?_⟩
    unfold x14
    calc ‖∑ k ∈ Finset.range (x4 + 1), (↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑k : ℝ) * t)‖
      _ ≤ ∑ k ∈ Finset.range (x4 + 1), ‖(↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑k : ℝ) * t)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (x4 + 1), ‖(↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ)‖ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [norm_mul, hx12_norm, mul_one]
  have hx15v_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖x15v t‖ ≤ C := by
    refine ⟨∑ k ∈ Finset.range (x4 + 1), ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)‖, fun t => ?_⟩
    unfold x15v
    calc ‖∑ k ∈ Finset.range (x4 + 1), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x12 ((↑k : ℝ) * t)‖
      _ ≤ ∑ k ∈ Finset.range (x4 + 1), ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x12 ((↑k : ℝ) * t)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (x4 + 1), ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)‖ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [norm_mul, hx12_norm, mul_one]
  have hx13_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖x13 t‖ ≤ C := by
    refine ⟨∑ q ∈ Finset.Icc 1 x8, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
      ‖(↑((ArithmeticFunction.moebius : ℕ → ℤ) q) : ℂ) / (↑q.totient : ℂ)‖ * ((x4 + 1 : ℕ) : ℝ), fun t => ?_⟩
    unfold x13
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ k ∈ Finset.range (x4 + 1), x12 ((↑k : ℝ) * (t - (↑a : ℝ) / (↑q : ℝ)))‖
      _ ≤ ∑ k ∈ Finset.range (x4 + 1), ‖x12 ((↑k : ℝ) * (t - (↑a : ℝ) / (↑q : ℝ)))‖ := norm_sum_le _ _
      _ = ((x4 + 1 : ℕ) : ℝ) := by simp [hx12_norm]
  obtain ⟨C14, hC14⟩ := hx14_bdd
  obtain ⟨C15, hC15⟩ := hx15v_bdd
  obtain ⟨C13, hC13⟩ := hx13_bdd
  have hsub : x11 ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have norm_sub_sq_le_two_mul_add : ∀ a b c : ℂ,
      ‖a - c‖ ^ (2 : ℕ) ≤ 2 * ‖a - b‖ ^ (2 : ℕ) + 2 * ‖b - c‖ ^ (2 : ℕ) := by
    intro a b c
    have h1 : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
    have h2 : ‖a - c‖ ^ (2 : ℕ) ≤ (‖a - b‖ + ‖b - c‖) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]
  have integrableOn_norm_sq_of_measurable_bounded :
      ∀ {s : Set ℝ}, s ⊆ Set.Ioc (0 : ℝ) 1 → ∀ {f : ℝ → ℂ},
      Measurable f → ∀ C : ℝ, (∀ t : ℝ, ‖f t‖ ≤ C) →
      MeasureTheory.IntegrableOn (fun t => ‖f t‖ ^ (2 : ℕ)) s := by
    intro s hs f hf C hC
    have hfin : MeasureTheory.volume s < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono hs) (by simp [Real.volume_Ioc])
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hfin⟩
    have hmeas : Measurable (fun t => ‖f t‖ ^ (2 : ℕ)) := (hf.norm).pow_const 2
    refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (C ^ (2 : ℕ)) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC t) 2
  have hint_lhs : MeasureTheory.IntegrableOn (fun t => ‖x14 t - x13 t‖ ^ (2 : ℕ)) x11 :=
    integrableOn_norm_sq_of_measurable_bounded hsub (hx14_meas.sub hx13_meas) (C14 + C13)
      (fun t => (norm_sub_le _ _).trans (add_le_add (hC14 t) (hC13 t)))
  have hint_1 : MeasureTheory.IntegrableOn (fun t => ‖x14 t - x15v t‖ ^ (2 : ℕ)) x11 :=
    integrableOn_norm_sq_of_measurable_bounded hsub (hx14_meas.sub hx15v_meas) (C14 + C15)
      (fun t => (norm_sub_le _ _).trans (add_le_add (hC14 t) (hC15 t)))
  have hint_2 : MeasureTheory.IntegrableOn (fun t => ‖x15v t - x13 t‖ ^ (2 : ℕ)) x11 :=
    integrableOn_norm_sq_of_measurable_bounded hsub (hx15v_meas.sub hx13_meas) (C15 + C13)
      (fun t => (norm_sub_le _ _).trans (add_le_add (hC15 t) (hC13 t)))
  have hb1 : ∫ (t : ℝ) in x11, ‖x14 t - x15v t‖ ^ (2 : ℕ) ≤
      (x1 / 4) * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)) :=
    hN₁ x4 ((le_max_left _ _).trans hx4) heven
  have hb2 : ∫ (t : ℝ) in x11, ‖x15v t - x13 t‖ ^ (2 : ℕ) ≤
      (x1 / 4) * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)) :=
    hN₂ x4 ((le_max_right _ _).trans hx4) heven
  calc ∫ (t : ℝ) in x11, ‖x14 t - x13 t‖ ^ (2 : ℕ)
    _ ≤ ∫ (t : ℝ) in x11, (2 * ‖x14 t - x15v t‖ ^ (2 : ℕ) + 2 * ‖x15v t - x13 t‖ ^ (2 : ℕ)) :=
        MeasureTheory.integral_mono hint_lhs ((hint_1.const_mul 2).add (hint_2.const_mul 2))
          (fun t => norm_sub_sq_le_two_mul_add (x14 t) (x15v t) (x13 t))
    _ = 2 * (∫ (t : ℝ) in x11, ‖x14 t - x15v t‖ ^ (2 : ℕ)) +
        2 * (∫ (t : ℝ) in x11, ‖x15v t - x13 t‖ ^ (2 : ℕ)) := by
        rw [MeasureTheory.integral_add (hint_1.const_mul 2) (hint_2.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ 2 * ((x1 / 4) * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ))) +
        2 * ((x1 / 4) * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ))) := by
        linarith
    _ = x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)) := by
        ring
