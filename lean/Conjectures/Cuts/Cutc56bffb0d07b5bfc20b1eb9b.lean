import Mathlib

-- child 1 zh: 在次弧截断阈值 τ(n) 下，高段素数指数和的 L2 能量与 τ(n) 的乘积最终不超过 n / 11520。
-- child 1 en: The product of the phase-cutoff threshold tau(n) and the L2 energy of the high-prime exponential sum is eventually at most n / 11520.
-- child 2 zh: 去除分段非线性截断 small 后，光滑三角权 1 - K 在次弧上的带符号积分实部最终至少为 -9 n / 11520。
-- child 2 en: After removing the piecewise cutoff small, the signed minor-arc integral weighted by 1 - K has real part eventually at least -9 n / 11520.

theorem Conjectures.Cuts.Cutc56bffb0d07b5bfc20b1eb9b
    (hTail : ∃ N : ℕ, ∀ n ≥ N, Even n →
      (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) *
        (∫ t in (0 : ℝ)..1,
          ‖∑ k ∈ Finset.range (n + 1),
            ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        (n : ℝ) / 11520)
    (hMain :
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (n + 1),
          ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
            E ((k : ℝ) * t);
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2;
      let arcs := fun n : ℕ =>
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))};
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ);
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        -(9 : ℝ) * (n : ℝ) / 11520 ≤
          (∫ t in (0 : ℝ)..1,
            (arcs n)ᶜ.indicator
              (fun u => ((1 - K n u : ℝ) : ℂ) * S n u * S n u * E (-(n : ℝ) * u)) t).re)
    : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re; let τ := fun n : ℕ => 1/(2304*(1+(Real.log (n:ℝ))^2)); let small := fun (n : ℕ) (t : ℝ) => max (-(τ n)) (min (τ n) (1-K n t)); ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n (fun t => 1-K n t-small n t)) := by
  intro w E S Q arcs low high _I L K J τ small
  obtain ⟨N₁, hN₁⟩ := hTail
  obtain ⟨N₂, hN₂⟩ := hMain
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hmeas : MeasurableSet (arcs n)ᶜ := by
    have harcs : arcs n =
        ⋃ q ∈ Finset.Icc 1 (Q n),
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
              ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
        refine ⟨q, ⟨hq1, hqQ⟩, a, ⟨Nat.lt_succ_of_le haq, hcop⟩, ?_⟩
        obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hdist
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hlo, hhi⟩
        refine ⟨q, a, hq1, hqQ, Nat.lt_succ_iff.mp haq, hcop, ?_⟩
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [harcs]
    refine MeasurableSet.compl ?_
    refine (Finset.Icc 1 (Q n)).finite_toSet.measurableSet_biUnion fun q _ => ?_
    exact ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)).finite_toSet.measurableSet_biUnion
      fun _ _ => measurableSet_Icc
  have hhigh : ∀ k : ℕ,
      (if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) = high n k := by
    intro k
    by_cases hk : k ^ 3 ≤ n <;> simp [high, low, w, hk]
  have hS_cont : Continuous (fun u : ℝ => S n (high n) u) := by
    dsimp [S, E]
    fun_prop
  have hK_cont : Continuous (fun u : ℝ => K n u) := by
    dsimp [K]
    fun_prop
  have hsmall_cont : Continuous (fun u : ℝ => small n u) := by
    change Continuous (fun u : ℝ => max (-(τ n)) (min (τ n) (1 - K n u)))
    exact continuous_const.max (continuous_const.min (continuous_const.sub hK_cont))
  have hE_cont : Continuous (fun u : ℝ => E (-(n : ℝ) * u)) := by
    dsimp [E]
    fun_prop
  let f₁ : ℝ → ℂ := fun u => ((1 - K n u : ℝ) : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)
  let f₂ : ℝ → ℂ := fun u => ((small n u : ℝ) : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)
  have hf₁_cont : Continuous f₁ := by
    have h1 : Continuous (fun u : ℝ => ((1 - K n u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub hK_cont)
    exact ((h1.mul hS_cont).mul hS_cont).mul hE_cont
  have hf₂_cont : Continuous f₂ := by
    have h2 : Continuous (fun u : ℝ => ((small n u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hsmall_cont
    exact ((h2.mul hS_cont).mul hS_cont).mul hE_cont
  have hint₁ : IntervalIntegrable ((arcs n)ᶜ.indicator f₁) MeasureTheory.volume 0 1 := by
    have h := hf₁_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  have hint₂ : IntervalIntegrable ((arcs n)ᶜ.indicator f₂) MeasureTheory.volume 0 1 := by
    have h := hf₂_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  have hsplit : J n (fun t => 1 - K n t - small n t) =
      J n (fun t => 1 - K n t) - J n (small n) := by
    have heq :
        (fun t : ℝ => (arcs n)ᶜ.indicator
          (fun u => (((1 - K n u - small n u : ℝ) : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u))) t) =
        fun t : ℝ => (arcs n)ᶜ.indicator f₁ t - (arcs n)ᶜ.indicator f₂ t := by
      ext t
      by_cases ht : t ∈ (arcs n)ᶜ
      · simp only [Set.indicator_of_mem ht, f₁, f₂]
        push_cast
        ring
      · simp only [Set.indicator_of_notMem ht, sub_zero]
    change (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator
      (fun u => (((1 - K n u - small n u : ℝ) : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u))) t).re =
      (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₁ t).re -
      (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₂ t).re
    rw [heq, intervalIntegral.integral_sub hint₁ hint₂, Complex.sub_re]
  have hτ : 0 ≤ τ n := by
    dsimp [τ]
    positivity
  have hsmall_bd : ∀ u : ℝ, |small n u| ≤ τ n := by
    intro u
    rw [abs_le]
    refine ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_left _ _)
  have hpoint : ∀ u : ℝ, ‖(arcs n)ᶜ.indicator f₂ u‖ ≤ τ n * ‖S n (high n) u‖ ^ 2 := by
    intro u
    by_cases hu : u ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem hu]
      dsimp [f₂]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hEn : ‖E (-(n : ℝ) * u)‖ = 1 := by
        dsimp [E]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hEn, mul_one]
      have hsq : ‖S n (high n) u‖ * ‖S n (high n) u‖ = ‖S n (high n) u‖ ^ 2 := by ring
      rw [mul_assoc (|small n u|), hsq]
      exact mul_le_mul_of_nonneg_right (hsmall_bd u) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hu, norm_zero]
      exact mul_nonneg hτ (sq_nonneg _)
  have hS_norm_cont : Continuous (fun u : ℝ => τ n * ‖S n (high n) u‖ ^ 2) :=
    continuous_const.mul ((hS_cont.norm).pow 2)
  have hsum_eq : ∀ t : ℝ,
      (∑ k ∈ Finset.range (n + 1),
        ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
          E ((k : ℝ) * t)) = S n (high n) t := by
    intro t
    dsimp [S]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases hk : k ^ 3 ≤ n <;> by_cases hp : Nat.Prime k <;>
      simp only [high, low, w, hk, hp, ↓reduceIte, sub_self, sub_zero, Complex.ofReal_zero]
  have htail_le : J n (small n) ≤ (n : ℝ) / 11520 := by
    have hre : J n (small n) ≤ ‖∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₂ t‖ :=
      Complex.re_le_norm _
    have hnorm : ‖∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₂ t‖ ≤
        ∫ t in (0 : ℝ)..1, ‖(arcs n)ᶜ.indicator f₂ t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hmono : ∫ t in (0 : ℝ)..1, ‖(arcs n)ᶜ.indicator f₂ t‖ ≤
        ∫ t in (0 : ℝ)..1, τ n * ‖S n (high n) t‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one hint₂.norm
        (hS_norm_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (fun t _ => hpoint t)
    have hconst : ∫ t in (0 : ℝ)..1, τ n * ‖S n (high n) t‖ ^ 2 =
        τ n * ∫ t in (0 : ℝ)..1, ‖S n (high n) t‖ ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    have hN1_bound := hN₁ n (le_trans (le_max_left _ _) hn) hEven
    have hint_eq :
        (∫ t in (0 : ℝ)..1,
          ‖∑ k ∈ Finset.range (n + 1),
            ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖S n (high n) t‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      change ‖∑ k ∈ Finset.range (n + 1),
          ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
            E ((k : ℝ) * t)‖ ^ 2 = ‖S n (high n) t‖ ^ 2
      rw [hsum_eq t]
    rw [hint_eq] at hN1_bound
    have hN1' : τ n * ∫ t in (0 : ℝ)..1, ‖S n (high n) t‖ ^ 2 ≤ (n : ℝ) / 11520 := hN1_bound
    exact hre.trans (hnorm.trans (hmono.trans (hconst.trans_le hN1')))
  have hmain_ge : -(9 : ℝ) * (n : ℝ) / 11520 ≤ J n (fun t => 1 - K n t) := by
    have hN2_bound := hN₂ n (le_trans (le_max_right _ _) hn) hEven
    beta_reduce at hN2_bound
    have hcongr :
        (∫ t in (0 : ℝ)..1,
          (arcs n)ᶜ.indicator
            (fun u => ((1 - K n u : ℝ) : ℂ) *
              (∑ k ∈ Finset.range (n + 1),
                ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
                  E ((k : ℝ) * u)) *
              (∑ k ∈ Finset.range (n + 1),
                ((if k ^ 3 ≤ n then (0 : ℝ) else if Nat.Prime k then Real.log (k : ℝ) else 0) : ℂ) *
                  E ((k : ℝ) * u)) *
              E (-(n : ℝ) * u)) t) =
        ∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₁ t := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ (arcs n)ᶜ
      · simp only [Set.indicator_of_mem ht, f₁, hsum_eq t]
      · simp only [Set.indicator_of_notMem ht]
    change -(9 : ℝ) * (n : ℝ) / 11520 ≤ (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f₁ t).re
    rw [← hcongr]
    exact hN2_bound
  linarith [hsplit, htail_le, hmain_ge]
