import Mathlib
import Conjectures.Goldbach.BulkEnergyCap

-- child 1 zh: 在单位区间上，完整冯·曼戈尔特指数和与高段素数对数指数和之差的平方积分最终不超过 n 的三分之二次幂。
-- child 1 en: Over the unit interval, the mean-square difference between the full von Mangoldt sum and the cubic-cutoff high-prime sum is eventually at most n to the power two thirds.
-- child 2 zh: 在次弧的正向倍频余弦共振带上，完整冯·曼戈尔特指数和的平方积分对充分大偶数至多为 n 除以 640。
-- child 2 en: On the minor-arc positive dyadic-cosine resonance band, the squared norm integral of the full von Mangoldt sum is eventually at most n divided by 640 for even n.
-- child 3 zh: 将高段素数谱替换为完整冯·曼戈尔特谱并在正共振带将倍频余弦包络截平于二分之一后，去相干次弧积分实部对充分大偶数保持不低于负 n 除以 23040。
-- child 3 en: After replacing the high-prime spectrum by the full von Mangoldt spectrum and capping the dyadic cosine packet at one half on the resonant band, the off-coherence minor-arc real integral stays above minus n divided by 23040 for sufficiently large even n.

theorem Conjectures.Cuts.Cut8b2e89532dba1d872a1ba8bf
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; ∃ N : ℕ, ∀ n ≥ N, intervalIntegral (fun t => ‖S n (fun k => ArithmeticFunction.vonMangoldt k) t - S n (high n) t‖^2) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)^(2/3:ℝ))
    (h₂ : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let m := fun (s : Set ℝ) (f : ℝ → ℝ) => intervalIntegral (s.indicator f) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → m (B n) (fun t => ‖S n (fun k => ArithmeticFunction.vonMangoldt k) t‖^2) ≤ (n:ℝ)/640)
    (h₃ : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let τ := fun n : ℕ => 1/(2304*(1+(Real.log (n:ℝ))^2)); ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/23040 ≤ (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => ((1 - min (K n u) (1/2) - τ n : ℝ):ℂ) * S n (fun k => ArithmeticFunction.vonMangoldt k) u * S n (fun k => ArithmeticFunction.vonMangoldt k) u * E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re; let τ := fun n : ℕ => 1/(2304*(1+(Real.log (n:ℝ))^2)); let small := fun (n : ℕ) (t : ℝ) => max (-(τ n)) (min (τ n) (1-K n t)); ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n (fun t => 1-K n t-small n t)) := by
  classical
  intro w E S Q arcs low high I L K J τ small
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  obtain ⟨N₃, hN₃⟩ := h₃
  let N₀ : ℕ := (268435456 : ℕ) ^ 12
  refine ⟨max N₀ (max N₁ (max N₂ N₃)), ?_⟩
  intro n hn heven
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₂ : N₂ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := by
    have hN₀2 : 2 ≤ N₀ := by dsimp [N₀]; norm_num
    exact le_trans hN₀2 hn₀
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hn0le : (0 : ℝ) ≤ (n : ℝ) := hnpos.le

  -- Continuity and measurability helpers
  have hEcont : Continuous E := by
    show Continuous (fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have hScont : ∀ u : ℕ → ℝ, Continuous (S n u) := by
    intro u
    show Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t))
    refine continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul (hEcont.comp (by fun_prop))
  have harcs : MeasurableSet (arcs n) := by
    have heq : arcs n = ⋃ q : ℕ, ⋃ a : ℕ,
        ({t : ℝ | 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q} ∩
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}) := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, a1, a2, a3, a4, a5⟩
        exact ⟨q, a, ⟨a1, a2, a3, a4⟩, a5⟩
      · rintro ⟨q, a, ⟨a1, a2, a3, a4⟩, a5⟩
        exact ⟨q, a, a1, a2, a3, a4, a5⟩
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have hintC : ∀ {A : Set ℝ} {g : ℝ → ℂ}, MeasurableSet A → Continuous g →
      IntervalIntegrable (fun t => A.indicator g t) MeasureTheory.volume (0 : ℝ) 1 := by
    intro A g hA hg
    have hi := hg.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact hi.indicator hA
  have hintR : ∀ {A : Set ℝ} {g : ℝ → ℝ}, MeasurableSet A → Continuous g →
      IntervalIntegrable (fun t => A.indicator g t) MeasureTheory.volume (0 : ℝ) 1 := by
    intro A g hA hg
    have hi := hg.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact hi.indicator hA

  -- Properties of L, K, τ, rest, clean
  have hLpos : (0 : ℝ) < (L n : ℝ) := by
    have h1 : (0 : ℕ) < L n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact Nat.cast_pos.mpr h1
  have hKcont : Continuous (K n) := by
    show Continuous (fun t : ℝ =>
      (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ))
    refine (continuous_finsetSum _ fun j _ => ?_).div continuous_const fun _ => hLpos.ne'
    exact Real.continuous_cos.comp (by fun_prop)
  have hKle : ∀ t : ℝ, K n t ≤ 1 := by
    intro t
    show (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ) ≤ 1
    rw [div_le_iff₀ hLpos]
    calc ∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)
        ≤ ∑ _j ∈ Finset.range (L n), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Real.cos_le_one _
      _ = 1 * (L n : ℝ) := by simp
  have hKge : ∀ t : ℝ, -(1 : ℝ) ≤ K n t := by
    intro t
    show -(1 : ℝ) ≤ (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)
    rw [le_div_iff₀ hLpos]
    calc -(1 : ℝ) * (L n : ℝ)
        = ∑ _j ∈ Finset.range (L n), (-(1 : ℝ)) := by simp
      _ ≤ ∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) :=
          Finset.sum_le_sum fun _ _ => Real.neg_one_le_cos _
  have hτpos : 0 < τ n := by
    dsimp only [τ]
    positivity
  have hτhalf : τ n ≤ 1 / 2 := by
    dsimp only [τ]
    have hden : (2 : ℝ) ≤ 2304 * (1 + (Real.log (n : ℝ)) ^ 2) := by
      have hsq : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

  let lam : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k
  let rest : ℝ → ℝ := fun t => 1 - K n t - small n t
  let clean : ℝ → ℝ := fun t => 1 - min (K n t) (1 / 2) - τ n
  let d : ℝ → ℝ := fun t => clean t - rest t

  have hsmall_eq : ∀ t : ℝ, small n t = min (τ n) (1 - K n t) := by
    intro t
    dsimp only [small]
    have h0 : 0 ≤ 1 - K n t := by linarith [hKle t]
    have hm : 0 ≤ min (τ n) (1 - K n t) := le_min hτpos.le h0
    exact max_eq_right (by linarith)
  have hrest_nonneg : ∀ t : ℝ, 0 ≤ rest t := by
    intro t
    dsimp only [rest]
    rw [hsmall_eq t]
    have : min (τ n) (1 - K n t) ≤ 1 - K n t := min_le_right _ _
    linarith
  have hrest_le_two : ∀ t : ℝ, rest t ≤ 2 := by
    intro t
    dsimp only [rest]
    rw [hsmall_eq t]
    have h0 : 0 ≤ min (τ n) (1 - K n t) := le_min hτpos.le (by linarith [hKle t])
    linarith [hKge t]

  have hrest_cont : Continuous rest := by
    dsimp only [rest, small]
    exact (continuous_const.sub hKcont).sub
      (continuous_const.max (continuous_const.min (continuous_const.sub hKcont)))
  have hclean_cont : Continuous clean := by
    dsimp only [clean]
    exact (continuous_const.sub (hKcont.min continuous_const)).sub continuous_const
  have hd_cont : Continuous d := hclean_cont.sub hrest_cont

  have hEnorm : ∀ t : ℝ, ‖E (-(n : ℝ) * t)‖ = 1 := by
    intro t
    show ‖Complex.exp (((2 * Real.pi * (-(n : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _

  -- Step 1: Spectral transfer from high n to vonMangoldt on rest
  let Fh : ℝ → ℂ := fun t => (arcs n)ᶜ.indicator
    (fun u => (rest u : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)) t
  let Fl_rest : ℝ → ℂ := fun t => (arcs n)ᶜ.indicator
    (fun u => (rest u : ℂ) * S n lam u * S n lam u * E (-(n : ℝ) * u)) t
  let Fl_clean : ℝ → ℂ := fun t => (arcs n)ᶜ.indicator
    (fun u => (clean u : ℂ) * S n lam u * S n lam u * E (-(n : ℝ) * u)) t
  let Fl_d : ℝ → ℂ := fun t => (arcs n)ᶜ.indicator
    (fun u => (d u : ℂ) * S n lam u * S n lam u * E (-(n : ℝ) * u)) t

  have hFh_int : IntervalIntegrable Fh MeasureTheory.volume (0 : ℝ) 1 :=
    hintC harcs.compl ((((Complex.continuous_ofReal.comp hrest_cont).mul (hScont (high n))).mul
      (hScont (high n))).mul (hEcont.comp (continuous_const.mul continuous_id)))
  have hFl_rest_int : IntervalIntegrable Fl_rest MeasureTheory.volume (0 : ℝ) 1 :=
    hintC harcs.compl ((((Complex.continuous_ofReal.comp hrest_cont).mul (hScont lam)).mul
      (hScont lam)).mul (hEcont.comp (continuous_const.mul continuous_id)))
  have hFl_clean_int : IntervalIntegrable Fl_clean MeasureTheory.volume (0 : ℝ) 1 :=
    hintC harcs.compl ((((Complex.continuous_ofReal.comp hclean_cont).mul (hScont lam)).mul
      (hScont lam)).mul (hEcont.comp (continuous_const.mul continuous_id)))
  have hFl_d_int : IntervalIntegrable Fl_d MeasureTheory.volume (0 : ℝ) 1 :=
    hintC harcs.compl ((((Complex.continuous_ofReal.comp hd_cont).mul (hScont lam)).mul
      (hScont lam)).mul (hEcont.comp (continuous_const.mul continuous_id)))

  let M : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
  have hMpos : 0 < M := Real.rpow_pos_of_pos hnpos _
  let Dnorm : ℝ → ℝ := fun u => ‖S n lam u - S n (high n) u‖ ^ 2
  let Snorm : ℝ → ℝ := fun u => ‖S n (high n) u‖ ^ 2
  let Maj1 : ℝ → ℝ := fun u => 2 * (M + 1) * Dnorm u + (2 / M) * Snorm u

  have hDnorm_cont : Continuous Dnorm := ((hScont lam).sub (hScont (high n))).norm.pow 2
  have hSnorm_cont : Continuous Snorm := (hScont (high n)).norm.pow 2
  have hMaj1_cont : Continuous Maj1 :=
    (continuous_const.mul hDnorm_cont).add (continuous_const.mul hSnorm_cont)

  have hpoint1 : ∀ u : ℝ, ‖Fl_rest u - Fh u‖ ≤ Maj1 u := by
    intro u
    have hMaj_nn : 0 ≤ Maj1 u := by
      dsimp only [Maj1, Dnorm, Snorm]
      positivity
    by_cases hu : u ∈ (arcs n)ᶜ
    · dsimp only [Fl_rest, Fh]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      set z1 : ℂ := S n (high n) u
      set z2 : ℂ := S n lam u
      set dz : ℂ := z2 - z1
      have hfactor : (rest u : ℂ) * z2 * z2 * E (-(n : ℝ) * u) -
          (rest u : ℂ) * z1 * z1 * E (-(n : ℝ) * u) =
          (rest u : ℂ) * (2 * z1 * dz + dz * dz) * E (-(n : ℝ) * u) := by
        dsimp only [dz]
        ring
      rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hrest_nonneg u), hEnorm u, mul_one]
      have hquad : ‖2 * z1 * dz + dz * dz‖ ≤ (M + 1) * ‖dz‖ ^ 2 + (1 / M) * ‖z1‖ ^ 2 := by
        have htri : ‖2 * z1 * dz + dz * dz‖ ≤ 2 * ‖z1‖ * ‖dz‖ + ‖dz‖ ^ 2 := by
          calc ‖2 * z1 * dz + dz * dz‖
              ≤ ‖2 * z1 * dz‖ + ‖dz * dz‖ := norm_add_le _ _
            _ = 2 * ‖z1‖ * ‖dz‖ + ‖dz‖ ^ 2 := by
              simp only [norm_mul, Complex.norm_ofNat, sq]
        have hamgm : 2 * ‖z1‖ * ‖dz‖ ≤ M * ‖dz‖ ^ 2 + (1 / M) * ‖z1‖ ^ 2 := by
          have hsq : 0 ≤ (M * ‖dz‖ - ‖z1‖) ^ 2 / M := div_nonneg (sq_nonneg _) hMpos.le
          have hexp : (M * ‖dz‖ - ‖z1‖) ^ 2 / M =
              M * ‖dz‖ ^ 2 + (1 / M) * ‖z1‖ ^ 2 - 2 * ‖z1‖ * ‖dz‖ := by
            field_simp [hMpos.ne']
            ring
          linarith
        linarith
      calc rest u * ‖2 * z1 * dz + dz * dz‖
          ≤ 2 * ((M + 1) * ‖dz‖ ^ 2 + (1 / M) * ‖z1‖ ^ 2) :=
            mul_le_mul (hrest_le_two u) hquad (norm_nonneg _) (by norm_num)
        _ = Maj1 u := by
            dsimp only [Maj1, Dnorm, Snorm, dz, z1, z2]
            ring
    · dsimp only [Fl_rest, Fh]
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, sub_self, norm_zero]
      exact hMaj_nn

  have hMaj1_int :
      intervalIntegral Maj1 (0 : ℝ) 1 MeasureTheory.volume =
        2 * (M + 1) * intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume +
        (2 / M) * intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume := by
    have h1int : IntervalIntegrable (fun u => 2 * (M + 1) * Dnorm u) MeasureTheory.volume (0 : ℝ) 1 :=
      (continuous_const.mul hDnorm_cont).intervalIntegrable (0 : ℝ) 1
    have h2int : IntervalIntegrable (fun u => (2 / M) * Snorm u) MeasureTheory.volume (0 : ℝ) 1 :=
      (continuous_const.mul hSnorm_cont).intervalIntegrable (0 : ℝ) 1
    change intervalIntegral (fun u => (2 * (M + 1) * Dnorm u) + ((2 / M) * Snorm u))
      (0 : ℝ) 1 MeasureTheory.volume = _
    rw [intervalIntegral.integral_add h1int h2int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

  have hn12 : (268435456 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
    have hcast : ((268435456 : ℝ) ^ (12 : ℕ)) ≤ (n : ℝ) := by
      exact_mod_cast hn₀
    calc (268435456 : ℝ)
        = (((268435456 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)

  have hn6 : (268435456 : ℝ) ≤ M := by
    dsimp only [M]
    exact le_trans hn12 (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))

  have hDbound : intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    hN₁ n hn₁
  have hSbound : intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume ≤
      ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 :=
    Conjectures.Goldbach.BulkEnergyCap n hn2

  have hTermA : 2 * (M + 1) * intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume ≤
      (n : ℝ) / 46080 := by
    have hM1 : M + 1 ≤ 2 * M := by
      have : (1 : ℝ) ≤ M := le_trans (by norm_num) hn6
      linarith
    have h1 : 2 * (M + 1) * intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume ≤
        4 * (M * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      have hDnn : 0 ≤ intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume :=
        intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg _
      calc 2 * (M + 1) * intervalIntegral Dnorm (0 : ℝ) 1 MeasureTheory.volume
          ≤ 2 * (2 * M) * (n : ℝ) ^ (2 / 3 : ℝ) := by
            refine mul_le_mul ?_ hDbound hDnn (by positivity)
            linarith
        _ = 4 * (M * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    have hpow : M * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_add hnpos]
      norm_num
    have hsplit : M * (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_add hnpos]
      norm_num
    have hbig : (184320 : ℝ) ≤ M := le_trans (by norm_num) hn6
    have h56nn : 0 ≤ (n : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_nonneg hn0le _
    have h2 : 184320 * (n : ℝ) ^ (5 / 6 : ℝ) ≤ (n : ℝ) := by
      calc 184320 * (n : ℝ) ^ (5 / 6 : ℝ)
          ≤ M * (n : ℝ) ^ (5 / 6 : ℝ) := mul_le_mul_of_nonneg_right hbig h56nn
        _ = (n : ℝ) := hsplit
    rw [hpow] at h1
    linarith

  have hTermB : (2 / M) * intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume ≤
      (n : ℝ) / 46080 := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ 24 * (n : ℝ) ^ (1 / 24 : ℝ) := by
      have h := Real.log_le_rpow_div hn0le (by norm_num : (0 : ℝ) < 1 / 24)
      linarith
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 576 * (n : ℝ) ^ (1 / 12 : ℝ) := by
      have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (24 * (n : ℝ) ^ (1 / 24 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have h24 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0le]
        norm_num
      calc (Real.log (n : ℝ)) ^ 2
          ≤ 576 * ((n : ℝ) ^ (1 / 24 : ℝ)) ^ (2 : ℕ) := by linarith
        _ = 576 * (n : ℝ) ^ (1 / 12 : ℝ) := by rw [h24]
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hS1 : intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume ≤
        1152 * ((n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) := by
      calc intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume
          ≤ ((n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := hSbound
        _ ≤ (2 * (n : ℝ)) * (576 * (n : ℝ) ^ (1 / 12 : ℝ)) :=
            mul_le_mul hn1_le hlog_sq (sq_nonneg _) (by positivity)
        _ = 1152 * ((n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) := by ring
    have hS2 : (2 / M) * intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume ≤
        2304 * ((n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) / M) := by
      have h2M : 0 ≤ 2 / M := by positivity
      calc (2 / M) * intervalIntegral Snorm (0 : ℝ) 1 MeasureTheory.volume
          ≤ (2 / M) * (1152 * ((n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_left hS1 h2M
        _ = 2304 * ((n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) / M) := by ring
    have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) / M = (n : ℝ) ^ (11 / 12 : ℝ) := by
      dsimp only [M]
      have hnum : (n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) = (n : ℝ) ^ (13 / 12 : ℝ) := by
        calc (n : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 12) := (Real.rpow_add hnpos _ _).symm
          _ = (n : ℝ) ^ (13 / 12 : ℝ) := by norm_num
      rw [hnum, ← Real.rpow_sub hnpos]
      norm_num
    have hsplit : (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (11 / 12 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have hbig : (106168320 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := le_trans (by norm_num) hn12
    have h11nn : 0 ≤ (n : ℝ) ^ (11 / 12 : ℝ) := Real.rpow_nonneg hn0le _
    have h3 : 106168320 * (n : ℝ) ^ (11 / 12 : ℝ) ≤ (n : ℝ) := by
      calc 106168320 * (n : ℝ) ^ (11 / 12 : ℝ)
          ≤ (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (11 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_right hbig h11nn
        _ = (n : ℝ) := hsplit
    rw [hpow] at hS2
    linarith

  have hstep1_norm :
      ‖intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume -
          intervalIntegral Fh (0 : ℝ) 1 MeasureTheory.volume‖ ≤ (n : ℝ) / 23040 := by
    rw [← intervalIntegral.integral_sub hFl_rest_int hFh_int]
    calc ‖intervalIntegral (fun u => Fl_rest u - Fh u) (0 : ℝ) 1 MeasureTheory.volume‖
        ≤ intervalIntegral Maj1 (0 : ℝ) 1 MeasureTheory.volume := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          · exact Filter.Eventually.of_forall fun u _ => hpoint1 u
          · exact hMaj1_cont.intervalIntegrable (0 : ℝ) 1
      _ ≤ (n : ℝ) / 23040 := by
          rw [hMaj1_int]
          linarith [hTermA, hTermB]

  have hstep1_re :
      (intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume).re - (n : ℝ) / 23040 ≤
        J n rest := by
    have hJeq : J n rest = (intervalIntegral Fh (0 : ℝ) 1 MeasureTheory.volume).re := rfl
    rw [hJeq]
    have hre := Complex.re_le_norm
      (intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume -
        intervalIntegral Fh (0 : ℝ) 1 MeasureTheory.volume)
    rw [Complex.sub_re] at hre
    linarith [hre, hstep1_norm]

  -- Step 2: Resonant cap transfer from Fl_clean to Fl_rest
  let Bset : Set ℝ := {t : ℝ | t ∉ arcs n ∧ (1 : ℝ) / 2 < K n t}
  have hBmeas : MeasurableSet Bset := by
    have heq : Bset = (arcs n)ᶜ ∩ {t : ℝ | (1 : ℝ) / 2 < K n t} := by
      ext t
      exact Iff.rfl
    rw [heq]
    exact harcs.compl.inter (measurableSet_lt measurable_const hKcont.measurable)

  let G : ℝ → ℝ := Bset.indicator (fun u => (1 / 2 : ℝ) * ‖S n lam u‖ ^ 2)
  have hGint : IntervalIntegrable G MeasureTheory.volume (0 : ℝ) 1 :=
    hintR hBmeas (continuous_const.mul ((hScont lam).norm.pow 2))

  have hd_zero : ∀ u : ℝ, K n u ≤ 1 / 2 → d u = 0 := by
    intro u hu
    dsimp only [d, clean, rest]
    rw [hsmall_eq u, min_eq_left hu, min_eq_left (by linarith [hτhalf, hu])]
    ring

  have hd_bounds : ∀ u : ℝ, 1 / 2 < K n u → 0 ≤ d u ∧ d u ≤ 1 / 2 := by
    intro u hu
    dsimp only [d, clean, rest]
    rw [hsmall_eq u, min_eq_right hu.le]
    by_cases hτc : τ n ≤ 1 - K n u
    · rw [min_eq_left hτc]
      constructor <;> linarith [hKle u]
    · rw [min_eq_right (le_of_not_ge hτc)]
      constructor <;> linarith [hτpos, hτhalf]

  have hFl_sub_pt : ∀ u : ℝ, Fl_clean u - Fl_rest u = Fl_d u := by
    intro u
    dsimp only [Fl_clean, Fl_rest, Fl_d]
    by_cases hu : u ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      have hd_cast : (d u : ℂ) = (clean u : ℂ) - (rest u : ℂ) := by
        dsimp only [d]
        push_cast
        ring
      rw [hd_cast]
      ring
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      simp

  have hpoint2 : ∀ u : ℝ, ‖Fl_d u‖ ≤ G u := by
    intro u
    dsimp only [Fl_d, G]
    by_cases hB : u ∈ Bset
    · have hu : u ∈ (arcs n)ᶜ := hB.1
      have hKu : 1 / 2 < K n u := hB.2
      obtain ⟨hd0, hd12⟩ := hd_bounds u hKu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hB]
      have hnorm : ‖(d u : ℂ) * S n lam u * S n lam u * E (-(n : ℝ) * u)‖ =
          |d u| * ‖S n lam u‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hEnorm u]
        ring
      rw [hnorm, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_right hd12 (sq_nonneg _)
    · by_cases hu : u ∈ (arcs n)ᶜ
      · have hKu : K n u ≤ 1 / 2 := by
          by_contra hc
          exact hB ⟨hu, lt_of_not_ge hc⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_notMem hB, hd_zero u hKu]
        simp
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hB]
        simp

  have hGval : intervalIntegral G (0 : ℝ) 1 MeasureTheory.volume =
      (1 / 2 : ℝ) * intervalIntegral (Bset.indicator (fun u => ‖S n lam u‖ ^ 2))
        (0 : ℝ) 1 MeasureTheory.volume := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show Bset.indicator (fun x => (1 / 2 : ℝ) * ‖S n lam x‖ ^ 2) u =
      (1 / 2 : ℝ) * Bset.indicator (fun x => ‖S n lam x‖ ^ 2) u
    by_cases hB : u ∈ Bset
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
    · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
      ring

  have hstep2_norm :
      ‖intervalIntegral Fl_clean (0 : ℝ) 1 MeasureTheory.volume -
          intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume‖ ≤ (n : ℝ) / 1280 := by
    have heq : intervalIntegral Fl_clean (0 : ℝ) 1 MeasureTheory.volume -
        intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral Fl_d (0 : ℝ) 1 MeasureTheory.volume := by
      rw [← intervalIntegral.integral_sub hFl_clean_int hFl_rest_int]
      exact intervalIntegral.integral_congr fun u _ => hFl_sub_pt u
    rw [heq]
    have hleG : ‖intervalIntegral Fl_d (0 : ℝ) 1 MeasureTheory.volume‖ ≤
        intervalIntegral G (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · exact Filter.Eventually.of_forall fun u _ => hpoint2 u
      · exact hGint
    have hres_energy : intervalIntegral (Bset.indicator (fun u => ‖S n lam u‖ ^ 2))
        (0 : ℝ) 1 MeasureTheory.volume ≤ (n : ℝ) / 640 := hN₂ n hn₂ heven
    rw [hGval] at hleG
    linarith [hleG, hres_energy]

  have hstep2_re :
      (intervalIntegral Fl_clean (0 : ℝ) 1 MeasureTheory.volume).re - (n : ℝ) / 1280 ≤
        (intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume).re := by
    have hre := Complex.re_le_norm
      (intervalIntegral Fl_clean (0 : ℝ) 1 MeasureTheory.volume -
        intervalIntegral Fl_rest (0 : ℝ) 1 MeasureTheory.volume)
    rw [Complex.sub_re] at hre
    linarith [hre, hstep2_norm]

  have hstep3_re :
      -(n : ℝ) / 23040 ≤ (intervalIntegral Fl_clean (0 : ℝ) 1 MeasureTheory.volume).re :=
    hN₃ n hn₃ heven

  linarith [hstep1_re, hstep2_re, hstep3_re]
