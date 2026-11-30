import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

-- child 1 zh: 在 [10^12, 10^19] 上证明带符号 Chebyshev theta 平方根界：t - (5/2)√t ≤ θ(t) ≤ t + (1/4)√t。
-- child 1 en: Prove the signed square-root Chebyshev theta bounds t - (5/2) sqrt(t) <= theta(t) <= t + (1/4) sqrt(t) on [10^12, 10^19].
-- child 2 zh: 在过渡区间 10^19 ≤ k 且 log k ≤ 3000 上证明更紧的 Mertens 倒数素数和上界，余项 15e-7 / log k。
-- child 2 en: Prove the sharper Mertens reciprocal-prime upper bound with error 15e-7 / log k on the transition range 10^19 <= k and log k <= 3000.
-- child 3 zh: 在远尾区间 log k > 3000 上证明 Mertens 倒数素数和上界，余项 6836e-9 / log k。
-- child 3 en: Prove the Mertens reciprocal-prime upper bound with error 6836e-9 / log k on the far tail log k > 3000.

theorem Conjectures.Cuts.Cut4f85cc240b77f247806630b1
    (hButhe :
      ∀ t : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ t → t ≤ (10 : ℝ) ^ (19 : ℕ) →
        t - (5 / 2 : ℝ) * Real.sqrt t ≤ Chebyshev.theta t ∧
        Chebyshev.theta t ≤ t + (1 / 4 : ℝ) * Real.sqrt t)
    (hTransition :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ k : ℕ, (10 : ℕ) ^ (19 : ℕ) ≤ k → Real.log (k : ℝ) ≤ (3000 : ℝ) →
        ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log (k : ℝ)) + M0 + (15e-7 : ℝ) / Real.log (k : ℝ))
    (hFarTail :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ k : ℕ, (3000 : ℝ) < Real.log (k : ℝ) →
        ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log (k : ℝ)) + M0 + (6836e-9 : ℝ) / Real.log (k : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) := by
  have theta_eq_chebyshev : ∀ t : ℝ, GoldbachMertensSum.theta t = Chebyshev.theta t := by
    intro t
    rw [GoldbachMertensSum.theta, Chebyshev.theta_eq_sum_Icc]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  have sum_range_sub_eq_Ioc : ∀ k N : ℕ, k ≤ N →
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ (Finset.Ioc k N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro k N hkN
    have hunion :
        (Finset.range (N + 1)).filter Nat.Prime =
          (Finset.range (k + 1)).filter Nat.Prime ∪ (Finset.Ioc k N).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · intro h
        by_cases hpk : p < k + 1
        · exact Or.inl ⟨hpk, h.2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, h.2⟩
      · intro h
        exact h.elim (fun h1 => ⟨by omega, h1.2⟩) (fun h2 => ⟨by omega, h2.2⟩)
    have hdisj :
        Disjoint ((Finset.range (k + 1)).filter Nat.Prime) ((Finset.Ioc k N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  have inv_mul_sqrt_hasDerivAt : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun x : ℝ => (-2 : ℝ) / Real.sqrt x) (1 / (t * Real.sqrt t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hd := (hasDerivAt_const t (-2 : ℝ)).div (Real.hasDerivAt_sqrt ht0) hs
    convert hd using 1
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht0, hs]
    rw [hsq]
    ring
  have inv_mul_sqrt_continuousOn : ∀ {a b : ℝ}, 0 < a →
      ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.sqrt t)) (Set.Icc a b) := by
    intro a b ha t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hden : t * Real.sqrt t ≠ 0 := mul_ne_zero htpos.ne' (Real.sqrt_pos.mpr htpos).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have inv_mul_sqrt_integral : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ t in a..b, (1 : ℝ) / (t * Real.sqrt t)) = 2 / Real.sqrt a - 2 / Real.sqrt b := by
    intro a b ha hab
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => (-2 : ℝ) / Real.sqrt x) (1 / (t * Real.sqrt t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact inv_mul_sqrt_hasDerivAt (lt_of_lt_of_le ha ht.1)
    have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.sqrt t)) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact inv_mul_sqrt_continuousOn ha
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have sqrt_mul_g_continuousOn : ∀ {a b : ℝ}, 2 ≤ a →
      ContinuousOn (fun t : ℝ => Real.sqrt t * GoldbachMertensSum.g t) (Set.Icc a b) := by
    intro a b ha
    exact Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn ha)
  have sqrt_mul_g_integral_le : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      (∫ t in a..b, Real.sqrt t * GoldbachMertensSum.g t) ≤
        (1 / Real.log a + 1 / (Real.log a) ^ 2) * (2 / Real.sqrt a) := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have hloga : 0 < Real.log a := Real.log_pos (by linarith)
    let c : ℝ := 1 / Real.log a + 1 / (Real.log a) ^ 2
    have hIntL : IntervalIntegrable (fun t : ℝ => Real.sqrt t * GoldbachMertensSum.g t) MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (sqrt_mul_g_continuousOn ha)
    have hIntR : IntervalIntegrable (fun t : ℝ => c * (1 / (t * Real.sqrt t))) MeasureTheory.volume a b :=
      (ContinuousOn.intervalIntegrable_of_Icc hab (inv_mul_sqrt_continuousOn ha0)).const_mul c
    have hmono :
        (∫ t in a..b, Real.sqrt t * GoldbachMertensSum.g t) ≤
          ∫ t in a..b, c * (1 / (t * Real.sqrt t)) := by
      apply intervalIntegral.integral_mono_on hab hIntL hIntR
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have hlogt : Real.log a ≤ Real.log t := Real.log_le_log ha0 ht.1
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hloga hlogt
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hrewrite :
          Real.sqrt t * GoldbachMertensSum.g t =
            (1 / Real.log t + 1 / (Real.log t) ^ 2) * (1 / (t * Real.sqrt t)) := by
        unfold GoldbachMertensSum.g
        field_simp [ht0.ne', hlogt_pos.ne', hs]
        rw [hsq]
      rw [hrewrite]
      have h1 : 1 / Real.log t ≤ 1 / Real.log a := one_div_le_one_div_of_le hloga hlogt
      have h2 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log a) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hloga) (sq_le_sq' (by linarith) hlogt)
      have hfac : 1 / Real.log t + 1 / (Real.log t) ^ 2 ≤ c := by dsimp [c]; linarith
      exact mul_le_mul_of_nonneg_right hfac (by positivity)
    have heval :
        (∫ t in a..b, c * (1 / (t * Real.sqrt t))) = c * (2 / Real.sqrt a - 2 / Real.sqrt b) := by
      rw [intervalIntegral.integral_const_mul, inv_mul_sqrt_integral ha0 hab]
    have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
    have hb_nonneg : 0 ≤ 2 / Real.sqrt b := by positivity
    calc
      (∫ t in a..b, Real.sqrt t * GoldbachMertensSum.g t)
        ≤ c * (2 / Real.sqrt a - 2 / Real.sqrt b) := heval ▸ hmono
      _ ≤ c * (2 / Real.sqrt a) := by nlinarith
  have signed_abel_upper : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      (∀ t ∈ Set.Icc a b, t - (5 / 2 : ℝ) * Real.sqrt t ≤ Chebyshev.theta t) →
      (Chebyshev.theta a ≤ a + (1 / 4 : ℝ) * Real.sqrt a) →
      (Real.log (Real.log b) - Real.log (Real.log a)) -
        (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (5 / 2 : ℝ) / (Real.sqrt b * Real.log b) +
          (1 / 4 : ℝ) / (Real.sqrt a * Real.log a) +
          (5 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
    intro a b ha hab hlo hhi_a
    let θ := GoldbachMertensSum.theta
    let w := GoldbachMertensSum.w
    let g := GoldbachMertensSum.g
    have hAbel :
        (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
          θ b * w b - θ a * w a + ∫ t in a..b, θ t * g t :=
      GoldbachMertensSum.abel_reciprocal_sum ha hab
    have hSmooth :
        b * w b - a * w a + (∫ t in a..b, t * g t) =
          Real.log (Real.log b) - Real.log (Real.log a) :=
      GoldbachMertensSmooth.baseline ha hab
    have hThetaInt : IntervalIntegrable (fun t => θ t * g t) MeasureTheory.volume a b :=
      GoldbachMertensSum.theta_mul_g_integrable ha hab
    have hIdInt : IntervalIntegrable (fun t => t * g t) MeasureTheory.volume a b :=
      GoldbachMertensSmooth.baseline_integrable ha hab
    have hSubInt :
        (∫ t in a..b, (t - θ t) * g t) =
          (∫ t in a..b, t * g t) - (∫ t in a..b, θ t * g t) := by
      simp only [sub_mul]
      exact intervalIntegral.integral_sub hIdInt hThetaInt
    have hIdentity :
        (Real.log (Real.log b) - Real.log (Real.log a)) -
          (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
          (b - θ b) * w b + (θ a - a) * w a + ∫ t in a..b, (t - θ t) * g t := by
      rw [hAbel, ← hSmooth, hSubInt]
      ring
    rw [hIdentity]
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hloga : 0 < Real.log a := Real.log_pos (by linarith)
    have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
    have hwa : 0 ≤ w a := by unfold w GoldbachMertensSum.w; positivity
    have hwb : 0 ≤ w b := by unfold w GoldbachMertensSum.w; positivity
    have hEndB : (b - θ b) * w b ≤ (5 / 2 : ℝ) / (Real.sqrt b * Real.log b) := by
      have hθb : b - (5 / 2 : ℝ) * Real.sqrt b ≤ θ b := by
        rw [show θ b = Chebyshev.theta b from theta_eq_chebyshev b]
        exact hlo b ⟨hab, le_rfl⟩
      have hdiff : b - θ b ≤ (5 / 2 : ℝ) * Real.sqrt b := by linarith
      have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
      calc
        (b - θ b) * w b ≤ ((5 / 2 : ℝ) * Real.sqrt b) * w b :=
          mul_le_mul_of_nonneg_right hdiff hwb
        _ = (5 / 2 : ℝ) / (Real.sqrt b * Real.log b) := by
          unfold w GoldbachMertensSum.w
          field_simp [hb0.ne', hlogb.ne', hsb]
          rw [Real.sq_sqrt hb0.le]
    have hEndA : (θ a - a) * w a ≤ (1 / 4 : ℝ) / (Real.sqrt a * Real.log a) := by
      have hθa : θ a ≤ a + (1 / 4 : ℝ) * Real.sqrt a := by
        rw [show θ a = Chebyshev.theta a from theta_eq_chebyshev a]
        exact hhi_a
      have hdiff : θ a - a ≤ (1 / 4 : ℝ) * Real.sqrt a := by linarith
      have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
      calc
        (θ a - a) * w a ≤ ((1 / 4 : ℝ) * Real.sqrt a) * w a :=
          mul_le_mul_of_nonneg_right hdiff hwa
        _ = (1 / 4 : ℝ) / (Real.sqrt a * Real.log a) := by
          unfold w GoldbachMertensSum.w
          field_simp [ha0.ne', hloga.ne', hsa]
          rw [Real.sq_sqrt ha0.le]
    have hIntBound :
        (∫ t in a..b, (t - θ t) * g t) ≤
          (5 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
      have hL : IntervalIntegrable (fun t => (t - θ t) * g t) MeasureTheory.volume a b := by
        simpa only [sub_mul] using hIdInt.sub hThetaInt
      have hR : IntervalIntegrable (fun t => (5 / 2 : ℝ) * (Real.sqrt t * g t)) MeasureTheory.volume a b :=
        (ContinuousOn.intervalIntegrable_of_Icc hab (sqrt_mul_g_continuousOn ha)).const_mul (5 / 2 : ℝ)
      have h1 :
          (∫ t in a..b, (t - θ t) * g t) ≤
            ∫ t in a..b, (5 / 2 : ℝ) * (Real.sqrt t * g t) := by
        apply intervalIntegral.integral_mono_on hab hL hR
        intro t ht
        have ht2 : 2 ≤ t := ha.trans ht.1
        have hgt : 0 ≤ g t := by
          unfold g GoldbachMertensSum.g
          have hlt : 0 < Real.log t := Real.log_pos (by linarith)
          positivity
        have hθt : t - (5 / 2 : ℝ) * Real.sqrt t ≤ θ t := by
          rw [show θ t = Chebyshev.theta t from theta_eq_chebyshev t]
          exact hlo t ht
        have hdiff : t - θ t ≤ (5 / 2 : ℝ) * Real.sqrt t := by linarith
        calc
          (t - θ t) * g t ≤ ((5 / 2 : ℝ) * Real.sqrt t) * g t :=
            mul_le_mul_of_nonneg_right hdiff hgt
          _ = (5 / 2 : ℝ) * (Real.sqrt t * g t) := by ring
      have h2 :
          (∫ t in a..b, (5 / 2 : ℝ) * (Real.sqrt t * g t)) ≤
            (5 / 2 : ℝ) * ((1 / Real.log a + 1 / (Real.log a) ^ 2) * (2 / Real.sqrt a)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (sqrt_mul_g_integral_le ha hab) (by norm_num)
      have h3 :
          (5 / 2 : ℝ) * ((1 / Real.log a + 1 / (Real.log a) ^ 2) * (2 / Real.sqrt a)) =
            (5 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
        ring
      linarith
    linarith
  have log_ten_pow_twelve_gt_27 : (27 : ℝ) < Real.log ((10 : ℝ) ^ (12 : ℕ)) := by
    have hpow : (2 : ℝ) ^ (39 : ℕ) ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog : Real.log ((2 : ℝ) ^ (39 : ℕ)) ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h2 := Real.log_two_gt_d9
    norm_num at hlog ⊢
    linarith
  have log_ten_pow_nineteen_le_3000 : Real.log ((10 : ℝ) ^ (19 : ℕ)) ≤ (3000 : ℝ) := by
    rw [Real.log_pow]
    have h10 : Real.log (10 : ℝ) ≤ (10 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h10 ⊢
    linarith
  dsimp only at hTransition hFarTail ⊢
  intro k hk12
  let M0 : ℝ := Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
  let S : ℕ → ℝ := fun n => ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  change S k ≤ Real.log (Real.log (k : ℝ)) + M0 + (6836e-9 : ℝ) / Real.log (k : ℝ)
  by_cases hfar : (3000 : ℝ) < Real.log (k : ℝ)
  · exact hFarTail k hfar
  · push Not at hfar
    by_cases hge19 : (10 : ℕ) ^ (19 : ℕ) ≤ k
    · have ht := hTransition k hge19 hfar
      have hlogk_pos : 0 < Real.log (k : ℝ) := by
        have hk1 : (1 : ℝ) < (k : ℝ) := by
          have : (1 : ℕ) < k := by omega
          exact_mod_cast this
        exact Real.log_pos hk1
      have hdiv : (15e-7 : ℝ) / Real.log (k : ℝ) ≤ (6836e-9 : ℝ) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hlogk_pos.le
      linarith only [ht, hdiv]
    · push Not at hge19
      let N : ℕ := (10 : ℕ) ^ (19 : ℕ)
      have hkN : k ≤ N := le_of_lt hge19
      have ha12 : (10 : ℝ) ^ (12 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk12
      have ha2 : (2 : ℝ) ≤ (k : ℝ) := le_trans (by norm_num) ha12
      have hab : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      have hNreal : (N : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by dsimp [N]; norm_num
      have hlogN_le : Real.log (N : ℝ) ≤ (3000 : ℝ) := by
        rw [hNreal]
        exact log_ten_pow_nineteen_le_3000
      have hSN : S N ≤ Real.log (Real.log (N : ℝ)) + M0 + (15e-7 : ℝ) / Real.log (N : ℝ) :=
        hTransition N le_rfl hlogN_le
      have hlo : ∀ t ∈ Set.Icc (k : ℝ) (N : ℝ),
          t - (5 / 2 : ℝ) * Real.sqrt t ≤ Chebyshev.theta t := by
        intro t ht
        exact (hButhe t (ha12.trans ht.1) (ht.2.trans_eq hNreal)).1
      have hhi_a : Chebyshev.theta (k : ℝ) ≤ (k : ℝ) + (1 / 4 : ℝ) * Real.sqrt (k : ℝ) :=
        (hButhe (k : ℝ) ha12 (hab.trans_eq hNreal)).2
      have hAbel := signed_abel_upper ha2 hab hlo hhi_a
      rw [Nat.floor_natCast, Nat.floor_natCast] at hAbel
      have hSub := sum_range_sub_eq_Ioc k N hkN
      change S N - S k = _ at hSub
      have hlogk_gt27 : (27 : ℝ) < Real.log (k : ℝ) := by
        have h12 : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by positivity) ha12
        linarith only [log_ten_pow_twelve_gt_27, h12]
      have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
      have hlogN_pos : 0 < Real.log (N : ℝ) := by
        have : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hab
        linarith
      have hsqrtN : (10 : ℝ) ^ (9 : ℕ) ≤ Real.sqrt (N : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        rw [hNreal]
        norm_num
      have hComb :
          S k ≤ Real.log (Real.log (k : ℝ)) + M0 +
            ((15e-7 : ℝ) / Real.log (N : ℝ) +
              (5 / 2 : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
              (1 / 4 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) +
              (5 : ℝ) * (1 / Real.log (k : ℝ) + 1 / (Real.log (k : ℝ)) ^ 2) / Real.sqrt (k : ℝ)) := by
        linarith only [hSN, hAbel, hSub]
      have hinvlog_sq :
          (1 / Real.log (k : ℝ) + 1 / (Real.log (k : ℝ)) ^ 2) ≤ (28 / 27 : ℝ) / Real.log (k : ℝ) := by
        have h1 : 1 / (Real.log (k : ℝ)) ^ 2 ≤ (1 / 27 : ℝ) / Real.log (k : ℝ) := by
          rw [sq, div_le_div_iff₀ (mul_pos hlogk_pos hlogk_pos) hlogk_pos]
          nlinarith only [hlogk_gt27, hlogk_pos]
        linarith only [h1,
          show 1 / Real.log (k : ℝ) + (1 / 27 : ℝ) / Real.log (k : ℝ) = (28 / 27 : ℝ) / Real.log (k : ℝ) by ring]
      have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have h5term :
          (5 : ℝ) * (1 / Real.log (k : ℝ) + 1 / (Real.log (k : ℝ)) ^ 2) / Real.sqrt (k : ℝ) ≤
            (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
        calc
          (5 : ℝ) * (1 / Real.log (k : ℝ) + 1 / (Real.log (k : ℝ)) ^ 2) / Real.sqrt (k : ℝ)
            ≤ (5 : ℝ) * ((28 / 27 : ℝ) / Real.log (k : ℝ)) / Real.sqrt (k : ℝ) := by
              gcongr
          _ = (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by ring
      have hsqrtN_term :
          (5 / 2 : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
            ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (N : ℝ) := by
        calc
          (5 / 2 : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ))
            ≤ (5 / 2 : ℝ) / ((10 : ℝ) ^ (9 : ℕ) * Real.log (N : ℝ)) := by gcongr
          _ = ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (N : ℝ) := by ring
      by_cases hk14 : k ≤ (10 : ℕ) ^ (14 : ℕ)
      · have hk14r : (k : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := by exact_mod_cast hk14
        have hlog10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
        have hlogk_le14 : Real.log (k : ℝ) ≤ (14 : ℝ) * Real.log (10 : ℝ) := by
          have h := Real.log_le_log (by linarith) hk14r
          simpa [Real.log_pow] using h
        have hlogN_eq : Real.log (N : ℝ) = (19 : ℝ) * Real.log (10 : ℝ) := by
          rw [hNreal, Real.log_pow]
          norm_num
        have hlog_ratio : 1 / Real.log (N : ℝ) ≤ (14 / 19 : ℝ) / Real.log (k : ℝ) := by
          rw [div_le_div_iff₀ hlogN_pos hlogk_pos, hlogN_eq]
          nlinarith only [hlogk_le14, hlogk_pos, hlog10_pos]
        have hsqrtk : (10 : ℝ) ^ (6 : ℕ) ≤ Real.sqrt (k : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          linarith [ha12, (show ((10 : ℝ) ^ (6 : ℕ)) ^ 2 = (10 : ℝ) ^ (12 : ℕ) by norm_num)]
        have h1_term : (15e-7 : ℝ) / Real.log (N : ℝ) ≤ (15e-7 * (14 / 19) : ℝ) / Real.log (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_ratio (by norm_num : (0 : ℝ) ≤ 15e-7)
          linarith [show (15e-7 : ℝ) * (1 / Real.log (N : ℝ)) = (15e-7 : ℝ) / Real.log (N : ℝ) by ring,
            show (15e-7 : ℝ) * ((14 / 19 : ℝ) / Real.log (k : ℝ)) = (15e-7 * (14 / 19) : ℝ) / Real.log (k : ℝ) by ring]
        have h2_term :
            (5 / 2 : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
              (((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ)) / Real.log (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_ratio (by positivity : (0 : ℝ) ≤ (5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ))
          have eq1 : ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (1 / Real.log (N : ℝ)) =
              ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (N : ℝ) := by ring
          have eq2 : ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * ((14 / 19 : ℝ) / Real.log (k : ℝ)) =
              (((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ)) / Real.log (k : ℝ) := by ring
          linarith
        have h3_term :
            (1 / 4 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) := by
          calc
            (1 / 4 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ))
              ≤ (1 / 4 : ℝ) / ((10 : ℝ) ^ (6 : ℕ) * Real.log (k : ℝ)) := by gcongr
            _ = ((1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) := by ring
        have h4_term :
            (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) := by
          calc
            (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ))
              ≤ (140 / 27 : ℝ) / ((10 : ℝ) ^ (6 : ℕ) * Real.log (k : ℝ)) := by gcongr
            _ = ((140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) := by ring
        have hsum_const :
            (15e-7 * (14 / 19) : ℝ) + ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ) +
              (1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ) + (140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ) ≤ (6836e-9 : ℝ) := by
          norm_num
        have hfinal :
            (15e-7 * (14 / 19) : ℝ) / Real.log (k : ℝ) +
              (((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ)) / Real.log (k : ℝ) +
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) +
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) ≤
              (6836e-9 : ℝ) / Real.log (k : ℝ) := by
          have := div_le_div_of_nonneg_right hsum_const hlogk_pos.le
          linarith [show ((15e-7 * (14 / 19) : ℝ) + ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ) +
              (1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ) + (140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) =
            (15e-7 * (14 / 19) : ℝ) / Real.log (k : ℝ) +
              (((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) * (14 / 19 : ℝ)) / Real.log (k : ℝ) +
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) +
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) / Real.log (k : ℝ) by ring]
        linarith only [hComb, h5term, h1_term, h2_term, h3_term, h4_term, hfinal]
      · push Not at hk14
        have hk14r : (10 : ℝ) ^ (14 : ℕ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hk14
        have hsqrtk : (10 : ℝ) ^ (7 : ℕ) ≤ Real.sqrt (k : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          linarith [hk14r, (show ((10 : ℝ) ^ (7 : ℕ)) ^ 2 = (10 : ℝ) ^ (14 : ℕ) by norm_num)]
        have hlog_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hab
        have h1_term : (15e-7 : ℝ) / Real.log (N : ℝ) ≤ (15e-7 : ℝ) / Real.log (k : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogk_pos hlog_le
        have h2_term :
            (5 / 2 : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
              ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (k : ℝ) := by
          have h := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ))
            hlogk_pos hlog_le
          linarith only [hsqrtN_term, h]
        have h3_term :
            (1 / 4 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) := by
          calc
            (1 / 4 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ))
              ≤ (1 / 4 : ℝ) / ((10 : ℝ) ^ (7 : ℕ) * Real.log (k : ℝ)) := by gcongr
            _ = ((1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) := by ring
        have h4_term :
            (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) := by
          calc
            (140 / 27 : ℝ) / (Real.sqrt (k : ℝ) * Real.log (k : ℝ))
              ≤ (140 / 27 : ℝ) / ((10 : ℝ) ^ (7 : ℕ) * Real.log (k : ℝ)) := by gcongr
            _ = ((140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) := by ring
        have hsum_const :
            (15e-7 : ℝ) + (5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ) +
              (1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ) + (140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ) ≤ (6836e-9 : ℝ) := by
          norm_num
        have hfinal :
            (15e-7 : ℝ) / Real.log (k : ℝ) +
              ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (k : ℝ) +
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) +
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) ≤
              (6836e-9 : ℝ) / Real.log (k : ℝ) := by
          have := div_le_div_of_nonneg_right hsum_const hlogk_pos.le
          linarith [show ((15e-7 : ℝ) + (5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ) +
              (1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ) + (140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) =
            (15e-7 : ℝ) / Real.log (k : ℝ) +
              ((5 / 2 : ℝ) / (10 : ℝ) ^ (9 : ℕ)) / Real.log (k : ℝ) +
              ((1 / 4 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) +
              ((140 / 27 : ℝ) / (10 : ℝ) ^ (7 : ℕ)) / Real.log (k : ℝ) by ring]
        linarith only [hComb, h5term, h1_term, h2_term, h3_term, h4_term, hfinal]
