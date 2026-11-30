import Mathlib

-- child 1 zh: 黎曼 ζ 函数满足黎曼假设。
-- child 1 en: The nontrivial zeros of the Riemann zeta function satisfy the Riemann hypothesis.
-- child 2 zh: 假设 RH，在解析阈值以上，每个实数起点的对数平方窗口包含正比例的不同奇素数和。
-- child 2 en: Under RH, every real start above the analytic threshold gives positive density of distinct odd-prime sums in the specified window.
-- child 3 zh: 假设 RH，用一个不超过起点的大奇素数定位，使余量满足显式平方根对数界。
-- child 3 en: Under RH an odd prime anchor just below the start leaves a remainder bounded by an explicit square-root logarithmic function.
-- child 4 zh: 对有界范围内的每个实数起点，用一个奇素数覆盖锚点的余量。该条件可独立归约为有限个素性检查。
-- child 4 en: A single odd prime covers each permitted remainder in the bounded range, a condition reducible to finitely many primality checks.

theorem Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3
    (h₁ : RiemannHypothesis)
    (h₂ : RiemannHypothesis → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1100000000000000000 ≤ x →
      1 + ⌊c*(Real.log x)^2⌋₊ ≤ ((Finset.Ioc ⌊x⌋₊ ⌊x+123*(Real.log x)^2⌋₊).filter
        (fun m => 0 < ((Finset.range (m+1)).filter
          (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (m-p) ∧ Odd (m-p))).card)).card)
    (h₃ : RiemannHypothesis → ∀ x : ℝ, 1000000000000 < x → x < 1100000000000000000 →
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ x ∧ x-p ≤ Real.sqrt x*((Real.log x)^2/12+17))
    (h₄ : ∀ x : ℝ, 1000000000000 < x → x < 1100000000000000000 →
      ∀ y : ℝ, 0 ≤ y → y ≤ Real.sqrt x*((Real.log x)^2/12+17) →
        ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ y < (q:ℝ) ∧ (q:ℝ) ≤ y+123*(Real.log x)^2) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) := by
  classical
  obtain ⟨c,hc,hbig⟩ := h₂ h₁
  let T : ℝ := 1100000000000000000
  let b := 1/(1+(Real.log T)^2)
  let d := min c b
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := lt_min hc hb
  refine ⟨d,hd,fun n hn => ?_⟩
  have hn₀ : 1000000000000 < (n:ℝ) := by exact_mod_cast hn
  have hx₀ : 0 < (n:ℝ) := by linarith
  by_cases hT : T ≤ n
  · have h := hbig (n:ℝ) hT
    rw [Nat.floor_natCast] at h
    apply le_trans _ h
    apply Nat.add_le_add_left
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left c b) (sq_nonneg _))
  · have hsmall : (n:ℝ) < T := lt_of_not_ge hT
    obtain ⟨p,hp,hop,hpn,hrem⟩ := h₃ h₁ n hn₀ hsmall
    obtain ⟨q,hq,hoq,hl,hu⟩ := h₄ n hn₀ hsmall (n-p) (sub_nonneg.mpr hpn) hrem
    have hlog := Real.log_le_log hx₀ hsmall.le
    have hl₀ : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
    have hbnd : b*(Real.log T)^2 < 1 := by
      dsimp [b]; rw [one_div_mul_eq_div]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hlt : d*(Real.log (n:ℝ))^2 < 1 := lt_of_le_of_lt
      (mul_le_mul (min_le_right c b) (pow_le_pow_left₀ hl₀ hlog 2) (sq_nonneg _) hb.le) hbnd
    have hfloor := (Nat.floor_lt_one (mul_nonneg hd.le (sq_nonneg _))).mpr hlt
    have hw : p+q ∈ Finset.Ioc n ⌊(n:ℝ)+123*(Real.log n)^2⌋₊ := by
      apply Finset.mem_Ioc.mpr
      constructor
      · exact_mod_cast (by linarith : (n:ℝ) < (p:ℝ)+q)
      · apply (Nat.le_floor_iff (show 0 ≤ (n:ℝ)+123*(Real.log n)^2 by positivity)).mpr
        push_cast; linarith
    have hr : 0 < ((Finset.range (p+q+1)).filter
        (fun t => Nat.Prime t ∧ Odd t ∧ Nat.Prime (p+q-t) ∧ Odd (p+q-t))).card :=
      Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hp,hop,by simpa using hq,by simpa using hoq⟩⟩
    have hzero : ⌊d*(Real.log (n:ℝ))^2⌋₊ = 0 := by omega
    rw [hzero, Nat.add_zero]
    exact Finset.card_pos.mpr ⟨p+q,Finset.mem_filter.mpr ⟨hw,hr⟩⟩
