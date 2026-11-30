import Mathlib

theorem Conjectures.Cuts.Taska097c3ec7de6a328057c6419 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x2 < ↑x3 ^ (2 : ℕ) → x4.Coprime x3 → ∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro _ x q a hx hq hlarge _
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  have hcard : S.card ≤ ⌊x⌋₊ / q + 1 := by
    have hle := Finset.card_le_card_of_injOn (s := S)
      (t := Finset.range (⌊x⌋₊ / q + 1)) (fun n : ℕ => n/q)
      (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))))
      (by
        intro m hm n hn heq
        have hm' := (Finset.mem_filter.mp hm).2
        have hn' := (Finset.mem_filter.mp hn).2
        change m % q = a % q at hm'
        change n % q = a % q at hn'
        have dm := Nat.mod_add_div m q
        have dn := Nat.mod_add_div n q
        change m / q = n / q at heq
        rw [heq,hm',← hn'] at dm
        omega)
    simpa using hle
  have hx0 : 0 ≤ x := by linarith
  have hfloor := Nat.floor_le hx0
  have hmul : (⌊x⌋₊ / q : ℕ) * q ≤ ⌊x⌋₊ := Nat.div_mul_le_self _ _
  have hmul' : ((⌊x⌋₊ / q : ℕ) : ℝ) * q ≤ x := (by exact_mod_cast hmul : ((⌊x⌋₊ / q : ℕ) : ℝ) * q ≤ (⌊x⌋₊ : ℝ)).trans hfloor
  have hs100 : (10:ℝ) ≤ √x := by
    have h := Real.sqrt_le_sqrt hx
    norm_num at h
    exact h
  have hs := Real.sq_sqrt hx0
  have hqs : √x ≤ (q:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) q, Real.sqrt_nonneg x]
  have hquot : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ √x := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (show 0 < √x by linarith),
      mul_le_mul_of_nonneg_left hqs (Nat.cast_nonneg (⌊x⌋₊ / q))]
  have hC : (S.card : ℝ) ≤ √x + 1 := by
    have hc : (S.card:ℝ) ≤ ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ x)
  have hap : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ (√x+1)*Real.log x := calc
    _ ≤ ∑ _n ∈ S, Real.log x := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      exact (Nat.cast_le.mpr h2).trans hfloor
    _ = (S.card:ℝ)*Real.log x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hlog
  have hlogq : 1 ≤ Real.log (q:ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hratio : Real.log x ≤ 2 * Real.log (q:ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using (Real.log_le_log (by linarith : 0 < x) hlarge.le)
  have hmix : Real.log x / 10 ≤ Real.log (q:ℝ) * Real.log x / (2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogq hlog,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le hlog]
  have hbr : Real.log x + Real.log x / 10 ≤
      Real.log x^2/(8*Real.pi) + Real.log (q:ℝ)*Real.log x/(2*Real.pi) +
        (3/4)*Real.log x+(1/2)*Real.log (q:ℝ) := by
    linarith [div_nonneg (sq_nonneg (Real.log x)) (by positivity : 0 ≤ 8 * Real.pi)]
  change ∑ n ∈ S, ArithmeticFunction.vonMangoldt n - x / (q.totient : ℝ) ≤ _
  nlinarith only [hap, div_nonneg hx0 (Nat.cast_nonneg q.totient),
    mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_right hs100 hlog]
