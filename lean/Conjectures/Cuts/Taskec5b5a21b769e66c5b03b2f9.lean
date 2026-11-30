import Mathlib

open Real

private lemma scalar_log10000_bounds : (9.2 : ℝ) ≤ log 10000 ∧ log 10000 ≤ 9.22 := by
  rw [show (10000 : ℝ) = 10 ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_ten_eq]
  constructor <;> norm_num <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma scalar_log_ge {s : ℝ} (hs : 10000 ≤ s) : (9.2 : ℝ) ≤ log s :=
  scalar_log10000_bounds.1.trans (Real.log_le_log (by norm_num) hs)

private lemma scalar_log_sq_div {s : ℝ} (hs : 10000 ≤ s) : (log s)^2 / s ≤ 0.00851 := by
  have hs0 : 0 < s := by linarith
  let T := log (10000 : ℝ)
  let z := log s - T
  have hT1 : 9.2 ≤ T := scalar_log10000_bounds.1
  have hT2 : T ≤ 9.22 := scalar_log10000_bounds.2
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.log_le_log (by norm_num) hs)
  have htz : log s = T + z := by dsimp [z]; ring
  have hB : T + z ≤ T * (1 + z / 2) := by
    nlinarith [mul_nonneg (show 0 ≤ T - 2 by linarith) hz]
  have hE : 1 + z / 2 ≤ exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
  have hT0 : 0 ≤ T := by linarith
  have hL : 0 ≤ log s := by rw [htz]; positivity
  have hC : log s ≤ T * exp (z / 2) := by
    rw [htz]
    exact hB.trans (mul_le_mul_of_nonneg_left hE hT0)
  have hD : (log s)^2 ≤ (T * exp (z / 2))^2 := by gcongr
  have hX : exp (z / 2)^2 = s / 10000 := by
    rw [pow_two, ← Real.exp_add, show z / 2 + z / 2 = z by ring]
    dsimp [z, T]
    rw [Real.exp_sub, Real.exp_log hs0, Real.exp_log (by norm_num : (0 : ℝ) < 10000)]
  rw [mul_pow, hX] at hD
  have hT3 : T^2 ≤ (9.22 : ℝ)^2 := by gcongr
  apply (div_le_iff₀ hs0).2
  exact hD.trans (by
    calc T^2 * (s / 10000) ≤ (9.22 : ℝ)^2 * (s / 10000) := by gcongr
         _ ≤ 0.00851 * s := by nlinarith)

private lemma scalar_exp2 : exp (2 : ℝ) ≤ 7.4 := by
  rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc exp (1 : ℝ) ^ (2 : ℕ) ≤ (2.7182818286 : ℝ) ^ (2 : ℕ) := by
         gcongr
         exact Real.exp_one_lt_d9.le
       _ ≤ 7.4 := by norm_num

private lemma scalar_exp3 : exp (3 : ℝ) ≤ 20.1 := by
  rw [show (3 : ℝ) = (↑(3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc exp (1 : ℝ) ^ (3 : ℕ) ≤ (2.7182818286 : ℝ) ^ (3 : ℕ) := by
         gcongr
         exact Real.exp_one_lt_d9.le
       _ ≤ 20.1 := by norm_num

private lemma omega_bound (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ (3 / 2 : ℝ) * log q := by
  have hp (p : ℕ) (hm : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hm).two_le
  have hprod : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hpos (p : ℕ) (hm : p ∈ q.primeFactors) : (p : ℝ) ≠ 0 := by
    linarith [hp p hm]
  have hpr : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  have hpp : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hm => by linarith [hp p hm]
  have hlog := log_le_log hpp hpr
  rw [log_prod hpos] at hlog
  have hs : (∑ _p ∈ q.primeFactors, (2 / 3 : ℝ)) ≤ ∑ p ∈ q.primeFactors, log p := by
    apply Finset.sum_le_sum
    intro p hm
    have := log_le_log (by norm_num : (0 : ℝ) < 2) (hp p hm)
    linarith [Real.log_two_gt_d9]
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

private lemma scalar_principal {s t c : ℝ} (hs : 10000 ≤ s) (ht : 9.2 ≤ t)
    (hts : t^2 / s ≤ 0.00851) (hc : 0 < c) (hcmax : c ≤ 20.1) :
    let d := c / s
    s * (exp (2*d) - 1) + exp d * (t+d)^2 / (2*π) ≤ t^2 / (2*π) + (201/100)*c + 1/20 := by
  let d := c / s
  change s * (exp (2*d) - 1) + exp d * (t+d)^2 / (2*π) ≤ _
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hd : 0 ≤ d := div_nonneg hc.le hs0.le
  have hds : s*d = c := by dsimp [d]; field_simp
  have hdmax : d ≤ 0.00201 := by
    apply (div_le_iff₀ hs0).2
    linarith
  have he (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : exp u ≤ 1 + u + u^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0])
    linarith [(abs_le.mp h).2]
  have he1 : exp d ≤ 1 + 1.01*d := by
    have h := he d hd (by linarith)
    nlinarith [mul_nonneg hd (show 0 ≤ 0.01-d by linarith)]
  have he2 : exp (2*d) ≤ 1 + 2.01*d := by
    have h := he (2*d) (by linarith) (by linarith)
    nlinarith [mul_nonneg hd (show 0 ≤ 0.01-4*d by linarith)]
  have hterm1 : s * (exp (2*d) - 1) ≤ 2.01*c := by
    calc s * (exp (2*d) - 1) ≤ s * (2.01*d) :=
           mul_le_mul_of_nonneg_left (by linarith) hs0.le
         _ = 2.01*c := by rw [mul_left_comm, hds]
  have htd : d ≤ 0.01*t := by linarith
  have hsquare : (t+d)^2 ≤ (1.01*t)^2 := by
    gcongr
    linarith
  have hshift : (t+d)^2 ≤ t^2 + (1/4)*d*t^2 := by
    have h0 : d * (2*t+d) ≤ d * (2.01*t) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    have h1 : d * (2.01*t) ≤ d * ((t/4)*t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) ht0) hd
    nlinarith only [h0.trans h1]
  have hmul : 1.01*d*(t+d)^2 ≤ 1.25*d*t^2 := by
    calc 1.01*d*(t+d)^2 ≤ 1.01*d*(1.01*t)^2 :=
           mul_le_mul_of_nonneg_left hsquare (by positivity)
         _ = (1.01 : ℝ)^3*(d*t^2) := by ring
         _ ≤ 1.25*d*t^2 := by
           rw [mul_assoc]
           exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hnum : exp d * (t+d)^2 ≤ t^2 + 1.5*d*t^2 := by
    have h0 := mul_le_mul_of_nonneg_right he1 (sq_nonneg (t+d))
    nlinarith only [h0, hshift, hmul]
  have hdts : d*t^2 ≤ 20.1*0.00851 := by
    calc d*t^2 = c * (t^2/s) := by dsimp [d]; ring
         _ ≤ c * 0.00851 := mul_le_mul_of_nonneg_left hts hc.le
         _ ≤ 20.1*0.00851 := by gcongr
  have hp := Real.pi_gt_three
  have hp0 : 0 < 2*π := by linarith
  have hnum' : exp d * (t+d)^2 ≤ t^2 + (1/20)*(2*π) := by
    linarith
  have hterm2 : exp d * (t+d)^2 / (2*π) ≤ t^2 / (2*π) + 1/20 := by
    rw [← mul_div_cancel_right₀ (1/20 : ℝ) hp0.ne', ← add_div]
    exact div_le_div_of_nonneg_right hnum' hp0.le
  linarith

private noncomputable def spectral (t y k : ℝ) : ℝ :=
  (t-k)*(t-k+2*y)/(2*π)+(11/5)*y+11

private lemma small_exp {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 21/10000) : exp d ≤ 1+2*d := by
  have hh : 0 < 1-d := by linarith
  apply (exp_bound_div_one_sub_of_interval hd (by linarith)).trans
  apply (div_le_iff₀ hh).2
  have hp := mul_nonneg hd (show 0 ≤ 1 - 2*d by linarith)
  nlinarith only [hp]

private lemma nonprincipal {s t y k d w L : ℝ} (hs : 10000 ≤ s) (ht : 46/5 ≤ t)
    (hy : 0 ≤ y) (hyt : y ≤ t) (hk : 0 ≤ k) (hk' : k ≤ 3)
    (hd : 0 ≤ d) (hc : d*s ≤ 21) (hw : w ≤ (3/2)*y)
    (hL : 0 ≤ L) (hLt : L ≤ (17/4)*t) (hg : t^2/s ≤ 0.00851) :
    exp d * spectral t y k + (w*(2*(t+d)) + 16*L^2 + 1)/s ≤ spectral t y k + 3 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hD : d ≤ 21/10000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10000)).2
    exact (mul_le_mul_of_nonneg_left hs hd).trans hc
  have hed : exp d ≤ 1+2*d := small_exp hd hD
  have hP : 0 ≤ spectral t y k := by
    unfold spectral
    have : 0 ≤ t-k := by linarith
    positivity
  have hPt : spectral t y k ≤ t^2 := by
    have h1 : (t-k)*(t-k+2*y) ≤ t*(3*t) := by
      exact mul_le_mul (by linarith) (by linarith) (by linarith) ht0
    have h2 : t*(3*t)/(2*π) ≤ t^2/2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*π)).2
      have hh := mul_nonneg (sq_nonneg t) (show 0 ≤ π-3 by linarith [pi_gt_three])
      nlinarith only [hh]
    have h3 : t^2/2+(11/5)*t+11 ≤ t^2 := by
      have hh := mul_nonneg (show 0 ≤ t-46/5 by linarith) (show 0 ≤ t/2+12/5 by linarith)
      nlinarith only [hh]
    unfold spectral
    have h4 := (div_le_div_of_nonneg_right h1 (show 0 ≤ 2*π by positivity)).trans h2
    linarith only [h4,h3,hyt]
  have hdt : d ≤ t/100 := by linarith
  have hw' : w * (2*(t+d)) ≤ (303/100)*t^2 := by
    calc
      _ ≤ ((3/2)*t)*(2*((101/100)*t)) := by
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hL' : 16*L^2 ≤ 289*t^2 := by
    have hh := pow_le_pow_left₀ hL hLt 2
    nlinarith only [hh]
  have hscaled : t^2 ≤ (0.00851 : ℝ)*s := (div_le_iff₀ hs0).1 hg
  have hE : exp d * spectral t y k ≤ spectral t y k + 42*0.00851 := by
    calc
      _ ≤ (1+2*d) * spectral t y k := mul_le_mul_of_nonneg_right hed hP
      _ = spectral t y k + (2*d)*spectral t y k := by ring
      _ ≤ spectral t y k + (2*d)*t^2 := by gcongr
      _ ≤ spectral t y k + 42*0.00851 := by
        have hh := mul_le_mul_of_nonneg_left hscaled hd
        nlinarith only [hh,hc]
  have hR : (w*(2*(t+d))+16*L^2+1)/s ≤ (29203/100)*0.00851+1/10000 := by
    apply (div_le_iff₀ hs0).2
    linarith only [hw',hL',hscaled,hs]
  linarith only [hE,hR]

private noncomputable def margin (k C t y a : ℝ) : ℝ :=
  (3/2)*t + (1-a)*(20/63)*k*t +
    (a*(20/63)*t + (1-a)*((20/63)*k-11/5)+1/2)*y -
      (1-a)*((50/157)*k^2/2+14)-a*C

private lemma margin_mono {k C t y a : ℝ} (hk : 0 ≤ k) (ht : 46/5 ≤ t)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    margin k C (46/5) y a ≤ margin k C t y a := by
  have h : 0 ≤ (t-46/5) * ((3/2) + (1-a)*(20/63)*k + a*(20/63)*y) := by
    apply mul_nonneg (sub_nonneg.mpr ht)
    have h₁ : 0 ≤ (1-a)*(20/63)*k := by positivity
    have h₂ : 0 ≤ a*(20/63)*y := by positivity
    linarith
  have he : margin k C t y a - margin k C (46/5) y a =
      (t-46/5) * ((3/2)+(1-a)*(20/63)*k+a*(20/63)*y) := by unfold margin; ring
  linarith only [he, h]

private lemma margin_at {k C t y a : ℝ} (hk : 2 ≤ k) (ht : 46/5 ≤ t)
    (hy : 1 ≤ y) (hyt : y ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h₁ : 0 ≤ margin k C (46/5) 1 a) (h₂ : 0 ≤ margin k C (46/5) (46/5) a) :
    0 ≤ margin k C t y a := by
  let B := a*(20/63)*t+(1-a)*((20/63)*k-11/5)+1/2
  by_cases hB : 0 ≤ B
  · have hh := mul_nonneg hB (show 0 ≤ y-1 by linarith)
    have he : margin k C t y a - margin k C t 1 a = B*(y-1) := by unfold margin B; ring
    linarith [margin_mono (C := C) (show 0 ≤ k by linarith) ht (by norm_num : (0:ℝ) ≤ 1) ha ha']
  · have hh := mul_nonneg (show 0 ≤ -B by linarith) (sub_nonneg.mpr hyt)
    have he : margin k C t y a - margin k C t t a = (-B)*(t-y) := by unfold margin B; ring
    have H : 0 ≤ (t-46/5)*((3/2)+ (1-a)*((40/63)*k-11/5)+1/2 + a*(20/63)*(t+46/5)) := by
      apply mul_nonneg (sub_nonneg.mpr ht)
      have h₀ : 0 ≤ a*(20/63)*(t+46/5) := by positivity
      have h₁ := mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ (40/63)*k-80/63 by linarith)
      linarith
    have he' : margin k C t t a - margin k C (46/5) (46/5) a =
        (t-46/5)*((3/2)+ (1-a)*((40/63)*k-11/5)+1/2 + a*(20/63)*(t+46/5)) := by unfold margin; ring
    linarith

private lemma margin_two {t y a : ℝ} (ht : 46/5 ≤ t) (hy : 1 ≤ y) (hyt : y ≤ t)
    (ha : 1/6 ≤ a) (ha' : a ≤ 1) : 0 ≤ margin 2 (151/10) t y a := by
  apply margin_at (by norm_num) ht hy hyt (by linarith) ha'
  · unfold margin
    linarith
  · unfold margin
    linarith

private lemma margin_three {t y a : ℝ} (ht : 46/5 ≤ t) (hy : 1 ≤ y) (hyt : y ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 1/6) : 0 ≤ margin 3 (203/5) t y a := by
  apply margin_at (by norm_num) ht hy hyt ha (by linarith)
  · unfold margin
    linarith
  · unfold margin
    linarith

theorem Conjectures.Cuts.Taskec5b5a21b769e66c5b03b2f9 : (∀ (x1 : ℝ) (x2 : ℕ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → (3 : ℕ) ≤ x2 → ↑x2 ^ (2 : ℕ) < x1 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ x6 ≤ (1 / 10 : ℝ) ∧ (x1 * (Real.exp ((2 : ℝ) * x6) - (1 : ℝ)) + √(x1 * Real.exp ((2 : ℝ) * x6)) * Real.log (x1 * Real.exp ((2 : ℝ) * x6)) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) / ↑x2.totient + ((1 : ℝ) - (1 : ℝ) / ↑x2.totient) * (↑x2.primeFactors.card * Real.log (x1 * Real.exp ((2 : ℝ) * x6)) + (√(x1 * Real.exp x6) * Real.exp (x6 / (2 : ℝ)) * (Real.log ((1 : ℝ) / x6) * (Real.log ((1 : ℝ) / x6) + (2 : ℝ) * Real.log ↑x2) / ((2 : ℝ) * Real.pi) + (11 / 5 : ℝ) * Real.log ↑x2 + (11 : ℝ)) + (16 : ℝ) * (Real.log (↑x2 * (x1 * Real.exp x6) / x6) + (4 : ℝ)) ^ (2 : ℕ) + (1 : ℝ))) ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x q hx hq hqx
  have hx0 : 0 < x := by norm_num at hx; linarith
  let s := √x
  let t := log s
  let y := log (q:ℝ)
  let a := 1 / (q.totient:ℝ)
  have hs : 10000 ≤ s := by
    change 10000 ≤ √x
    rw [← sqrt_sq (show (0:ℝ) ≤ 10000 by norm_num)]
    apply sqrt_le_sqrt
    norm_num at hx ⊢
    exact hx
  have hs0 : 0 < s := by linarith
  have hss : s^2 = x := sq_sqrt hx0.le
  have ht : 46/5 ≤ t := by
    have hh : (9.2:ℝ) ≤ t := scalar_log_ge hs
    linarith only [hh]
  have hg : t^2/s ≤ 0.00851 := scalar_log_sq_div hs
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hqs : (q:ℝ) ≤ s := by
    simpa [sqrt_sq hq0.le, s] using sqrt_le_sqrt hqx.le
  have hy : 1 ≤ y := by
    have hh := log_le_log (by norm_num : (0:ℝ)<3) hqr
    linarith [Real.log_three_gt_d9]
  have hyt : y ≤ t := log_le_log hq0 hqs
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by
    dsimp [a]
    apply (div_le_iff₀ (by linarith : (0:ℝ)<q.totient)).2
    simpa using hφ
  have hb : 0 ≤ 1-a := by linarith
  obtain ⟨k, C, hk, hC, hm⟩ : ∃ k C : ℝ, (k=2 ∨ k=3) ∧
      (201/100)*exp k + 1/20 ≤ C ∧ 0 ≤ margin k C t y a := by
    by_cases h : 1/6 ≤ a
    · exact ⟨2, 151/10, Or.inl rfl, by linarith [scalar_exp2], margin_two ht hy hyt h ha'⟩
    · exact ⟨3, 203/5, Or.inr rfl, by linarith [scalar_exp3], margin_three ht hy hyt ha (by linarith)⟩
  have hk2 : 2 ≤ k := by rcases hk with h | h <;> norm_num [h]
  have hk3 : k ≤ 3 := by rcases hk with h | h <;> norm_num [h]
  have hE₀ : 0 < exp k := exp_pos _
  have hE₁ : exp k ≤ 20.1 := (exp_le_exp_of_le hk3).trans scalar_exp3
  have hE₂ : 4 ≤ exp k := by
    apply le_trans _ (exp_le_exp_of_le hk2)
    have h := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  let d := exp k / s
  have hd : 0 < d := div_pos hE₀ hs0
  have hds : d*s = exp k := by dsimp [d]; field_simp
  have hD : d ≤ 21/10000 := by
    apply (div_le_iff₀ hs0).2
    linarith
  refine ⟨d, hd, by linarith, ?_⟩
  have hlog : log x = 2*t := by
    rw [← hss, log_pow]
    push_cast
    rfl
  have hlogx (u : ℝ) : log (x*exp u) = 2*t+u := by
    rw [log_mul hx0.ne' (exp_ne_zero _), log_exp, hlog]
  have hlogd : log (1/d) = t-k := by
    rw [log_div one_ne_zero hd.ne', log_one, zero_sub]
    dsimp [d]
    rw [log_div (exp_ne_zero _) hs0.ne', log_exp]
    simp [t]
  have hsqrt (u : ℝ) : √(x*exp u) = s*exp (u/2) := by
    rw [sqrt_mul hx0.le]
    congr 1
    have he : exp (u/2)^2 = exp u := by
      rw [pow_two, ← exp_add, show u/2+u/2 = u by ring]
    rw [← he, sqrt_sq (exp_pos _).le]
  let L := log ((q:ℝ)*(x*exp d)/d) + 4
  have hL0 : 0 ≤ L := by
    have h₁ : 1 ≤ (q:ℝ)*(x*exp d)/d := by
      apply (le_div_iff₀ hd).2
      have hh : (1:ℝ) ≤ exp d := one_le_exp hd.le
      have hq₁ : (1:ℝ) ≤ q := by linarith
      have hx₁ : (1:ℝ) ≤ x := by norm_num at hx; linarith
      calc
        1*d ≤ 1 := by linarith
        _ = 1*(1*1) := by ring
        _ ≤ _ := by gcongr
    dsimp [L]
    linarith [log_nonneg h₁]
  have hL4 : L ≤ (17/4)*t := by
    dsimp [L]
    have hh' : log ((q:ℝ)*(x*exp d)/d) = y + 2*t + d + (t-k) := by
      rw [log_div (by positivity) hd.ne', log_mul hq0.ne' (by positivity), hlogx]
      have hld : log d = k-t := by dsimp [d]; rw [log_div (exp_ne_zero _) hs0.ne', log_exp]
      rw [hld]
      change y + (2*t+d) - (k-t) = _
      ring
    rw [hh']
    linarith
  have hpr := scalar_principal hs (scalar_log_ge hs) hg hE₀ hE₁
  change s*(exp (2*d)-1)+exp d*(t+d)^2/(2*π) ≤ t^2/(2*π)+(201/100)*exp k+1/20 at hpr
  have hpr' : s*(exp (2*d)-1)+exp d*(t+d)^2/(2*π) ≤ t^2/(2*π)+C := by linarith
  have hnp := nonprincipal hs ht (show 0 ≤ y by linarith) hyt (show 0 ≤ k by linarith) hk3 hd.le
    (show d*s ≤ 21 by rw [hds]; linarith) (omega_bound q (by omega)) hL0 hL4 hg
  have hlo : (20/63:ℝ) ≤ 1/π := by
    apply (le_div_iff₀ pi_pos).2
    linarith [pi_lt_d2]
  have hhi : 1/π ≤ (50/157:ℝ) := by
    apply (div_le_iff₀ pi_pos).2
    linarith [pi_gt_d2]
  have hgap : a*(t^2/(2*π)+C)+(1-a)*(spectral t y k+3) ≤
      t^2/(2*π)+t*y/π+(3/2)*t+y/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ (1-a)*k*t by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ a*t*y by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ (1-a)*k*y by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hhi (show 0 ≤ (1-a)*k^2/2 by positivity)
    unfold margin at hm
    unfold spectral
    ring_nf at h₁ h₂ h₃ h₄ hm ⊢
    linarith only [h₁,h₂,h₃,h₄,hm]
  have hsum := (add_le_add (mul_le_mul_of_nonneg_left hpr' ha) (mul_le_mul_of_nonneg_left hnp hb)).trans hgap
  have hsqrt' : √(x*exp d)*exp (d/2) = s*exp d := by
    rw [hsqrt, mul_assoc, ← exp_add, show d/2+d/2=d by ring]
  rw [hsqrt', hsqrt, show 2*d/2=d by ring, hlogx, hlogd, hlog]
  change (x*(exp (2*d)-1)+s*exp d*(2*t+2*d)^2/(8*π))/(q.totient:ℝ) +
      (1-a)*((q.primeFactors.card:ℝ)*(2*t+2*d)+(s*exp d * spectral t y k +16*L^2+1)) ≤
      s*((2*t)^2/(8*π)+y*(2*t)/(2*π)+(3/4)*(2*t)+(1/2)*y)
  rw [← hss]
  have hsMul := mul_le_mul_of_nonneg_left hsum hs0.le
  dsimp only [a] at hsMul ⊢
  field_simp at hsMul ⊢
  ring_nf at hsMul ⊢
  linarith only [hsMul]
