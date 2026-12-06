import GoldbachBridge.SharpReflection

namespace GoldbachBridge.RoughReflection

open Finset

/-- Absorb the selected prime population's own norm in the variance bound. -/
theorem selected_norm_bound {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2 ≤ a^2 + x*b) : x ≤ a+b := by
  by_contra! hbig
  have hprod := mul_pos (sub_pos.mpr hbig)
    (show 0 < x+a by linarith)
  nlinarith [mul_nonneg ha hb]

/-- A mask on one axis incurs only one power of its reciprocal mass. -/
theorem selected_pairing_error {v a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnorm : x^2 ≤ a^2+x*b) (herr : |v| ≤ x*b) : |v| ≤ a*b+b^2 := by
  have := mul_le_mul_of_nonneg_right (selected_norm_bound ha hb hnorm) hb
  linarith

/-- The deviation of a uniformly deficient set is seen by summing over the set itself. -/
theorem deficient_prime_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m e : ℝ)
    (h : ∀ i ∈ s, f i ≤ (1-e)*m) :
    (s.card : ℝ)*e*m ≤ (s.card : ℝ)*m - ∑ i ∈ s, f i := by
  have hsum := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hsum
  nlinarith only [hsum]

/-- Ordered target incidences can be counted either by their first prime or by target. -/
theorem progression_incidence (N d : ℕ) (ps js : Finset ℕ) :
    (∑ p ∈ ps, ((js.filter fun j => (N+j*d-p).Prime).card)) =
      ∑ j ∈ js, ((ps.filter fun p => (N+j*d-p).Prime).card) := by
  classical
  simp only [card_filter]
  exact sum_comm

/-- The central restriction and a positive row entry yield an actual two-prime sum
at one of the indicated targets using this same first prime. -/
theorem same_prime_at_target {N d p : ℕ} (js : Finset ℕ) (hp : p.Prime)
    (hc : ∀ j ∈ js, p ∈ central (N+j*d))
    (hh : 0 < (js.filter fun j => (N+j*d-p).Prime).card) :
    ∃ j ∈ js, ∃ q ∈ central (N+j*d), p.Prime ∧ q.Prime ∧ p+q=N+j*d := by
  obtain ⟨j, hj⟩ := card_pos.mp hh
  obtain ⟨hj, hq⟩ := mem_filter.mp hj
  obtain ⟨hle, hcq⟩ := central_reflect _ _ (hc j hj)
  exact ⟨j, hj, _, hcq, hp, hq, by omega⟩

/-- The two local density normalizations agree after summing the compatible residues. -/
theorem progression_local_mean {p : ℝ} (hp : 2 < p) :
    (1-1/(p-1)^2)*(1+1/(p*(p-2)))=1 := by
  have h₀ : p ≠ 0 := by linarith
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  field_simp
  ring

/-- An ordered triple has largest exponent at least a third. -/
theorem triple_marginal_density_cap {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a+b+c=1) :
    (8*a*b-2*(max (1-2*c) 0)^2)/(a*b*c) ≤ 24 := by
  have h₁ : 0 < b := lt_of_lt_of_le ha hab
  have h₂ : 0 < c := lt_of_lt_of_le h₁ hbc
  apply (div_le_iff₀ (mul_pos (mul_pos ha h₁) h₂)).2
  have hc : 0 ≤ 3*c-1 := by linarith
  nlinarith only [mul_nonneg (mul_nonneg ha.le h₁.le) hc, sq_nonneg (max (1-2*c) 0)]

/-- Lower means for the complementary cutoff exceed the proposed uniform allowances. -/
theorem complementary_sector_margins :
    (1 : ℚ)+4*(1/5)-2*(1-3*(1/5))^2 = 37/25 ∧
    (1 : ℚ)+4*(1/6)-2*(1-3*(1/6))^2 = 7/6 ∧
    (1 : ℚ)+4*(4/25)-2*(1-3*(4/25))^2 = 687/625 := by norm_num

/-- The finite centered exponential difference in the sine integral, for all orders. -/
theorem centered_sine_product {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    (∑ t ∈ s.powerset, (-1 : ℂ)^t.card *
      (∏ i ∈ s \ t, Complex.exp (z i * Complex.I)) *
      ∏ i ∈ t, Complex.exp ((-z i) * Complex.I)) =
    (2 * Complex.I)^s.card * ∏ i ∈ s, Complex.sin (z i) := by
  rw [← Finset.prod_sub (fun i => Complex.exp (z i * Complex.I))
    (fun i => Complex.exp ((-z i) * Complex.I))]
  have h (i : ι) : Complex.exp (z i * Complex.I) - Complex.exp ((-z i) * Complex.I) =
      (2 * Complex.I) * Complex.sin (z i) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- A cutoff on the minimal physical denominator removes large common divisors. -/
theorem minimal_denominator_tail {M x l Q : ℕ} (hM : 0 < M)
    (hl : l ∣ M.gcd x) (hq : Q < M / M.gcd x) : Q*l < M := by
  have hg := Nat.gcd_pos_of_pos_left x hM
  calc
    Q*l ≤ Q*(M.gcd x) := Nat.mul_le_mul_left Q (Nat.le_of_dvd hg hl)
    _ < (M/M.gcd x)*(M.gcd x) := Nat.mul_lt_mul_of_pos_right hq hg
    _ = M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

/-- The Fourier tail bounds leave positive margins above the measured compact means. -/
theorem compact_quadratic_margins :
    (7/100 : ℚ) < 2-112925/100000-4*(12850/100000)-3*(955/100)*(1/100) ∧
    (32/100 : ℚ) < 2-112925/100000-4*(12850/100000)-3*(955/100)*(1/1000) ∧
    (3486/1000 : ℚ) = 4-4*(12850/100000) := by norm_num

/-- The verified finite implication on a single target for any compact opposite weight. -/
theorem prime_pair_of_compact_mean {Y : ℕ} (f : ℕ → ℝ) (b margin H : ℝ)
    (h : (b+margin)*H < reflectedSum Y primeIndicator primeIndicator +
      reflectedSum Y primeIndicator f)
    (hu : reflectedSum Y primeIndicator f ≤ (b+margin)*H) :
    ∃ p q : ℕ, p ∈ central Y ∧ q ∈ central Y ∧ p.Prime ∧ q.Prime ∧ p+q=Y := by
  apply goldbach_of_reflected_pos
  linarith

/-- Numerical second-moment margins for the proportion of well-represented targets. -/
theorem progression_density_margins :
    (36/31 : ℚ)-1 < 162/1000 ∧
    (162/1000 : ℚ)*(1/10)*(9/10) < (121/1000)^2 ∧
    (17/16 : ℚ)*(1/10+121/1000) < 235/1000 ∧
    (1/20 : ℚ)+(401/100-1/20)*(235/1000) < 99/100 := by norm_num

/-- Margins from the closed log-sine integrals and their signed tail. -/
theorem exact_sine_margins :
    (77/1000 : ℚ) < 2-112766/100000-4*(12718/100000)-3*(955/100)*(1/100) ∧
    (1/3 : ℚ) < 2-112766/100000-4*(12718/100000)-3*(955/100)*(1/1000) ∧
    (349/100 : ℚ) < 4-4*(12718/100000) ∧
    (4 : ℚ)+4*(11203/100000) < 445/100 := by norm_num

end GoldbachBridge.RoughReflection
