import GoldbachBridge.ChenWindow

namespace GoldbachBridge.RoughReflection

open Finset

/-- Half-root weights on the normalized logarithms of divisors. -/
noncomputable def rootWeight (h : ℕ) (x : ℝ) : ℝ := (max (1-2*x) 0)^h

theorem rootWeight_one_fold (x : ℝ) :
    rootWeight 1 x - rootWeight 1 (1-x) = 1-2*x := by
  simp only [rootWeight, pow_one, show 1-2*(1-x) = -(1-2*x) by ring]
  rcases le_total (1-2*x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

theorem rootWeight_two_fold (x : ℝ) :
    rootWeight 2 x + rootWeight 2 (1-x) = (1-2*x)^2 := by
  simp only [rootWeight, show 1-2*(1-x) = -(1-2*x) by ring]
  rcases le_total (1-2*x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- The quadratic weight of a semiprime, including the equal-size limit. -/
theorem two_step_rootWeight_two {a b : ℝ} (hab : a+b=1) :
    iterDiff [a,b] (rootWeight 2) 0 = 4*a*b := by
  have hf := rootWeight_two_fold a
  rw [show 1-a=b by linarith] at hf
  simp only [iterDiff, stepDiff, zero_add]
  rw [show b+a=1 by linarith]
  norm_num [rootWeight] at *
  nlinarith [sq_nonneg a, show b=1-a by linarith]

/-- The weight of a triple counts a clipped two-dimensional section. -/
theorem three_step_rootWeight_two {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a+b+c=1) :
    iterDiff [a,b,c] (rootWeight 2) 0 = 8*a*b - 2*(max (1-2*c) 0)^2 := by
  have hf := rootWeight_two_fold c
  rw [show 1-c=b+a by linarith] at hf
  have h₁ : 0 ≤ 1-2*a := by linarith
  have h₂ : 0 ≤ 1-2*b := by linarith
  have h₃ : 1-2*(c+a) ≤ 0 := by linarith
  have h₄ : 1-2*(c+b) ≤ 0 := by linarith
  have h₅ : 1-2*(c+b+a) ≤ 0 := by linarith
  simp only [iterDiff, stepDiff, zero_add, rootWeight] at hf ⊢
  rw [max_eq_left h₁, max_eq_left h₂, max_eq_right h₃, max_eq_right h₄, max_eq_right h₅]
  norm_num
  rw [show c=1-a-b by linarith] at hf ⊢
  linear_combination hf

/-- At a prime that divides exactly one of the two forms the two squarefree
probabilities have precisely the same residue after the Möbius zeros are taken. -/
theorem squarefree_local_unit (p : ℝ) :
    1-2/p^2 - (1/p-1/p^2)*(1+1) = 1-2/p := by ring

/-- The signed Liouville correlation on the sharp linear row at a fixed
target is determined by three ordinary correlations. -/
theorem signed_linear_row_identity (Y : ℕ) (b : ℕ → ℝ) :
    reflectedSum Y (b-2•primeIndicator) (b-2•primeIndicator) =
      reflectedSum Y b b - 4*reflectedSum Y primeIndicator b +
      4*reflectedSum Y primeIndicator primeIndicator := by
  rw [show (4:ℝ)*reflectedSum Y primeIndicator b =
      2*reflectedSum Y b primeIndicator + 2*reflectedSum Y primeIndicator b by
        rw [reflectedSum_comm Y b primeIndicator]; ring]
  unfold reflectedSum
  simp only [Pi.sub_apply, two_smul, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Moving a complete negative layer onto the prime row leaves only
its pairing with the calibrated test to be evaluated. -/
theorem remove_reflected_layer (Y : ℕ) (z e f : ℕ → ℝ) :
    reflectedSum Y (z-primeIndicator) e =
      reflectedSum Y (z-primeIndicator) (e+f) + reflectedSum Y primeIndicator f -
      reflectedSum Y z f := by
  unfold reflectedSum
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- A uniform lower bound after removal of the four-prime layer supplies
an actual witness once the two controlled errors fit the margin. -/
theorem prime_pair_after_layer {Y : ℕ} (z e f : ℕ → ℝ) (H ε₁ ε₂ : ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hs : 2*H + reflectedSum Y (z-primeIndicator) e - ε₁ ≤
      reflectedSum Y primeIndicator primeIndicator)
    (hc : reflectedSum Y z f ≤ ε₂)
    (hr : ε₁+ε₂-2*H < reflectedSum Y (z-primeIndicator) (e+f)) :
    ∃ p q : ℕ, p ∈ central Y ∧ q ∈ central Y ∧ p.Prime ∧ q.Prime ∧ p+q=Y := by
  have hp : 0 ≤ reflectedSum Y primeIndicator f := by
    apply Finset.sum_nonneg
    intro n _
    exact mul_nonneg (by unfold primeIndicator; split <;> norm_num) (hf _)
  rw [remove_reflected_layer Y z e f] at hs
  apply goldbach_of_reflected_pos
  linarith


/-- Unrelated small frequency and sieve cutoffs leave strict integrability room. -/
theorem curvature_frequency_slack :
    9^16 * 2^9 < (14 : ℕ)^16 ∧ (7/4 + 1/8 : ℚ) < 2 := by norm_num

/-- Reflected product after the two pointwise Liouville folds. -/
theorem signed_mixed_row_identity (Y : ℕ) (b c s : ℕ → ℝ) :
    reflectedSum Y (b-2•primeIndicator) (2•s-c) =
      2*reflectedSum Y b s - reflectedSum Y b c -
      4*reflectedSum Y primeIndicator s + 2*reflectedSum Y primeIndicator c := by
  unfold reflectedSum
  simp only [Pi.sub_apply, two_smul, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Exponents of the marked product, small cofactor prime and large cofactor
prime. A positive gap in the factor ratio forces a dominant prime on the parent. -/
theorem marked_dominant_exponent {t a b s : ℝ} (hs : t+a+b=s)
    (hab : 100*a ≤ 99*b) (ht : 200*t<s) : s < 2*b := by linarith

/-- A marked prime times either allowed cofactor is genuinely composite. -/
theorem marked_parent_composite {r k : ℕ} (hr : r.Prime) (hk : 1 < k) :
    ¬(r*k).Prime := by
  intro hp
  have h := (Nat.dvd_prime hp).mp (dvd_mul_right r k)
  rcases h with h | h
  · exact hr.ne_one h
  · nlinarith [hr.two_le]


/-- A weighted lower bound tested on the deficient moduli bounds their full
reciprocal mass. This is the extraction used for prescribed prime marks. -/
theorem deficient_modulus_mass {ι : Type*} (bad : Finset ι) (count weight : ι → ℝ)
    {floor margin error : ℝ}
    (hbad : ∀ i ∈ bad, count i ≤ floor * weight i)
    (htest : (floor + margin) * (∑ i ∈ bad, weight i) - error ≤
      ∑ i ∈ bad, count i) :
    margin * (∑ i ∈ bad, weight i) ≤ error := by
  have hsum := Finset.sum_le_sum hbad
  rw [← Finset.mul_sum] at hsum
  linarith [add_mul floor margin (∑ i ∈ bad, weight i)]


theorem rootWeight_four_fold (x : ℝ) :
    rootWeight 4 x + rootWeight 4 (1-x) = (1-2*x)^4 := by
  simp only [rootWeight, show 1-2*(1-x) = -(1-2*x) by ring]
  rcases le_total (1-2*x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- One representative from each complementary pair of the sixteen divisors. -/
theorem four_step_fold {a b c d : ℝ} (hs : a+b+c+d=1)
    (f g : ℝ → ℝ) (hf : ∀ x, f x + f (1-x) = g x) :
    iterDiff [a,b,c,d] f 0 = iterDiff [a,b,c] g 0 := by
  have pair (x y : ℝ) (h : x+y=1) : f x + f y = g x := by
    rw [show y=1-x by linarith]
    exact hf x
  simp only [iterDiff, stepDiff, zero_add]
  linear_combination pair 0 (d+c+b+a) (by linarith) -
    pair a (d+c+b) (by linarith) - pair b (d+c+a) (by linarith) +
    pair (b+a) (d+c) (by linarith) - pair c (d+b+a) (by linarith) +
    pair (c+a) (d+b) (by linarith) + pair (c+b) (d+a) (by linarith) -
    pair (c+b+a) d (by linarith)

/-- Every four-prime input has this exact negative calibrated weight. -/
theorem calibrated_quartic {a b c d : ℝ} (hs : a+b+c+d=1) :
    2*iterDiff [a,b,c,d] (rootWeight 2) 0 - iterDiff [a,b,c,d] (rootWeight 4) 0 =
      -192*a*b*c*d := by
  rw [four_step_fold hs _ _ rootWeight_two_fold, four_step_fold hs _ _ rootWeight_four_fold]
  simp only [iterDiff, stepDiff, zero_add]
  rw [show d = 1-a-b-c by linarith]
  ring

/-- On the three-prime alternative in the two-mark theorem the calibrated
weight is at most minus twelve times the two small exponents. -/
theorem calibrated_negative_two_marks {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a+b ≤ 1/10) (hc : 1/2 ≤ c) :
    2*iterDiff [a,b,c] (rootWeight 2) 0 - iterDiff [a,b,c] (rootWeight 4) 0 ≤ -12*a*b := by
  have hpos : 0 ≤ 20-96*(a+b) := by linarith
  have hpoly : 0 ≤ a*b*((20-96*(a+b))+64*(a^2+b^2)+96*a*b) := by positivity
  simp only [iterDiff, stepDiff, zero_add, rootWeight]
  have hp (x : ℝ) (h : x ≤ 1/2) : max (1-2*x) 0 = 1-2*x := max_eq_left (by linarith)
  have hn (x : ℝ) (h : 1/2 ≤ x) : max (1-2*x) 0 = 0 := max_eq_right (by linarith)
  simp only [hp 0 (by norm_num), hp a (by linarith), hp b (by linarith),
    hp (b+a) (by linarith), hn c hc, hn (c+a) (by linarith),
    hn (c+b) (by linarith), hn (c+b+a) (by linarith)]
  nlinarith only [hpoly]

/-- Removing the coefficient primes from the population with its totient
progression normalization leaves the reciprocal of the prescribed integer. -/
theorem prescribed_unit_mass {m : ℕ} (hm : 0 < m) :
    (∏ p ∈ m.primeFactors, (1-(p : ℚ)⁻¹)) / m.totient = 1/(m : ℚ) := by
  have hn : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht : (m.totient : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  apply (div_eq_div_iff ht hn).2
  rw [one_mul, mul_comm]
  exact (Nat.totient_eq_mul_prod_factors m).symm

/-- Completing the two disjoint prime products in the density bound telescopes. -/
theorem squarefree_product_telescope (m : ℕ) :
    (∏ i ∈ range m, (1-1/((i : ℚ)+2)^2)) =
      ((m : ℚ)+2)/(2*((m : ℚ)+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_range_succ, ih]
    push_cast
    have h₁ : (m : ℚ)+1 ≠ 0 := by positivity
    have h₂ : (m : ℚ)+2 ≠ 0 := by positivity
    have h₃ : (m : ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

/-- Both density conclusions have a strict quantitative reserve. -/
theorem prescribed_prime_density_margins :
    (1/1000000 : ℚ) < (9/10)*(1/2)*(20/21)*(19/120000)*(1/64) ∧
    (1/400000 : ℚ) < (16/1000)*(1/6000-1/120000) := by norm_num

end GoldbachBridge.RoughReflection
