import GoldbachBridge.CompositeCorrelation
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- Apply two divisor differences to a joint test of the two divisor logarithms. -/
noncomputable def jointDivisor (n m : ℕ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ d ∈ n.divisors, ∑ e ∈ m.divisors,
    muReal d * muReal e * F (Real.log d) (Real.log e)

theorem divisor_mu_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, muReal d = 0 := by
  unfold muReal
  exact_mod_cast (show ∑ d ∈ n.divisors, moebius d = 0 by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]; simp [hn.ne'])

theorem divisor_mu_log (n : ℕ) :
    ∑ d ∈ n.divisors, muReal d * Real.log d = -vonMangoldt n :=
  sum_moebius_mul_log_eq

/-- Only the cross term of the quadratic survives the two divisor differences.
This holds at prime powers and when the inputs share factors. -/
theorem joint_divisor_quadratic {n m : ℕ} (hn : 1 < n) (hm : 1 < m) (a b c : ℝ) :
    jointDivisor n m (fun x y => (c-a*x-b*y)^2) = 2*a*b * vonMangoldt n * vonMangoldt m := by
  let A (d : ℕ) := muReal d * (c-a*Real.log d)^2
  let B (e : ℕ) := muReal e * ((b*Real.log e)^2-2*c*b*Real.log e)
  calc
    _ = ∑ d ∈ n.divisors, ∑ e ∈ m.divisors,
        (A d * muReal e + muReal d * B e +
        ((2*a*b)*(muReal d * Real.log d)) * (muReal e * Real.log e)) := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      dsimp [A, B]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, divisor_mu_zero hm, mul_zero, zero_add]
      rw [← sum_mul, divisor_mu_zero hn, zero_mul, zero_add, ← sum_mul, ← mul_sum,
        divisor_mu_log n, divisor_mu_log m]
      ring

theorem log_divisor_complement {n d : ℕ} (hd : d ∈ n.divisors) :
    Real.log ((n/d : ℕ) : ℝ) = Real.log n - Real.log d := by
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hkpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) hdpos
  have he : (d : ℝ) * ((n/d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hdv
  have h := Real.log_mul (Nat.cast_ne_zero.mpr hdpos.ne') (Nat.cast_ne_zero.mpr hkpos.ne')
  rw [he] at h
  linarith

/-- Reflecting a joint test in the total logarithm contributes the product of the signs. -/
theorem joint_divisor_reflection {n m : ℕ} (hn : Squarefree n) (hm : Squarefree m) (F : ℝ → ℝ → ℝ) :
    jointDivisor n m (fun x y => F (Real.log n - x) (Real.log m - y)) =
      muReal n * muReal m * jointDivisor n m F := by
  let A (d e : ℕ) := muReal d * muReal e * F (Real.log n - Real.log d) (Real.log m - Real.log e)
  have hsum : (∑ d ∈ n.divisors, ∑ e ∈ m.divisors, A (n/d) (m/e)) =
      ∑ d ∈ n.divisors, ∑ e ∈ m.divisors, A d e := by
    simp_rw [Nat.sum_div_divisors]
    exact Nat.sum_div_divisors n (fun d => m.divisors.sum (A d))
  change (∑ d ∈ n.divisors, ∑ e ∈ m.divisors, A d e) = _
  rw [← hsum]
  unfold jointDivisor
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  have hdn : muReal (n/d) = muReal n * muReal d := by
    unfold muReal
    exact_mod_cast moebius_complement hn (Nat.dvd_of_mem_divisors hd)
  have hem : muReal (m/e) = muReal m * muReal e := by
    unfold muReal
    exact_mod_cast moebius_complement hm (Nat.dvd_of_mem_divisors he)
  dsimp only [A]
  rw [hdn, hem, log_divisor_complement hd, log_divisor_complement he]
  ring_nf

/-- Arbitrary complementary cutoffs give an exact short sum and a parity-twisted short sum. -/
theorem joint_divisor_split {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hsn : Squarefree n) (hsm : Squarefree m) (a b c : ℝ) (F G : ℝ → ℝ → ℝ)
    (hfg : ∀ x y, (c-a*x-b*y)^2 = F x y + G (Real.log n-x) (Real.log m-y)) :
    2*a*b * vonMangoldt n * vonMangoldt m =
      jointDivisor n m F + muReal n * muReal m * jointDivisor n m G := by
  rw [← joint_divisor_quadratic hn hm a b c, ← joint_divisor_reflection hsn hsm]
  unfold jointDivisor
  simp_rw [hfg, mul_add, sum_add_distrib]

/-- On squarefree inputs of equal parity a symmetric partition annihilates every
composite pair and every mixed prime/composite pair. -/
theorem joint_divisor_same_parity {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hsn : Squarefree n) (hsm : Squarefree m) (hp : muReal n * muReal m = 1)
    (a b c : ℝ) (F : ℝ → ℝ → ℝ) (hF : ∀ x y, (c-a*x-b*y)^2 = F x y + F (Real.log n-x) (Real.log m-y)) :
    jointDivisor n m F = a*b * vonMangoldt n * vonMangoldt m := by
  have h := joint_divisor_split hn hm hsn hsm a b c F F hF
  rw [hp, one_mul] at h
  linarith

theorem liouville_mu_divisor {v k : ℕ} (hk : k ∈ v.divisors) :
    (liouville v : ℝ) * muReal k = (muReal k)^2 * (liouville (v/k) : ℝ) := by
  by_cases hs : Squarefree k
  · have he : liouville k = moebius k := by
      rw [liouville_apply hs.ne_zero, moebius_apply_of_squarefree hs]
    have hmul := liouville_apply_mul k (v/k)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk), he] at hmul
    simp only [muReal, hmul, Int.cast_mul]
    ring
  · simp [muReal, moebius_eq_zero_of_not_squarefree hs]

/-- Move the two Liouville signs onto the complementary cofactors, leaving
nonnegative squarefree divisor coefficients. This also covers nonsquarefree inputs. -/
theorem joint_divisor_cofactor_signs (n m : ℕ) (F : ℝ → ℝ → ℝ) :
    (liouville n : ℝ) * (liouville m : ℝ) * jointDivisor n m F =
      ∑ d ∈ n.divisors, ∑ e ∈ m.divisors,
        (muReal d)^2 * (muReal e)^2 * (liouville (n/d) : ℝ) * (liouville (m/e) : ℝ) *
          F (Real.log d) (Real.log e) := by
  unfold jointDivisor
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  calc
    _ = ((liouville n : ℝ) * muReal d) * ((liouville m : ℝ) * muReal e) *
        F (Real.log d) (Real.log e) := by ring
    _ = _ := by rw [liouville_mu_divisor hd, liouville_mu_divisor he]; ring

/-- A function of either divisor coordinate alone is killed by the other divisor difference. -/
theorem joint_divisor_add_unary {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (F : ℝ → ℝ → ℝ) (h k : ℝ → ℝ) :
    jointDivisor n m (fun x y => F x y + h x + k y) = jointDivisor n m F := by
  unfold jointDivisor
  simp_rw [mul_add, sum_add_distrib]
  have hh : (∑ d ∈ n.divisors, ∑ e ∈ m.divisors,
      muReal d * muReal e * h (Real.log d)) = 0 := by
    apply sum_eq_zero
    intro d _
    simp only [mul_right_comm (muReal d) _ (h _), ← mul_sum, divisor_mu_zero hm, mul_zero]
  have hk : (∑ d ∈ n.divisors, ∑ e ∈ m.divisors,
      muReal d * muReal e * k (Real.log e)) = 0 := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul, divisor_mu_zero hn, zero_mul]
  rw [hh, hk, add_zero, add_zero]

/-- When all divisors of the smaller cofactor are on the logarithmic part of a
cutoff and multiples of the dominant prime receive zero, one full row collapses. -/
theorem dominant_prime_log_row {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0)
    (f : ℕ → ℝ)
    (hlo : ∀ d ∈ t.divisors, f d = Real.log d)
    (hhi : ∀ d ∈ (p*t).divisors, p ∣ d → f d = 0) :
    (∑ d ∈ (p*t).divisors, (muReal d)^2 * (liouville (p*t/d) : ℝ) * f d) =
      -(liouville (p*t) : ℝ) * vonMangoldt t := by
  have hsub : t.divisors ⊆ (p*t).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_left _ _),
      mul_ne_zero hp.ne_zero ht⟩
  calc
    _ = ∑ d ∈ t.divisors, (muReal d)^2 * (liouville (p*t/d) : ℝ) * f d := by
      symm
      apply sum_subset hsub
      intro d hd hout
      have hpd : p ∣ d := by
        by_contra h
        exact hout (Nat.mem_divisors.mpr ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
          (Nat.dvd_of_mem_divisors hd), ht⟩)
      rw [hhi d hd hpd, mul_zero]
    _ = (liouville (p*t) : ℝ) * (∑ d ∈ t.divisors, muReal d * Real.log d) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [hlo d hd, ← liouville_mu_divisor (hsub hd), mul_assoc]
    _ = _ := by rw [divisor_mu_log]; ring

/-- A proper nontrivial divisor of a semiprime leaves a prime cofactor. -/
theorem semiprime_proper_cofactor {n d : ℕ} (hk : cardFactors n = 2)
    (hd : d ∈ n.divisors) (hd₁ : 1 < d) (hdn : d < n) : (n/d).Prime := by
  have hv := Nat.dvd_of_mem_divisors hd
  have he := Nat.mul_div_cancel' hv
  have hq : 1 < n/d := by
    by_contra! h
    have hsmall := Nat.mul_le_mul_left d h
    rw [he, Nat.mul_one] at hsmall
    omega
  have hsum := cardFactors_mul (by omega : d ≠ 0) (by omega : n/d ≠ 0)
  rw [he, hk] at hsum
  have h₁ := cardFactors_pos_iff_one_lt.mpr hd₁
  have h₂ := cardFactors_pos_iff_one_lt.mpr hq
  apply cardFactors_eq_one_iff_prime.mp
  omega

/-- Apply a test in the physical prime-factor coordinates on the squarefree wheel units. -/
noncomputable def gatedJoint (W n m : ℕ) (F : ℝ → ℝ → ℝ) : ℝ :=
  if Squarefree n ∧ Squarefree m ∧ n.Coprime W ∧ m.Coprime W then
    jointDivisor n m (fun x y => F (x / Real.log n) (y / Real.log m))
  else 0

theorem normalized_mangoldt {n : ℕ} (hn : 1 < n) (hs : Squarefree n) :
    (Real.log n)⁻¹ * vonMangoldt n = primeIndicator n := by
  by_cases hp : n.Prime
  · have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    simp [primeIndicator, hp, vonMangoldt_apply_prime hp, hlog]
  · have hv := vonMangoldt_eq_zero_iff.mpr
      (fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,h⟩))
    simp [primeIndicator, hp, hv]

/-- At each pair of integers the normalized partition gives the exact prime-pair indicator. -/
theorem joint_prime_pair_partition {W n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hwn : n.Prime → n.Coprime W) (hwm : m.Prime → m.Coprime W)
    (F G : ℝ → ℝ → ℝ) (hfg : ∀ x y, (1-x-y)^2 = F x y + G (1-x) (1-y)) :
    2 * primeIndicator n * primeIndicator m =
      gatedJoint W n m F + (liouville n : ℝ) * (liouville m : ℝ) * gatedJoint W n m G := by
  by_cases hs : Squarefree n ∧ Squarefree m ∧ n.Coprime W ∧ m.Coprime W
  · have ln : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have lm : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
    let Fn := fun x y => F (x / Real.log n) (y / Real.log m)
    let Gn := fun x y => G (x / Real.log n) (y / Real.log m)
    have h := joint_divisor_split hn hm hs.1 hs.2.1 (Real.log n)⁻¹ (Real.log m)⁻¹ 1 Fn Gn (by
      intro x y
      dsimp only [Fn, Gn]
      rw [sub_div, sub_div, div_self ln, div_self lm, mul_comm (Real.log n)⁻¹,
        mul_comm (Real.log m)⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact hfg _ _)
    have en : liouville n = moebius n := by
      rw [liouville_apply hs.1.ne_zero, moebius_apply_of_squarefree hs.1]
    have em : liouville m = moebius m := by
      rw [liouville_apply hs.2.1.ne_zero, moebius_apply_of_squarefree hs.2.1]
    simp only [gatedJoint, if_pos hs, en, em]
    rw [← normalized_mangoldt hn hs.1, ← normalized_mangoldt hm hs.2.1]
    change _ = jointDivisor n m Fn + muReal n * muReal m * jointDivisor n m Gn
    rw [← h]
    ring
  · have hp : ¬(n.Prime ∧ m.Prime) :=
      fun h => hs ⟨h.1.squarefree, h.2.squarefree, hwn h.1, hwm h.2⟩
    by_cases h : n.Prime
    · have h' : ¬m.Prime := fun p => hp ⟨h,p⟩
      simp [gatedJoint, hs, primeIndicator, h']
    · simp [gatedJoint, hs, primeIndicator, h]

/-- The alternative full polynomial forces a logarithmic mark on each short divisor. -/
theorem joint_marked_prime_partition {W n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hwn : n.Prime → n.Coprime W) (hwm : m.Prime → m.Coprime W)
    (F G : ℝ → ℝ → ℝ) (hfg : ∀ x y, 2*(1-x)*(1-y) = F x y + G (1-x) (1-y)) :
    2 * primeIndicator n * primeIndicator m =
      gatedJoint W n m F + (liouville n : ℝ) * (liouville m : ℝ) * gatedJoint W n m G := by
  let F' := fun x y => F x y + (x^2-1) + y^2
  have h := joint_prime_pair_partition hn hm hwn hwm F' G (by
    intro x y
    dsimp only [F']
    linear_combination hfg x y)
  have he : gatedJoint W n m F' = gatedJoint W n m F := by
    unfold gatedJoint
    split
    · exact joint_divisor_add_unary hn hm (fun x y => F (x / Real.log n) (y / Real.log m))
        (fun x => (x / Real.log n)^2-1) (fun y => (y / Real.log m)^2)
    · rfl
  rwa [he] at h

/-- Strict positivity of the two actual joint sums yields central prime witnesses. -/
theorem goldbach_of_joint_partition {Y W : ℕ} (F G : ℝ → ℝ → ℝ)
    (hI : ∀ n ∈ central Y, 1 < n ∧ (n.Prime → n.Coprime W))
    (hfg : ∀ x y, (1-x-y)^2 = F x y + G (1-x) (1-y))
    (hpos : 0 < (∑ n ∈ central Y, gatedJoint W n (Y-n) F) +
      ∑ n ∈ central Y, (liouville n : ℝ) * (liouville (Y-n) : ℝ) * gatedJoint W n (Y-n) G) :
    ∃ p q : ℕ, p ∈ central Y ∧ q ∈ central Y ∧ p.Prime ∧ q.Prime ∧ p+q = Y := by
  apply goldbach_of_reflected_pos
  have hsum : 2 * reflectedSum Y primeIndicator primeIndicator =
      (∑ n ∈ central Y, gatedJoint W n (Y-n) F) +
      ∑ n ∈ central Y, (liouville n : ℝ) * (liouville (Y-n) : ℝ) * gatedJoint W n (Y-n) G := by
    rw [reflectedSum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have h₁ := hI n hn
    have h₂ := hI (Y-n) (central_reflect Y n hn).2
    rw [← mul_assoc]
    exact joint_prime_pair_partition h₁.1 h₂.1 h₁.2 h₂.2 F G hfg
  linarith

/-- The second moment weighted by character parity counts exactly reflected unit
pairs. The formula allows arbitrary complex weights and arbitrary sets of residues. -/
theorem target_character_parity_energy (q : ℕ) [NeZero q] (S : Finset (ZMod q))
    (hS : ∀ a ∈ S, IsUnit a) (w : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ (-1) * (star (∑ a ∈ S, w a * χ a) * (∑ b ∈ S, w b * χ b))) =
      (q.totient : ℂ) * ∑ a ∈ S, ∑ b ∈ S, if a = -b then star (w a) * w b else 0 := by
  classical
  have hinv (χ : DirichletCharacter ℂ q) (a : ZMod q) (ha : IsUnit a) : star (χ a) = χ a⁻¹ := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have he : χ a⁻¹ * χ a = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).2 rfl, map_one]
    exact (eq_inv_of_mul_eq_one_left he).symm
  simp_rw [star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  calc
    _ = (star (w a) * w b) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (-b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [hinv χ a (hS a ha), ← neg_one_mul b, map_mul]
      ring
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hS a ha) (-b)]
      split <;> ring

/-- Combining energies on a geometric sequence of scales multiplies each
individual spectral term by the polynomial in its scale ratio. -/
theorem finite_spectral_filter {ι : Type*} (S : Finset ι) (p : Polynomial ℂ) (w z : ι → ℂ) :
    (∑ h ∈ p.support, p.coeff h * ∑ j ∈ S, w j * (z j)^h) =
      ∑ j ∈ S, w j * p.eval (z j) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  ring

/-- The explicit filter retains the target coefficient and the prime pole
at every power, while killing coincident ordinates. -/
theorem gap_filter_special_values {k : ℕ} (hk : 0 < k) :
    let p : Polynomial ℂ := ((1-Polynomial.X)*(1+2*Polynomial.X))^k
    p.eval 0 = 1 ∧ p.eval (1/2) = 1 ∧ p.eval 1 = 0 := by
  simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, hk.ne']
  norm_num

end GoldbachBridge.RoughReflection
