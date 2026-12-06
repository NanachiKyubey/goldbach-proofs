import GoldbachBridge.PhysicalDivisors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- Expanding both Ramanujan sums allows one to subtract the mean of
each pair of divisibility conditions before applying any modulus cutoff. -/
theorem centered_ramanujan_pair (m n U V : ℕ) (hU : 1 < U) :
    divisorRamanujan m U * divisorRamanujan n V =
      ∑ u ∈ U.divisorsAntidiagonal, ∑ v ∈ V.divisorsAntidiagonal,
        moebius u.2 * moebius v.2 *
          ((if u.1 ∣ m ∧ v.1 ∣ n then (u.1 : ℤ)*v.1 else 0)-1) := by
  have hz : (∑ u ∈ U.divisorsAntidiagonal, moebius u.2) = 0 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ b => moebius b),
      ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
  have hconst : (∑ u ∈ U.divisorsAntidiagonal, ∑ v ∈ V.divisorsAntidiagonal,
      moebius u.2 * moebius v.2) = 0 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hz, zero_mul]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hconst, sub_zero]
  simp only [divisorRamanujan, ArithmeticFunction.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := V.divisorsAntidiagonal) (t := U.divisorsAntidiagonal)]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : u.1 ∣ m
  · by_cases hb : v.1 ∣ n
    · simp [divisorHit, ha, hb]
      ring
    · simp [divisorHit, ha, hb]
  · simp [divisorHit, ha]

/-- A private squarefree conductor can be opened without imposing an
exact gcd with the reflected integer. Its complementary factor has weight 1/e. -/
theorem private_open_coefficient (z e : ℕ) (hz : 0 < z)
    (he : Squarefree e) (hze : z.Coprime e) :
    (moebius (z*e) : ℚ) * moebius e * z / ((z : ℚ)*e) = (moebius z : ℚ)/e := by
  have he' : (moebius e : ℚ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree he
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [isMultiplicative_moebius.map_mul_of_coprime hze, Int.cast_mul]
  by_cases he0 : (e : ℚ) = 0
  · simp [he0]
  · field_simp
    linear_combination (moebius z : ℚ) * he'

/-- All nonprincipal characters give the progression indicator minus the
unit-density term, even at a nonunit input. -/
theorem nonprincipal_cofactor_kernel {Q : ℕ} [NeZero Q] (t x : ZMod Q) (ht : IsUnit t) :
    (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)), χ t⁻¹ * χ x) =
      (if t = x then (Q.totient : ℂ) else 0) - (if IsUnit x then 1 else 0) := by
  classical
  have hall := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ht x
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset (DirichletCharacter ℂ Q)))
    (fun χ : DirichletCharacter ℂ Q => χ t⁻¹ * χ x) (Finset.mem_univ 1)
  have ht' : IsUnit t⁻¹ := by
    obtain ⟨u, rfl⟩ := ht
    rw [ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hx : (1 : DirichletCharacter ℂ Q) x = if IsUnit x then 1 else 0 := by
    by_cases h : IsUnit x
    · simp [h, MulChar.one_apply h]
    · simp [h, MulChar.map_nonunit _ h]
  rw [← hall, ← hsum, MulChar.one_apply ht', hx, one_mul, add_sub_cancel_right]

/-- The Möbius sieve in the principal-character projection has exactly
the Euler unit density of the original modulus. -/
theorem reciprocal_moebius_density (Q : ℕ) (hQ : 0 < Q) (hsq : Squarefree Q) :
    ∑ d ∈ Q.divisors, (moebius d : ℚ)/d = (Q.totient : ℚ)/Q := by
  let f : ArithmeticFunction ℚ := ⟨fun d => (d : ℚ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b hab
    simp [f, mul_comm]
  have h := hf.prodPrimeFactors_one_sub_of_squarefree f hsq
  rw [Nat.totient_eq_mul_prod_factors]
  have hn : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [mul_div_cancel_left₀ _ hn]
  simpa [f, div_eq_mul_inv] using h.symm

/-- Counting the principal unit projection with arbitrary rational
endpoints changes the continuous length by at most a divisor error. -/
theorem principal_sieve_rational_interval (x y : ℚ) (hxy : x ≤ y)
    (Q : ℕ) (hQ : 0 < Q) (hsq : Squarefree Q) :
    |(∑ d ∈ Q.divisors, (moebius d : ℚ)*cofactorClassCount ⌊x⌋ ⌊y⌋ 0 1 d) -
       (y-x)*((Q.totient : ℚ)/Q)| ≤ (Q.divisors.card : ℚ)+1 := by
  let density := (Q.totient : ℚ)/Q
  have hd : 0 ≤ density := by dsimp [density]; positivity
  have hd' : density ≤ 1 := by
    dsimp [density]
    rw [div_le_one (by exact_mod_cast hQ)]
    exact_mod_cast Nat.totient_le Q
  have h := unit_fiber_sieve_error ⌊x⌋ ⌊y⌋ 0 1 Q (Int.floor_mono hxy) (by decide)
    (Nat.coprime_one_left Q)
  rw [reciprocal_moebius_density Q hQ hsq] at h
  simp only [Nat.cast_one, div_one, Int.cast_sub] at h
  have hround : |((⌊y⌋ : ℚ)-(⌊x⌋ : ℚ))-(y-x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  change |_- (y-x)*density| ≤ _
  have he : |(((⌊y⌋ : ℚ)-(⌊x⌋ : ℚ))-(y-x))*density| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_right hround hd).trans (by simpa using hd')
  rw [show (∑ d ∈ Q.divisors, (moebius d : ℚ)*cofactorClassCount ⌊x⌋ ⌊y⌋ 0 1 d) -
      (y-x)*density =
      ((∑ d ∈ Q.divisors, (moebius d : ℚ)*cofactorClassCount ⌊x⌋ ⌊y⌋ 0 1 d) -
      ((⌊y⌋ : ℚ)-(⌊x⌋ : ℚ))*density) + (((⌊y⌋ : ℚ)-(⌊x⌋ : ℚ))-(y-x))*density by ring]
  exact (abs_add_le ..).trans (add_le_add h he)

/-- The length term in the switched principal character is exactly the
CRT density on a sharp cofactor interval. -/
theorem principal_cofactor_length {n s G a b Q k₀ k₁ : ℚ}
    (hs : 0 < s) (hG : 0 < G) (ha : 0 < a) (hb : 0 < b)
    (hQ : G*Q = s*a) :
    ((n-s*k₀)/(G*b)-(n-s*k₁)/(G*b))/Q = (k₁-k₀)/(a*b) := by
  have hQ' : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; nlinarith
  field_simp
  linear_combination (k₀-k₁)*hQ

/-- A family specified by local order on a cyclic character group has
at most B times the divisor count of the group size many elements. -/
theorem bounded_local_order_card (G : Type*) [Group G] [Fintype G] [IsCyclic G] (B : ℕ) :
    (Finset.univ.filter (fun x : G => orderOf x ≤ B)).card ≤
      (Fintype.card G).divisors.card * B := by
  let D := (Fintype.card G).divisors.filter (· ≤ B)
  have hs : Finset.univ.filter (fun x : G => orderOf x ≤ B) =
      Finset.univ.filter (fun x : G => orderOf x ∈ D) := by
    ext x
    simp [D, orderOf_dvd_card, Fintype.card_ne_zero]
  rw [hs, ← Finset.sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _d ∈ D, B := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdiv, hB⟩ := Finset.mem_filter.mp hd
      rw [IsCyclic.card_orderOf_eq_totient (α := G) (Nat.dvd_of_mem_divisors hdiv)]
      exact (Nat.totient_le d).trans hB
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le ..)

/-- The mediant of adjacent tested cutoffs is strictly between them.
Its denominator is the sum of their denominators. -/
theorem physical_gate_separator {a b c d : ℚ} (hb : 0 < b) (hd : 0 < d)
    (h : a/b < c/d) :
    a/b < (a+c)/(b+d) ∧ (a+c)/(b+d) < c/d := by
  have hbd : 0 < b+d := add_pos hb hd
  rw [div_lt_div_iff₀ hb hd] at h
  rw [div_lt_div_iff₀ hb hbd, div_lt_div_iff₀ hbd hd]
  constructor <;> linarith only [h]

/-- The physical cutoff, once a rational separator b/d is chosen, is a
single product bound with a translated factor. No rounding of k is involved. -/
theorem shifted_physical_product {n s A x G D y b d : ℚ} (hd : 0 < d) :
    n-G*D*x*y ≤ s*(b/d)*A*x ↔ d*n ≤ x*(d*G*D*y+s*b*A) := by
  rw [show s*(b/d)*A*x = (s*b*A*x)/d by ring, le_div_iff₀ hd]
  constructor <;> intro h <;> linarith only [h]

/-- Distinct shifted logarithms on the same axis have reciprocal spacing
controlled by the upper endpoint, including a nonnegative translation. -/
theorem shifted_log_spacing {a b θ H : ℝ} (ha : 0 < a+θ) (hab : a < b)
    (hH : b+θ ≤ H) :
    (b-a)/H ≤ Real.log (b+θ) - Real.log (a+θ) := by
  have hb : 0 < b+θ := by linarith
  calc
    (b-a)/H ≤ (b-a)/(b+θ) :=
      div_le_div_of_nonneg_left (by linarith) hb hH
    _ = 1-((b+θ)/(a+θ))⁻¹ := by field_simp; ring
    _ ≤ Real.log ((b+θ)/(a+θ)) := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    _ = _ := Real.log_div hb.ne' ha.ne'

/-- The Mellin phase at logarithmic frequency w. -/
noncomputable def mellinPhase (w t : ℝ) : ℂ := Complex.exp ((w : ℂ)*Complex.I*t)

theorem mellin_phase_pair (x y t : ℝ) :
    mellinPhase x t * star (mellinPhase y t) = mellinPhase (x-y) t := by
  change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Exact integration gives the off-diagonal estimate over any real
interval. At frequency zero the length is retained. -/
theorem mellin_kernel_bound {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    ‖∫ t in a..b, mellinPhase w t‖ ≤ if w = 0 then b-a else 2/|w| := by
  by_cases h : w = 0
  · subst w
    simp [mellinPhase]
    rw [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hab)]
  · have hn : (w : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have hnorm (t : ℝ) : ‖Complex.exp ((w : ℂ)*Complex.I*t)‖ = 1 := by
      rw [show (w : ℂ)*Complex.I*t = ((w*t : ℝ) : ℂ)*Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [if_neg h, mellinPhase, integral_exp_mul_complex hn, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    apply div_le_div_of_nonneg_right _ (abs_nonneg w)
    exact (norm_sub_le ..).trans (by rw [hnorm, hnorm]; norm_num)

/-- Off-diagonal entry for the translated cofactor itself. The numerator
depends only on the upper bound for the shifted interval. -/
theorem shifted_mellin_off_diagonal {a b x y θ L : ℝ} (hab : a ≤ b)
    (hx : 0 < x+θ) (hxy : x < y) (hL : y+θ ≤ L) :
    ‖∫ t in a..b, mellinPhase (Real.log (y+θ)-Real.log (x+θ)) t‖ ≤ 2*L/(y-x) := by
  have hpos : 0 < L := by linarith
  have hd : 0 < y-x := sub_pos.mpr hxy
  have hs := shifted_log_spacing hx hxy hL
  have hf := (div_pos hd hpos).trans_le hs
  have hk := mellin_kernel_bound hab (Real.log (y+θ)-Real.log (x+θ))
  rw [if_neg hf.ne', abs_of_pos hf] at hk
  apply hk.trans
  rw [div_le_div_iff₀ hf hd]
  have hd' := (div_le_iff₀ hpos).mp hs
  linarith only [hd']

/-- Continuous mean square for arbitrary complex coefficients on any
finite set of log frequencies. The bound includes coincident frequencies. -/
theorem mellin_gram_integral_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ) (c : ι → ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖∑ i ∈ S, c i * mellinPhase (w i) t‖^2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖c i‖*‖c j‖*
        (if w i - w j = 0 then b-a else 2/|w i-w j|) := by
  let A (i j : ι) (t : ℝ) := (c i * star (c j)) * mellinPhase (w i-w j) t
  have hgram (t : ℝ) : ((‖∑ i ∈ S, c i * mellinPhase (w i) t‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, A i j t := by
    simpa only [Finset.sum_singleton, mellin_phase_pair, A] using
      complex_gram_sum S ({t} : Finset ℝ) (fun i v => mellinPhase (w i) v) c
  have hc (i j : ι) : Continuous (A i j) := by
    dsimp [A, mellinPhase]
    fun_prop
  have he : (∫ t in a..b, ((‖∑ i ∈ S, c i * mellinPhase (w i) t‖^2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) * ∫ t in a..b, mellinPhase (w i-w j) t := by
    simp_rw [hgram]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable ..)]
      simp [A]
    · intro i hi
      exact (continuous_finsetSum S (fun j _ => hc i j)).intervalIntegrable ..
  rw [intervalIntegral.integral_ofReal] at he
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume) hab
    (fun t : ℝ => sq_nonneg ‖∑ i ∈ S, c i * mellinPhase (w i) t‖)
  rw [← Complex.norm_of_nonneg hn, he]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j hj
  simp only [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (mellin_kernel_bound hab _) (by positivity)

/-- Combining a `sqrt(J)` bound and a `sqrt(H/J)` bound costs at most
the fourth root of the length, uniformly in the Mellin height. -/
theorem shifted_height_interpolation {H J : ℝ} (hH : 0 < H) (hJ : 0 < J) :
    min (Real.sqrt J) (Real.sqrt (H/J)) ≤ Real.sqrt (Real.sqrt H) := by
  by_cases h : J ≤ Real.sqrt H
  · exact (min_le_left ..).trans (Real.sqrt_le_sqrt h)
  · apply (min_le_right ..).trans (Real.sqrt_le_sqrt ?_)
    apply (div_le_iff₀ hJ).mpr
    calc H = Real.sqrt H * Real.sqrt H := (Real.mul_self_sqrt hH.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.sqrt_nonneg _)

/-- The limiting exponent in the shifted estimate leaves room for an
entire family of size Y^(7/20) throughout the three marked ranges. -/
theorem shifted_family_exponent {ρ : ℚ} (hρ : ρ ≤ 333/1000) :
    1/2 + (1/2 + 9*ρ/40)/4 + 7/20 < 994/1000 := by linarith

/-- After dividing out G and r, the moving target on the marked prime
is the reduction of the rational number n/G. -/
theorem marked_unit_target (n r s G t : ℤ) (ht : G*t = -n*(s-r)) :
    s ∣ G*t-r*n := ⟨-n, by linear_combination ht⟩

/-- A multiplicative grid exceeding the size of its subgroup supplies
two different exponent vectors with the same modular product. -/
theorem marked_subgroup_grid_collision {G : Type*} [CommMonoid G] [Fintype G]
    (d m : ℕ) (g : Fin d → G) (h : Fintype.card G < (m+1)^d) :
    ∃ i j : Fin d → Fin (m+1), i ≠ j ∧
      (∏ a, g a ^ (i a).val) = ∏ a, g a ^ (j a).val := by
  exact Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin d → Fin (m+1) => ∏ a, g a ^ (i a).val) (by simpa using h)

/-- Distinct exceptional primes in a dyad are charged once to a product
of nonzero integer differences, even if they have several grid witnesses. -/
theorem exceptional_prime_product {ι : Type*} (S : Finset ℕ) (D : Finset ι)
    (f : ι → ℕ) (R : ℕ) (hpos : ∀ v ∈ D, 0 < f v)
    (hS : ∀ p ∈ S, p.Prime ∧ R ≤ p ∧ ∃ v ∈ D, p ∣ f v) :
    R^S.card ≤ ∏ v ∈ D, f v := by
  have hd : ∏ p ∈ S, p ∣ ∏ v ∈ D, f v := by
    apply Finset.prod_primes_dvd _ (fun p hp => (hS p hp).1.prime)
    intro p hp
    obtain ⟨v, hv, hdv⟩ := (hS p hp).2.2
    exact hdv.trans (Finset.dvd_prod_of_mem f hv)
  calc
    R^S.card = ∏ _p ∈ S, R := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (by simp) (fun p hp => (hS p hp).2.1)
    _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos hpos) hd

end GoldbachBridge.RoughReflection
