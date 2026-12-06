import GoldbachBridge.CenteredCofactors
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Factorization.Basic

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Centering one opened CRT class discards exactly its zero Fourier frequency. -/
theorem opened_additive_frequencies {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ m ∈ (univ.erase (0 : ZMod q)), ZMod.stdAddChar (x * m) =
      (if x = 0 then (q : ℂ) else 0) - 1 := by
  have hall : ∑ m : ZMod q, ZMod.stdAddChar (x * m) =
      if x = 0 then (q : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
  have he := sum_erase_add (s := (univ : Finset (ZMod q)))
    (fun m => ZMod.stdAddChar (x * m)) (mem_univ 0)
  rw [hall] at he
  simpa using (eq_sub_of_add_eq he)

/-- The positive sign in the reciprocal phase uses h = s-r. This equality
modulo one holds for every signed frequency and every integration point. -/
theorem opened_reciprocal_phase {n r s a b t v i : ℤ} (hs : s ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : s*t-n = b*v) (h₂ : a ∣ r*t-n)
    (hi : s*a ∣ r*b*i-1) (m k : ℤ) :
    ∃ j : ℤ, (m : ℚ)*(t-k)/(a*b) =
      m*(n/s-k)/(a*b) + m*n*((s : ℚ)-r)*i/(s*a) + j := by
  obtain ⟨j, hj⟩ := rational_reciprocal_root hs hb ha h₁ h₂ hi
  refine ⟨m*j, ?_⟩
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast at *
  field_simp at hj ⊢
  linear_combination (m : ℚ) * hj

/-- The modular difference of two ratios has the integer cross determinant
as its numerator. This works in a residue ring of arbitrary modulus. -/
theorem reciprocal_ratio_difference {R : Type*} [CommRing R] (m n : R) (z w : Rˣ) :
    (m * (↑z⁻¹ : R) - n * (↑w⁻¹ : R)) * ((z : R) * w) = m*w - n*z := by
  calc
    _ = m*w*((↑z⁻¹ : R)*z) - n*z*((↑w⁻¹ : R)*w) := by ring
    _ = _ := by simp

/-- Each positive cross product has at most one representation for
each possible first factor. -/
theorem opened_product_fiber (M Z : Finset ℕ) {t : ℕ} (ht : t ≠ 0) :
    ((M ×ˢ Z).filter (fun x => x.1*x.2 = t)).card ≤ t.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, (mem_filter.mp hx).2.symm⟩, ht⟩
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy he
    change a = a' at he
    subst a'
    have hx' : a*b = t := (mem_filter.mp hx).2
    have hy' : a*b' = t := (mem_filter.mp hy).2
    have ha : 0 < a := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hx'
      exact ht hx'.symm
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha (hx'.trans hy'.symm))

/-- The gcd cost of all positive offsets, with no assumption that the
interval is shorter than the modulus. -/
theorem sum_offset_gcd_le (X Q : ℕ) (hQ : Q ≠ 0) :
    ∑ t ∈ Ioc 0 X, t.gcd Q ≤ X * Q.divisors.card := by
  calc
    _ ≤ ∑ t ∈ Ioc 0 X, ∑ d ∈ Q.divisors, (if d ∣ t then d else 0) := by
      apply sum_le_sum
      intro t _
      have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t Q, hQ⟩
      simpa [Nat.gcd_dvd_left] using
        (single_le_sum (f := fun d => if d ∣ t then d else 0) (fun _ _ => Nat.zero_le _) hmem)
    _ = ∑ d ∈ Q.divisors, X / d * d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      rfl
    _ ≤ ∑ _ ∈ Q.divisors, X := sum_le_sum (fun d _ => Nat.div_mul_le_self X d)
    _ = _ := by simp [mul_comm]

/-- Counting both signs of a nonzero cross-product difference only costs
twice the positive triangular estimate below. -/
theorem sum_lower_difference_gcd_le (X Q : ℕ) (hQ : Q ≠ 0) :
    ∑ v ∈ Ioc 0 X, ∑ w ∈ Ico 0 v, (v-w).gcd Q ≤ X^2 * Q.divisors.card := by
  have hrow (v : ℕ) (hv : v ≤ X) :
      ∑ w ∈ Ico 0 v, (v-w).gcd Q ≤ X * Q.divisors.card := by
    calc
      _ = ∑ t ∈ (Ico 0 v).image (fun w => v-w), t.gcd Q := by
        symm
        rw [sum_image]
        intro a ha b hb he
        have ha' := (mem_Ico.mp ha).2
        have hb' := (mem_Ico.mp hb).2
        dsimp at he
        omega
      _ ≤ ∑ t ∈ Ioc 0 X, t.gcd Q := by
        apply sum_le_sum_of_subset
        intro t ht
        obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
        have hw' := (mem_Ico.mp hw).2
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      _ ≤ _ := sum_offset_gcd_le X Q hQ
  calc
    _ ≤ ∑ _ ∈ Ioc 0 X, X * Q.divisors.card :=
      sum_le_sum (fun v hv => hrow v (mem_Ioc.mp hv).2)
    _ = _ := by simp [sq, mul_assoc]

/-- Positive offsets with gcd at least H have reciprocal density at most
the divisor count divided by H, on each dyadic interval. -/
theorem large_gcd_count (X Q H : ℕ) (hQ : Q ≠ 0) :
    H * ((Ioc 0 X).filter (fun x => H ≤ x.gcd Q)).card ≤ X * Q.divisors.card := by
  let S := (Ioc 0 X).filter (fun x => H ≤ x.gcd Q)
  calc
    _ = ∑ _x ∈ S, H := by simp [S, mul_comm]
    _ ≤ ∑ x ∈ S, x.gcd Q := sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ Ioc 0 X, x.gcd Q := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := sum_offset_gcd_le X Q hQ

/-- Any two physical hits of the assigned parts of a fixed target divisor
lie in the same class modulo the product of those two parts. -/
theorem assigned_target_divisor_spacing {a b r s n k j : ℤ}
    (hab : IsCoprime a b) (har : IsCoprime a r) (hbs : IsCoprime b s)
    (hak : a ∣ n-r*k) (haj : a ∣ n-r*j) (hbk : b ∣ n-s*k) (hbj : b ∣ n-s*j) :
    a*b ∣ k-j := by
  apply hab.mul_dvd
  · apply har.dvd_of_dvd_mul_left
    convert dvd_sub haj hak using 1
    ring
  · apply hbs.dvd_of_dvd_mul_left
    convert dvd_sub hbj hbk using 1
    ring

/-- Cauchy on the weighted prime axis permits enlargement only inside
the positive square. The resulting correlations use the full unit interval. -/
theorem opened_correlation_bound {ι κ : Type*} (P T : Finset ι) (I : Finset κ)
    (sub : P ⊆ T) (a : ι → ℂ) (b : κ → ℂ) (E : κ → ι → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ i ∈ I, ‖b i‖ ≤ 1) :
    ‖∑ p ∈ P, a p * ∑ i ∈ I, b i * E i p‖^2 ≤
      (P.card : ℝ) * ∑ i ∈ I, ∑ j ∈ I, ‖∑ t ∈ T, E i t * star (E j t)‖ := by
  let F p := ∑ i ∈ I, b i * E i p
  have hnorm : ‖∑ p ∈ P, a p * F p‖ ≤ ∑ p ∈ P, ‖F p‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro p hp
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha p hp)
  have hgram : ∑ t ∈ T, ‖F t‖^2 ≤
      ∑ i ∈ I, ∑ j ∈ I, ‖∑ t ∈ T, E i t * star (E j t)‖ := by
    have hpos : 0 ≤ ∑ t ∈ T, ‖F t‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [← Complex.norm_of_nonneg hpos, complex_gram_sum I T E b]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    simp only [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (hb i hi) (norm_nonneg _) (hb j hj))
  calc
    _ ≤ (∑ p ∈ P, ‖F p‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (P.card : ℝ) * ∑ p ∈ P, ‖F p‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (P.card : ℝ) * ∑ t ∈ T, ‖F t‖^2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hgram (by positivity)

/-- Group by the first CRT residue before squaring. The phase from that
factor depends only on the residue class and then drops out of the bound. -/
theorem cofactor_residue_cauchy {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Finset ι) (c : ι → κ) (a : κ → ℂ) (E : ι → ℂ)
    (ha : ∀ v, ‖a v‖ ≤ 1) :
    ‖∑ x ∈ I, a (c x) * E x‖^2 ≤ (Fintype.card κ : ℝ) *
      ∑ v : κ, ‖∑ x ∈ I.filter (fun x => c x = v), E x‖^2 := by
  let F v := ∑ x ∈ I.filter (fun x => c x = v), E x
  have he : (∑ v, a v * F v) = ∑ x ∈ I, a (c x) * E x := by
    simp only [F, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  have h : ‖∑ v, a v * F v‖ ≤ ∑ v, ‖F v‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro v _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha v)
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by simpa [F] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => ‖F v‖)))

/-- In the first marked range, orient the larger opened divisor toward the
two axes. The slack allows dyad constants, logarithms and wheel factors. -/
theorem first_marked_band_exponents {ρ a b p l q : ℚ}
    (hr : 1/8 ≤ ρ ∧ ρ ≤ 1/6) (hab : a ≤ b)
    (hl : l = ρ+a+b-1) (hband : 0 ≤ l ∧ l ≤ 1/100)
    (hp : 3285/10000 ≤ p ∧ p ≤ 3345/10000) (hq : ρ ≤ q ∧ q ≤ ρ+a) :
    (b-p-l)/2 > 1/200 ∧ (2*p-q)/4-l > 1/200 ∧ q/2-l > 1/200 := by
  obtain ⟨_, _⟩ := hr
  obtain ⟨_, _⟩ := hp
  obtain ⟨_, _⟩ := hband
  obtain ⟨_, _⟩ := hq
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Use direct completion for short complementary moduli and one
residue-class differencing step for long ones, with strictly positive slack. -/
theorem factored_marked_band_exponents {ρ a b p l v η δ : ℚ}
    (hab : a ≤ b) (hl : l = ρ+a+b-1) (hlHi : l ≤ η)
    (hr : 1/8 ≤ ρ) (hp : 3285/10000 ≤ p ∧ p ≤ 3345/10000)
    (hv : 0 ≤ v ∧ v ≤ 1/2)
    (h : (ρ ≤ 1/4 ∧ η = 1/100 ∧ δ = 9/1000) ∨
         (ρ ≤ 13/40 ∧ η = 1/2000 ∧ δ = 3/10000)) :
    (b-p-l)/2 > δ ∧
    (v ≤ 1/5 → (2*p-ρ-v)/4-l > δ ∧ (ρ+v)/2-l > δ) ∧
    (1/5 ≤ v → (p-ρ)/4-l > δ ∧ (2*p-v)/8-l > δ ∧ v/8-l > δ) := by
  obtain ⟨_, _⟩ := hp
  obtain ⟨_, _⟩ := hv
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    refine ⟨by linarith, fun _ => ⟨by linarith, by linarith⟩,
      fun _ => ⟨by linarith, by linarith, by linarith⟩⟩

/-- A side with no required prime has only the private and small divisors.
Even mixed cutoff choices leave a fixed direct-completion margin. -/
theorem single_required_prime_exponents {ρ a b p l q : ℚ}
    (hr : 1/8 ≤ ρ ∧ ρ ≤ 333/1000) (ha : a ≤ 1715/10000)
    (hb : b ≤ 506/1000) (hp : 3285/10000 ≤ p ∧ p ≤ 3345/10000)
    (hl : l = ρ+a+b-1) (hq : ρ ≤ q ∧ q ≤ ρ+a) :
    l ≤ 105/10000 ∧ (b-p-l)/2 > 27/1000 ∧
      (2*p-q)/4-l > 27/1000 ∧ q/2-l > 27/1000 := by
  obtain ⟨_, _⟩ := hr
  obtain ⟨_, _⟩ := hp
  obtain ⟨_, _⟩ := hq
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- With two lower-window primes in the upper marked range, at least one
orientation separates the half-modulus exponent from its prime exponent. -/
theorem two_lower_prime_orientations {ρ a b p t : ℚ} (hr : 13/40 ≤ ρ)
    (hprod : 1 ≤ ρ+a+b) (hp : p ≤ 3305/10000) (ht : t ≤ 3305/10000) :
    2*t + 14/10000 < ρ+a ∨ 2*p + 14/10000 < ρ+b := by
  by_contra! h
  obtain ⟨_, _⟩ := h
  linarith

end GoldbachBridge.RoughReflection
