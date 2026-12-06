import GoldbachBridge.ResonantRays
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

/-- In a matched channel the physical inequality implies the separate
order cap as soon as the upper bound on the full conductor has enough slack. -/
theorem order_cap_from_hit {q k M δ L : ℝ} (hk : 0 < k)
    (hhit : q*k ≤ M*δ) (hcap : M*δ ≤ L*k) : q ≤ L :=
  le_of_mul_le_mul_right (hhit.trans hcap) hk

/-- The two original divisibility tests are one progression in the
remaining cofactor, including for targets with common factors. -/
theorem reflected_hit_progression (n r s a b u : ℤ) (hs : s ≠ 0)
    (hcop : IsCoprime s r) :
    s*a ∣ r*(b*u)+(s-r)*n ↔ ∃ k : ℤ, n-s*k = b*u ∧ a ∣ n-r*k := by
  constructor
  · rintro ⟨v, hv⟩
    have hd : s ∣ r*(n-b*u) := ⟨n-a*v, by linear_combination -hv⟩
    obtain ⟨k,hk⟩ := hcop.dvd_of_dvd_mul_left hd
    have he : s*(n-r*k) = s*(a*v) := by linear_combination hv+r*hk
    exact ⟨k, by linear_combination hk, ⟨v, mul_left_cancel₀ hs he⟩⟩
  · rintro ⟨k, hk, v, hv⟩
    exact ⟨v, by linear_combination s*hv-r*hk⟩

/-- Strip the full common divisor from a progression before expanding
on units. The unweighted cofactor supplies all of this divisor. -/
theorem cofactor_unit_reduction (G Q A u v : ℤ) (hG : G ≠ 0)
    (hA : IsCoprime G A) :
    G*Q ∣ A*u+G*v ↔ ∃ y : ℤ, u = G*y ∧ Q ∣ A*y+v := by
  constructor
  · rintro ⟨w, hw⟩
    have hu : G ∣ A*u := ⟨Q*w-v, by linear_combination hw⟩
    obtain ⟨y, hy⟩ := hA.dvd_of_dvd_mul_left hu
    have heq : G*(A*y+v) = G*(Q*w) := by linear_combination hw-A*hy
    exact ⟨y, hy, ⟨w, mul_left_cancel₀ hG heq⟩⟩
  · rintro ⟨y, rfl, w, hw⟩
    exact ⟨w, by linear_combination G*hw⟩

/-- A uniform error strictly below one on every (possibly empty)
half-open interval for any one residue of the cofactor. -/
theorem interval_residue_error (a b m v : ℤ) (hab : a ≤ b) (hm : 0 < m) :
    |((((Finset.Ioc a b).filter (fun x => x ≡ v [ZMOD m])).card : ℕ) : ℚ) -
        ((b-a : ℤ) : ℚ)/m| < 1 := by
  let x : ℚ := ((a : ℚ)-v)/m
  let y : ℚ := ((b : ℚ)-v)/m
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hxy : x ≤ y := div_le_div_of_nonneg_right
    (sub_le_sub_right (by exact_mod_cast hab) _) hm'.le
  have hcard : (((Finset.Ioc a b).filter (fun z => z ≡ v [ZMOD m])).card : ℤ) =
      ⌊y⌋-⌊x⌋ := (Int.Ioc_filter_modEq_card a b hm v).trans
        (max_eq_left (sub_nonneg.mpr (Int.floor_le_floor hxy)))
  have hc : (((Finset.Ioc a b).filter (fun z => z ≡ v [ZMOD m])).card : ℚ) =
      (⌊y⌋ : ℚ)-(⌊x⌋ : ℚ) := by exact_mod_cast hcard
  have hdiff : ((b-a : ℤ) : ℚ)/m = y-x := by dsimp [x,y]; push_cast; ring
  rw [hc, hdiff, abs_lt]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x,
    Int.lt_floor_add_one y]

/-- One CRT class imposes both the retained congruence and each divisor
in the sieve for the omitted unit primes. -/
theorem coprime_joint_residue (m d v : ℤ) (hc : IsCoprime m d) :
    ∃ w : ℤ, ∀ y : ℤ, (y ≡ v [ZMOD m] ∧ d ∣ y) ↔ y ≡ w [ZMOD m*d] := by
  have hmul {x : ℤ} (h₁ : m ∣ x) (h₂ : d ∣ x) := hc.mul_dvd h₁ h₂
  obtain ⟨a,b,hu⟩ := hc
  let w := b*d*v
  have hm : m ∣ w-v := ⟨-a*v, by dsimp [w]; linear_combination v*hu⟩
  have hd : d ∣ w := ⟨b*v, by dsimp [w]; ring⟩
  refine ⟨w, fun y => ?_⟩
  have hmod (q x z : ℤ) : x ≡ z [ZMOD q] ↔ q ∣ x-z := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  rw [hmod, hmod]
  constructor
  · rintro ⟨hy,hy'⟩
    apply hmul
    · simpa using dvd_sub hy hm
    · exact dvd_sub hy' hd
  · intro hy
    have h₁ := (dvd_mul_right m d).trans hy
    have h₂ := (dvd_mul_left d m).trans hy
    exact ⟨by simpa using dvd_add h₁ hm, by simpa using dvd_add h₂ hd⟩

noncomputable def cofactorClassCount (a b v : ℤ) (m d : ℕ) : ℕ :=
  ((Finset.Ioc a b).filter (fun y => y ≡ v [ZMOD (m : ℤ)] ∧ (d : ℤ) ∣ y)).card

/-- Interval discrepancy for the divisor expansion of an entire unit
fiber, uniform in the representative and in the endpoints. -/
theorem unit_fiber_sieve_error (a b v : ℤ) (m E : ℕ)
    (hab : a ≤ b) (hm : 0 < m) (hc : m.Coprime E) :
    |(∑ d ∈ E.divisors, (moebius d : ℚ)*cofactorClassCount a b v m d) -
      ((b-a : ℤ) : ℚ)/m * ∑ d ∈ E.divisors, (moebius d : ℚ)/d| ≤ E.divisors.card := by
  let err (d : ℕ) := (cofactorClassCount a b v m d : ℚ) - ((b-a : ℤ) : ℚ)/m/d
  have he (d : ℕ) (hd : d ∈ E.divisors) : |err d| ≤ 1 := by
    obtain ⟨w,hw⟩ := coprime_joint_residue m d v
      (hc.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)).isCoprime
    have hprod : 0 < (m : ℤ)*d := by exact_mod_cast Nat.mul_pos hm (Nat.pos_of_mem_divisors hd)
    have hh := (interval_residue_error a b _ w hab hprod).le
    have heq : cofactorClassCount a b v m d =
        ((Finset.Ioc a b).filter (fun y => y ≡ w [ZMOD (m : ℤ)*d])).card := by
      unfold cofactorClassCount
      congr 1
      ext y
      simp only [Finset.mem_filter, hw]
    simpa only [err, heq, Int.cast_mul, Int.cast_natCast, div_div] using hh
  calc
    _ = |∑ d ∈ E.divisors, (moebius d : ℚ)*err d| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      dsimp [err]
      ring
    _ ≤ ∑ d ∈ E.divisors, |(moebius d : ℚ)*err d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ E.divisors, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hμ : |(moebius d : ℚ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      simpa using mul_le_mul hμ (he d hd) (abs_nonneg _) (by norm_num)
    _ = _ := by simp

/-- In CRT coordinates summing the entire complementary character group
imposes its exact residue and leaves the local family with denominator φ(B). -/
theorem local_character_fiber {B D : ℕ} [NeZero B] [NeZero D] (hBD : B.Coprime D)
    (Ξ : Finset (DirichletCharacter ℂ B)) (t x : ZMod B) (u y : ZMod D) (hu : IsUnit u) :
    (∑ ξ ∈ Ξ, ∑ χ : DirichletCharacter ℂ D,
      (ξ t⁻¹ * ξ x) * (χ u⁻¹ * χ y)) / ((B*D).totient : ℂ) =
      if u = y then (∑ ξ ∈ Ξ, ξ t⁻¹ * ξ x) / (B.totient : ℂ) else 0 := by
  classical
  simp_rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu y]
  rw [Nat.totient_mul hBD, Nat.cast_mul]
  have hd : (D.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos D)).ne'
  by_cases he : u = y
  · simp only [if_pos he, ← Finset.sum_mul]
    field_simp
  · simp [he]

/-- Passing from complete unit fibers to a nontrivial exact conductor
annihilates their common interval main term. -/
theorem exact_conductor_interval_error (c : ℕ) (hc : 1 < c) (F : ℕ → ℚ)
    (main δ : ℚ) (hF : ∀ d ∈ c.divisors, |F (c/d)-main| ≤ δ) :
    |∑ d ∈ c.divisors, (moebius d : ℚ)*F (c/d)| ≤ (c.divisors.card : ℚ)*δ := by
  have hzero : (∑ d ∈ c.divisors, (moebius d : ℚ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
    simp
  have hd : (∑ d ∈ c.divisors, (moebius d : ℚ)*F (c/d)) =
      ∑ d ∈ c.divisors, (moebius d : ℚ)*(F (c/d)-main) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
  rw [hd]
  calc
    _ ≤ ∑ d ∈ c.divisors, |(moebius d : ℚ)*(F (c/d)-main)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ c.divisors, δ := by
      apply Finset.sum_le_sum
      intro d hdc
      rw [abs_mul]
      have hh : |(moebius d : ℚ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (by simpa using hF d hdc)
    _ = _ := by simp

/-- The local sign left by a complete cube in a single long missing
factor is exactly the reciprocal of the squarefree cube modulus. -/
theorem private_divisor_cube (b : ℕ) (hb : Squarefree b) :
    ∑ d ∈ b.divisors, (moebius d : ℚ)*((d.totient : ℚ)/d) = 1/(b : ℚ) := by
  let f : ArithmeticFunction ℚ := ⟨fun d => (d.totient : ℚ)/d, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro i j hij
    simp [f, Nat.totient_mul hij, div_mul_div_comm]
  change (∑ d ∈ b.divisors, (moebius d : ℚ)* f d) = _
  rw [← hf.prodPrimeFactors_one_sub_of_squarefree f hb]
  calc
    _ = ∏ p ∈ b.primeFactors, (p : ℚ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have hn : (p : ℚ) ≠ 0 := by exact_mod_cast h.ne_zero
      simp only [f, ArithmeticFunction.coe_mk, Nat.totient_prime h, Nat.cast_sub h.one_le,
        Nat.cast_one]
      field_simp
      ring
    _ = _ := by rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb,
      one_div]

/-- When both missing factors are long each prime may also be forbidden
on the opposite axis. Full subsets still have a small signed sum. -/
theorem joint_divisor_cube_bound (P : Finset ℕ) (weight : ℕ → ℝ)
    (h : ∀ p ∈ P, 0 ≤ 1-weight p ∧ 1-weight p ≤ 2/(p : ℝ)) :
    |∑ d ∈ P.powerset, ∏ p ∈ d, -weight p| ≤ 2^P.card / (∏ p ∈ P, (p : ℝ)) := by
  rw [← Finset.prod_one_add]
  simp only [← sub_eq_add_neg]
  rw [abs_of_nonneg (Finset.prod_nonneg fun p hp => (h p hp).1)]
  calc
    _ ≤ ∏ p ∈ P, 2/(p : ℝ) := Finset.prod_le_prod
      (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
    _ = _ := by simp [Finset.prod_div_distrib]

/-- Exact local factors for a toggled prime already forbidden, or
still allowed, in the opposite missing conductor. -/
theorem private_prime_toggle {p : ℚ} (hp : 1 < p) :
    1-(p-1)/p = 1/p ∧ 1-(p-1)/(p+1) = 2/(p+1) := by
  constructor <;> field_simp <;> ring

/-- Möbius-weighted summation over common divisors selects coprime
missing factors. This works for arbitrary finite reciprocal windows. -/
theorem common_divisor_switch (A B D : Finset ℕ) (f g : ℕ → ℚ)
    (hD : ∀ a ∈ A, ∀ b ∈ B, D.filter (fun d => d ∣ a ∧ d ∣ b) = (a.gcd b).divisors) :
    (∑ a ∈ A, ∑ b ∈ B, if a.Coprime b then f a*g b else 0) =
      ∑ d ∈ D, (moebius d : ℚ) *
        (∑ a ∈ A, if d ∣ a then f a else 0) *
        (∑ b ∈ B, if d ∣ b then g b else 0) := by
  have hs (a b : ℕ) (ha : a ∈ A) (hb : b ∈ B) :
      (∑ d ∈ D, if d ∣ a ∧ d ∣ b then (moebius d : ℚ) else 0) =
        if a.Coprime b then 1 else 0 := by
    rw [← Finset.sum_filter, hD a ha b hb, ← Int.cast_sum, ← coe_mul_zeta_apply,
      moebius_mul_coe_zeta]
    by_cases hh : a.gcd b = 1 <;> simp [hh, Nat.Coprime]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := D) (t := B)]
  rw [Finset.sum_comm (s := A) (t := B)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm (s := D) (t := A)]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = (if a.Coprime b then (1 : ℚ) else 0)*(f a*g b) := by split_ifs <;> simp
    _ = _ := by
      rw [← hs a b ha hb, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h₁ : d ∣ a <;> by_cases h₂ : d ∣ b <;> simp [h₁, h₂, mul_assoc]

end GoldbachBridge.RoughReflection
