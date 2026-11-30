import Mathlib

open Finset ArithmeticFunction

private def gaussChar : ArithmeticFunction ℤ :=
  ⟨fun d : ℕ => ZMod.χ₄ (d : ZMod 4), by decide⟩

private theorem gaussChar_value (d : ℕ) :
    gaussChar d = if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 := by
  change ZMod.χ₄ (d : ZMod 4) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> omega

private def jacobiDivisorWeight : ArithmeticFunction ℤ := (zeta : ArithmeticFunction ℤ) * gaussChar

private theorem jacobiDivisorWeight_mult : jacobiDivisorWeight.IsMultiplicative := by
  apply isMultiplicative_zeta.natCast.mul
  constructor
  · rfl
  · intro m n _
    change ZMod.χ₄ ((m*n : ℕ) : ZMod 4) = ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (n : ZMod 4)
    rw [Nat.cast_mul, map_mul]

private theorem jacobiDivisorWeight_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    jacobiDivisorWeight (p^k) = if p % 4 = 1 then (k : ℤ) + 1 else
      if p % 4 = 3 then (if Even k then 1 else 0) else 1 := by
  rw [jacobiDivisorWeight, coe_zeta_mul_apply, Nat.divisors_prime_pow hp, sum_map]
  change (∑ i ∈ range (k+1), ZMod.χ₄ (((p^i : ℕ) : ZMod 4))) = _
  simp only [Nat.cast_pow, map_pow]
  change (∑ i ∈ range (k+1), (gaussChar p)^i) = _
  rw [gaussChar_value]
  by_cases h1 : p % 4 = 1
  · simp [h1]
  by_cases h3 : p % 4 = 3
  · norm_num [h3]
    simp only [Nat.even_iff]
    split_ifs <;> omega
  · simp only [h1, h3, ite_false]
    have h := geom_sum_mul (0 : ℤ) (k+1)
    rw [zero_pow (Nat.succ_ne_zero k)] at h
    linarith

/-- Positivity of the Jacobi divisor sum characterizes sums of two squares. -/
theorem Gausssupport : ∀ m : ℕ, 0 < m → ((∃ a b : ℕ, m = a^2+b^2) ↔
    (0 : ℤ) < ∑ d ∈ m.divisors, (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0)) := by
  intro m hm
  simp_rw [← gaussChar_value]
  rw [← coe_zeta_mul_apply, Nat.eq_sq_add_sq_iff]
  change _ ↔ 0 < jacobiDivisorWeight m
  rw [jacobiDivisorWeight_mult.multiplicative_factorization _ hm.ne']
  change _ ↔ 0 < ∏ p ∈ m.primeFactors, jacobiDivisorWeight (p ^ m.factorization p)
  constructor
  · intro h
    apply prod_pos
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [jacobiDivisorWeight_power pp]
    by_cases h3 : p % 4 = 3
    · have he := h p hp h3
      rw [Nat.padicValNat_def, ← Nat.factorization_def m pp] at he
      simp [h3, he]
    · split_ifs <;> positivity
  · intro h p hp h3
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, ← Nat.factorization_def m pp]
    by_contra he
    have hz : jacobiDivisorWeight (p ^ m.factorization p) = 0 := by
      simp [jacobiDivisorWeight_power pp, h3, he]
    exact h.ne' (prod_eq_zero hp hz)

theorem Conjectures.Cuts.Taska20a555f4c91152bdbf75516 : (∀ (x1 : ℕ), (0 : ℕ) < x1 → ((∃ (x3 : ℕ) (x4 : ℕ), x1 = x3 ^ (2 : ℕ) + x4 ^ (2 : ℕ)) ↔ (0 : ℤ) < ∑ x3 ∈ x1.divisors, if x3 % (4 : ℕ) = (1 : ℕ) then (1 : ℤ) else if x3 % (4 : ℕ) = (3 : ℕ) then (-1 : ℤ) else (0 : ℤ))) := Gausssupport
