import Goldbach.Parity

/-!
# Exact valuations and parity of prime-power-times-square pairs

For `M ≡ 7 (mod 8)`, the pair count has valuation `v₂(σ(M)) - 3`. Its parity is also the
parity of the number of ordered decompositions into two `PrimePowSq` summands. In the
prime-double case with `p ≡ 7 (mod 16)`, that number is odd, and both distinguished
primes in the decomposition are `3 (mod 8)`.
-/

namespace Goldbach.Parity

open Finset

/-- The exact valuation at every level of the 2-adic tower. -/
theorem pairCount_valuation {M : ℕ} (hM : M % 8 = 7) :
    padicValNat 2 (pairCount (2 * M)) + 3 = padicValNat 2 (ArithmeticFunction.sigma 1 M) := by
  have hcount := parity_pair_count_of (2 * M) (by omega)
  rw [show 2 * M / 2 = M by omega] at hcount
  have hpos := ArithmeticFunction.sigma_pos 1 M (by omega)
  have hne : pairCount (2 * M) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hcount
    omega
  rw [← hcount, padicValNat_eight_mul hne, Nat.add_comm]

/-- On the residue class of the summands, the prime-power-times-square shape also suffices
for an odd representation count. -/
theorem rho_odd_iff_primePowSq {a : ℕ} (ha : a % 8 = 3) :
    rho a % 2 = 1 ↔ PrimePowSq a := by
  refine ⟨rho_odd_primePowSq rhoFormula ha, ?_⟩
  rintro ⟨q, k, m, hq, hsplit, hcop, heq⟩
  have hm : m ≠ 0 := by
    intro hzero
    simp [hzero] at heq
    omega
  have hf : a.factorization = Finsupp.single q (4 * k + 1) + 2 • m.factorization := by
    rw [heq, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      hq.factorization_pow, Nat.factorization_pow]
  have hqf : a.factorization q = 4 * k + 1 := by
    have hmf := Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop)
    simp [hf, hmf]
  have hqmem : q ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hqf]
    omega
  have heven (r : ℕ) (hr : r ≠ q) : a.factorization r % 2 = 0 := by
    simp [hf, Finsupp.single_eq_of_ne hr, nsmul_eq_mul]
  have hne : rho a ≠ 0 := by
    have hprod : ∏ r ∈ a.primeFactors, rhoFactor r (a.factorization r) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.2
      intro r _
      by_cases hs : r % 8 = 1 ∨ r % 8 = 3
      · simp [rhoFactor_split hs]
      · have hr : r ≠ q := by rintro rfl; exact hs hsplit
        simp [rhoFactor_nonsplit hs, heven r hr]
    rw [← rhoFormula a ha] at hprod
    omega
  have hW : W a = 1 := by
    unfold W
    rw [Finset.sum_eq_single q]
    · rw [hqf]
      exact padicValNat_two_of_mod (k := 1) (by norm_num; omega)
    · intro r _ hr
      exact padicValNat.eq_zero_of_not_dvd (by have := heven r hr; omega)
    · simp [hqmem, hsplit]
  have hv := W_eq rhoFormula ha hne
  rw [hW] at hv
  by_contra hodd
  have hd : 2 ^ 1 ∣ rho a := by simpa using (show 2 ∣ rho a by omega)
  have := (padicValNat_dvd_iff_le hne).mp hd
  omega

/-- Count decompositions in the orientation with the first summand `3 (mod 16)`. -/
noncomputable def shapePairCount (N : ℕ) : ℕ := by
  classical
  exact (((range N).filter (fun a => a % 16 = 3)).filter
    (fun a => PrimePowSq a ∧ PrimePowSq (N - a))).card

/-- The divisor sum gives the parity of the unweighted number of shape pairs. -/
theorem shapePairCount_mod_two {N : ℕ} (hN : N % 16 = 14) :
    shapePairCount N % 2 = (ArithmeticFunction.sigma 1 (N / 2) / 8) % 2 := by
  classical
  have hcount := parity_pair_count_of N hN
  have hdiv : pairCount N = ArithmeticFunction.sigma 1 (N / 2) / 8 := by omega
  rw [← hdiv]
  unfold shapePairCount pairCount
  rw [Finset.card_filter]
  apply Nat.ModEq.sum
  intro a hamem
  rw [mem_filter, mem_range] at hamem
  have ha := rho_odd_iff_primePowSq (a := a) (by omega)
  have hb := rho_odd_iff_primePowSq (a := N - a) (by omega)
  have hodd : (rho a * rho (N - a)) % 2 = 1 ↔ PrimePowSq a ∧ PrimePowSq (N - a) := by
    rw [← Nat.odd_iff, Nat.odd_mul, Nat.odd_iff, Nat.odd_iff, ha, hb]
  change (if PrimePowSq a ∧ PrimePowSq (N - a) then 1 else 0) % 2 =
    (rho a * rho (N - a)) % 2
  split_ifs with hshape
  · exact (hodd.mpr hshape).symm
  · have hne : (rho a * rho (N - a)) % 2 ≠ 1 := fun h => hshape (hodd.mp h)
    have hzero : (rho a * rho (N - a)) % 2 = 0 := by omega
    exact hzero.symm

/-- The exact weighted count and the odd unweighted shape count at a prime double. -/
theorem prime_double_counts {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7) :
    pairCount (2 * p) = (p + 1) / 8 ∧ shapePairCount (2 * p) % 2 = 1 := by
  have hN : (2 * p) % 16 = 14 := by omega
  have hdiv : 2 * p / 2 = p := by omega
  have hcount := parity_pair_count_of (2 * p) hN
  rw [hdiv, sigma_one_prime hp] at hcount
  refine ⟨by omega, ?_⟩
  rw [shapePairCount_mod_two hN, hdiv, sigma_one_prime hp]
  omega

private theorem primePowSq_residue {a : ℕ} (ha : a % 8 = 3) (h : PrimePowSq a) :
    ∃ q k m : ℕ, q.Prime ∧ q % 8 = 3 ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2 := by
  obtain ⟨q, k, m, hq, hs, hg, he⟩ := h
  refine ⟨q, k, m, hq, hs.resolve_left ?_, hg, he⟩
  intro hq1
  have hqpow : q ^ (4 * k + 1) % 8 = 1 := by rw [Nat.pow_mod, hq1]; simp
  rw [he, Nat.mul_mod, hqpow, one_mul, Nat.mod_mod, Nat.pow_mod] at ha
  have hm := Nat.mod_lt m (by decide : 0 < 8)
  interval_cases hm' : m % 8 <;> norm_num [hm'] at ha

/-- In a prime-double decomposition at this residue, each distinguished prime can be taken
to be `3 (mod 8)`, with exponent `1 (mod 4)` and a coprime square part. -/
theorem prime_double_split_shapes {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7) :
    ∃ a b : ℕ, a + b = 2 * p ∧ a % 16 = 3 ∧ b % 16 = 11 ∧
      (∃ q k m : ℕ, q.Prime ∧ q % 8 = 3 ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2) ∧
      (∃ r l n : ℕ, r.Prime ∧ r % 8 = 3 ∧ Nat.Coprime r n ∧ b = r ^ (4 * l + 1) * n ^ 2) := by
  obtain ⟨a, b, hab, ha, hb, hsa, hsb⟩ := parity_two_p_of p hp hp16
  exact ⟨a, b, hab, ha, hb, primePowSq_residue (by omega) hsa,
    primePowSq_residue (by omega) hsb⟩

end Goldbach.Parity
