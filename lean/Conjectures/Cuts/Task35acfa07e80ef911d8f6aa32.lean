import Mathlib

/-!
# Square-triple radical algebra

For coprime `x1 < x2` with `x2 - x1` odd, the four numbers `x1 ^ 2`, `x2 - x1`, `x2 + x1`,
`x2 ^ 2` are pairwise coprime, so `x1 ^ 2` is coprime to `x2 ^ 2 - x1 ^ 2 = (x2 - x1)(x2 + x1)`
and the radical of the product splits into the product of the four radicals.  The hypothesis
`x2 ≠ 2 * x1` is not needed.

The splitting lemma for the radical of a product of coprime numbers is adapted from
`Conjectures.JoshiAbc.RadicalSupport`.
-/

namespace Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32_aux

/-- For coprime naturals the prime-factor set of the product is the disjoint union of the two
prime-factor sets, so the product of its members splits. -/
lemma prod_primeFactors_mul_of_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    (x * y).primeFactors.prod id = x.primeFactors.prod id * y.primeFactors.prod id := by
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

end Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32_aux

theorem Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32 :
    ∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → x1 < x2 → x1.Coprime x2 → Odd (x2 - x1) → x2 ≠ (2 : ℕ) * x1 → (x1 ^ (2 : ℕ)).Coprime (x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ)) ∧ (x1 ^ (2 : ℕ) * (x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ)) * x2 ^ (2 : ℕ)).primeFactors.prod id = x1.primeFactors.prod id * x2.primeFactors.prod id * (x2 - x1).primeFactors.prod id * (x2 + x1).primeFactors.prod id := by
  intro x1 x2 _hx1 hlt hcop hodd _hne
  have hle : x1 ≤ x2 := le_of_lt hlt
  have hsub : x1 + (x2 - x1) = x2 := Nat.add_sub_of_le hle
  -- the pairwise coprimalities of `x1`, `x2`, `x2 - x1`, `x2 + x1`
  have c1 : Nat.Coprime x1 (x2 - x1) := (Nat.coprime_sub_self_right hle).2 hcop
  have c2 : Nat.Coprime (x2 - x1) x2 := by
    have h := (Nat.coprime_add_self_right).2 c1.symm
    rwa [hsub] at h
  have c3 : Nat.Coprime x1 (x2 + x1) := ((Nat.coprime_add_self_left).2 hcop.symm).symm
  have c4 : Nat.Coprime x2 (x2 + x1) := (Nat.coprime_self_add_right).2 hcop.symm
  have c5 : Nat.Coprime (x2 - x1) (x2 + x1) := by
    have h2 : Nat.Coprime (x2 - x1) 2 := Nat.coprime_two_right.2 hodd
    have h2x : Nat.Coprime (x2 - x1) (2 * x1) := Nat.coprime_mul_iff_right.2 ⟨h2, c1.symm⟩
    have hsum : (x2 - x1) + 2 * x1 = x2 + x1 := by omega
    have h := (Nat.coprime_self_add_right).2 h2x
    rwa [hsum] at h
  -- difference of squares
  have hfac : x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ) = (x2 - x1) * (x2 + x1) := by
    have hp : x1 ^ (2 : ℕ) ≤ x2 ^ (2 : ℕ) := Nat.pow_le_pow_left hle 2
    have hz : ((x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ) : ℕ) : ℤ)
        = (((x2 - x1) * (x2 + x1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]
      simp only [Nat.cast_pow]
      ring
    exact_mod_cast hz
  -- coprimalities with the squares
  have s1 : Nat.Coprime (x1 ^ (2 : ℕ)) (x2 - x1) := c1.pow_left 2
  have s2 : Nat.Coprime (x1 ^ (2 : ℕ)) (x2 + x1) := c3.pow_left 2
  have s3 : Nat.Coprime (x1 ^ (2 : ℕ)) (x2 ^ (2 : ℕ)) := (hcop.pow_left 2).pow_right 2
  have s4 : Nat.Coprime (x2 - x1) (x2 ^ (2 : ℕ)) := c2.pow_right 2
  have s5 : Nat.Coprime (x2 + x1) (x2 ^ (2 : ℕ)) := c4.symm.pow_right 2
  -- the two coprimalities needed to split the radical
  have hAB : Nat.Coprime (x1 ^ (2 : ℕ) * (x2 - x1)) (x2 + x1) :=
    Nat.coprime_mul_iff_left.2 ⟨s2, c5⟩
  have hABC : Nat.Coprime ((x1 ^ (2 : ℕ) * (x2 - x1)) * (x2 + x1)) (x2 ^ (2 : ℕ)) :=
    Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_left.2 ⟨s3, s4⟩, s5⟩
  have hkey : (x1 ^ (2 : ℕ) * ((x2 - x1) * (x2 + x1)) * x2 ^ (2 : ℕ)).primeFactors.prod id
      = x1.primeFactors.prod id * (x2 - x1).primeFactors.prod id *
        (x2 + x1).primeFactors.prod id * x2.primeFactors.prod id := by
    have hassoc : x1 ^ (2 : ℕ) * ((x2 - x1) * (x2 + x1)) * x2 ^ (2 : ℕ)
        = ((x1 ^ (2 : ℕ) * (x2 - x1)) * (x2 + x1)) * x2 ^ (2 : ℕ) := by ring
    rw [hassoc,
      Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32_aux.prod_primeFactors_mul_of_coprime hABC,
      Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32_aux.prod_primeFactors_mul_of_coprime hAB,
      Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32_aux.prod_primeFactors_mul_of_coprime s1,
      Nat.primeFactors_pow x1 (by norm_num),
      Nat.primeFactors_pow x2 (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hfac]
    exact Nat.coprime_mul_iff_right.2 ⟨s1, s2⟩
  · rw [hfac, hkey]
    ring
