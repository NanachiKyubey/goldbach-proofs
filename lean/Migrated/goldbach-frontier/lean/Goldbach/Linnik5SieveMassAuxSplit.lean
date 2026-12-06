import Goldbach.Linnik5Defs
import Goldbach.LinnikConstants

/-!
# Module 5M, part 1: multiplicativity of `hWeight` and the coprime split

`hWeight` is multiplicative on coprime arguments. Every odd squarefree `d ≤ z` factors as
`d = a b` with `a = gcd(d, h)` a divisor of `h` and `b = d / a` in `sieveSupport h z`, and
`hWeight d = hWeight a * hWeight b`. Summing over this injection gives
`Σ_{d ≤ z} h(d) ≤ localMass h * sieveMass h z`.
-/

namespace Goldbach.Lk5M

open Finset Goldbach.Linnik Goldbach.Linnik5
open scoped Classical

noncomputable section

lemma eligible_mul_iff {m n : ℕ} (hmn : Nat.Coprime m n) :
    eligible (m * n) ↔ eligible m ∧ eligible n := by
  unfold eligible
  rw [Nat.odd_mul, Nat.squarefree_mul_iff]
  constructor
  · rintro ⟨⟨hm, hn⟩, -, hsm, hsn⟩
    exact ⟨⟨hm, hsm⟩, hn, hsn⟩
  · rintro ⟨⟨hm, hsm⟩, hn, hsn⟩
    exact ⟨⟨hm, hn⟩, hmn, hsm, hsn⟩

lemma hWeight_of_not {d : ℕ} (hd : ¬ eligible d) : hWeight d = 0 := by
  unfold hWeight
  rw [if_neg hd]

lemma hWeight_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    hWeight (m * n) = hWeight m * hWeight n := by
  by_cases hm : eligible m
  · by_cases hn : eligible n
    · unfold hWeight
      rw [if_pos ((eligible_mul_iff hmn).2 ⟨hm, hn⟩), if_pos hm, if_pos hn,
        Nat.Coprime.primeFactors_mul hmn, prod_union hmn.disjoint_primeFactors]
    · rw [hWeight_of_not (fun h => hn ((eligible_mul_iff hmn).1 h).2), hWeight_of_not hn,
        mul_zero]
  · rw [hWeight_of_not (fun h => hm ((eligible_mul_iff hmn).1 h).1), hWeight_of_not hm,
      zero_mul]

/-- The coprime split with `localMass h` in place of `shiftFactor h`. -/
theorem mass_split_localMass (h z : ℕ) (hh : 0 < h) :
    (∑ d ∈ Icc 1 z, hWeight d) ≤ localMass h * sieveMass h z := by
  set E := (Icc 1 z).filter eligible with hE
  have hrestrict : (∑ d ∈ Icc 1 z, hWeight d) = ∑ d ∈ E, hWeight d := by
    rw [hE, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rfl
    · exact hWeight_of_not hd
  let φ : ℕ → ℕ × ℕ := fun d => (Nat.gcd d h, d / Nat.gcd d h)
  have hfac (d : ℕ) : Nat.gcd d h * (d / Nat.gcd d h) = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hinj : Set.InjOn φ E := by
    intro d _ d' _ hdd
    have h1 : Nat.gcd d h = Nat.gcd d' h := congrArg Prod.fst hdd
    have h2 : d / Nat.gcd d h = d' / Nat.gcd d' h := congrArg Prod.snd hdd
    have hd := hfac d
    rw [h2, h1, hfac d'] at hd
    exact hd.symm
  have hval : ∀ d ∈ E, hWeight d = hWeight (φ d).1 * hWeight (φ d).2 := by
    intro d hd
    obtain ⟨_, hel⟩ := mem_filter.mp hd
    have hsq : Squarefree (Nat.gcd d h * (d / Nat.gcd d h)) := by
      rw [hfac d]
      exact hel.2
    have hcop : Nat.Coprime (Nat.gcd d h) (d / Nat.gcd d h) :=
      Nat.coprime_of_squarefree_mul hsq
    change hWeight d = hWeight (Nat.gcd d h) * hWeight (d / Nat.gcd d h)
    rw [← hWeight_mul hcop, hfac d]
  have hmaps : E.image φ ⊆ h.divisors ×ˢ sieveSupport h z := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdI, hel⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdz⟩ := mem_Icc.mp hdI
    have hd0 : d ≠ 0 := by omega
    have hsq : Squarefree (Nat.gcd d h * (d / Nat.gcd d h)) := by
      rw [hfac d]
      exact hel.2
    have hcop : Nat.Coprime (Nat.gcd d h) (d / Nat.gcd d h) :=
      Nat.coprime_of_squarefree_mul hsq
    have hel' : eligible (Nat.gcd d h * (d / Nat.gcd d h)) := by
      rw [hfac d]
      exact hel
    have hb : eligible (d / Nat.gcd d h) := ((eligible_mul_iff hcop).1 hel').2
    have hb0 : d / Nat.gcd d h ≠ 0 := by
      intro h0
      have := hfac d
      rw [h0, mul_zero] at this
      exact hd0 this.symm
    refine mem_product.mpr ⟨?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d h, hh.ne'⟩
    · unfold sieveSupport
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb0,
        (Nat.div_le_self _ _).trans hdz⟩, hb, ?_⟩
      exact Nat.coprime_div_gcd_of_squarefree hel.2 hh.ne'
  calc
    (∑ d ∈ Icc 1 z, hWeight d) = ∑ d ∈ E, hWeight (φ d).1 * hWeight (φ d).2 := by
      rw [hrestrict]
      exact sum_congr rfl hval
    _ = ∑ x ∈ E.image φ, hWeight x.1 * hWeight x.2 := by
      rw [sum_image hinj]
    _ ≤ ∑ x ∈ h.divisors ×ˢ sieveSupport h z, hWeight x.1 * hWeight x.2 :=
      sum_le_sum_of_subset_of_nonneg hmaps fun x _ _ =>
        mul_nonneg (hWeight_nonneg _) (hWeight_nonneg _)
    _ = localMass h * sieveMass h z := by
      rw [sum_product, localMass, sieveMass, sum_mul_sum]

end
end Goldbach.Lk5M
