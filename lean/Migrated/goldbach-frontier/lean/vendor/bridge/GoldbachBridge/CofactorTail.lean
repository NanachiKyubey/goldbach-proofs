import GoldbachBridge.RoughReflection
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

/-- The product of distinct prime factors of m strictly below z. -/
def smallCore (z m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < z), p

def clipMu (z m : ℕ) : ℤ := ∑ d ∈ m.divisors, if d < z then moebius d else 0

def oppositeTail (z m : ℕ) : ℤ := signAt z m - clipMu z m

private theorem core_dvd (z m : ℕ) : smallCore z m ∣ m :=
  (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans m.prod_primeFactors_dvd

private theorem core_pos (z m : ℕ) : 0 < smallCore z m := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem smallCore_eq_one_iff {z m : ℕ} (hm : 1 < m) :
    smallCore z m = 1 ↔ z ≤ m.minFac := by
  constructor
  · intro h
    by_contra! hz
    have hmem : m.minFac ∈ m.primeFactors.filter (· < z) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩, hz⟩
    have hd : m.minFac ∣ smallCore z m := Finset.dvd_prod_of_mem _ hmem
    rw [h, Nat.dvd_one] at hd
    exact (Nat.minFac_prime (n := m) (by omega)).ne_one hd
  · intro hz
    have hempty : m.primeFactors.filter (· < z) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp
      exact not_lt_of_ge (hz.trans (Nat.minFac_le_of_dvd
        (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)))
    simp [smallCore, hempty]

/-- Every squarefree divisor below the cutoff divides the small-prime core. -/
theorem clipMu_smallCore {z m : ℕ} (hm : m ≠ 0) :
    clipMu z (smallCore z m) = clipMu z m := by
  unfold clipMu
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (core_dvd z m), hm⟩
  · intro d hd hnot
    by_cases hdz : d < z
    · rw [if_pos hdz]
      by_contra hmu
      have hsf := moebius_ne_zero_iff_squarefree.mp hmu
      have hsub : d.primeFactors ⊆ m.primeFactors.filter (· < z) := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm hp,
          (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hdz⟩
      have hdiv := Finset.prod_dvd_prod_of_subset _ _ id hsub
      rw [show (∏ p ∈ d.primeFactors, id p) = d from Nat.prod_primeFactors_of_squarefree hsf] at hdiv
      exact hnot (Nat.mem_divisors.mpr ⟨hdiv, (core_pos z m).ne'⟩)
    · simp [hdz]

theorem tail_rough {z m : ℕ} (hz : 1 < z) (hm : 1 < m) (hr : z ≤ m.minFac) :
    oppositeTail z m = if m.Prime then 0 else -2 := by
  rw [oppositeTail, ← clipMu_smallCore (by omega : m ≠ 0), (smallCore_eq_one_iff hm).mpr hr]
  have hzm : z ≤ m := hr.trans (Nat.minFac_le (by omega))
  by_cases hp : m.Prime <;> simp [clipMu, signAt, primeHit, compHit, hr, hp, hz, hzm]

theorem tail_prime {z m : ℕ} (hz : 1 < z) (hp : m.Prime) (hm : z ≤ m) :
    oppositeTail z m = 0 := by
  rw [tail_rough hz hp.one_lt (by simpa [hp.minFac_eq] using hm), if_pos hp]

/-- For a nontrivial core only its divisors above the cutoff occur in the tail. -/
theorem tail_of_core_ne_one {z m : ℕ} (hm : 1 < m) (hg : smallCore z m ≠ 1) :
    oppositeTail z m = ∑ d ∈ (smallCore z m).divisors,
      if z ≤ d then moebius d else 0 := by
  have hr : ¬ z ≤ m.minFac := fun h ↦ hg ((smallCore_eq_one_iff hm).mpr h)
  have htotal : (∑ d ∈ (smallCore z m).divisors, moebius d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hg]
  have hsplit : clipMu z (smallCore z m) + (∑ d ∈ (smallCore z m).divisors,
      if z ≤ d then moebius d else 0) = 0 := by
    rw [clipMu, ← Finset.sum_add_distrib, ← htotal]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : d < z <;> simp_all [not_le_of_gt]
  rw [oppositeTail, ← clipMu_smallCore (by omega : m ≠ 0)]
  simp [signAt, primeHit, compHit, hr]
  omega

theorem tail_of_small_nontrivial_core {z m : ℕ} (hm : 1 < m) (hg : smallCore z m ≠ 1)
    (hz : smallCore z m < z) : oppositeTail z m = 0 := by
  rw [tail_of_core_ne_one hm hg]
  apply Finset.sum_eq_zero
  intro d hd
  have h := (Nat.le_of_dvd (core_pos z m) (Nat.dvd_of_mem_divisors hd)).trans_lt hz
  simp [not_le_of_gt h]

/-- Every prime row drops out of the weighted remainder for arbitrary weights. -/
theorem sum_tail_on_composites (s : Finset ℕ) (z : ℕ) (f : ℕ → ℝ)
    (hz : 1 < z) (hs : ∀ m ∈ s, z ≤ m) :
    (∑ m ∈ s, f m * (oppositeTail z m : ℝ)) =
      ∑ m ∈ s.filter (fun m ↦ ¬ m.Prime), f m * (oppositeTail z m : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hp : m.Prime
  · simp [hp, tail_prime hz hp (hs m hm)]
  · simp [hp]

end GoldbachBridge.RoughReflection
