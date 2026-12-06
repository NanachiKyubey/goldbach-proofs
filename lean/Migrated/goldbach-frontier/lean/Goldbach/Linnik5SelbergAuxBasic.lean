import Goldbach.Linnik5Defs
import Goldbach.LinnikConstantsAuxDivisors

/-!
# 5S · arithmetic of the sifting support (no GRH)

The support `D = sieveSupport h z` (odd squarefree `d ≤ z` coprime to `h`) is closed under
divisors. On it `h(d) = ∏_{p ∣ d} 1/(p-2)` is multiplicative, `φ(d) = ∏_{p ∣ d} (p-1)`,
`φ(d) h(d) = Σ_{a ∣ d} h(a)`, and `φ(m) = Σ_{l ∣ m} g(l)` with `g(l) = ∏_{p ∣ l} (p-2)`.
Möbius sums over the multiples of `l` among the divisors of a squarefree `n` are evaluated.
-/

namespace Goldbach.Linnik5Sel

open Finset Linnik Linnik5
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

lemma mem_support_iff {h z d : ℕ} :
    d ∈ sieveSupport h z ↔ (1 ≤ d ∧ d ≤ z) ∧ eligible d ∧ Nat.Coprime d h := by
  simp only [sieveSupport, mem_filter, mem_Icc]

lemma one_mem_support {h z : ℕ} (hz : 1 ≤ z) : 1 ∈ sieveSupport h z :=
  mem_support_iff.mpr ⟨⟨le_rfl, hz⟩, ⟨odd_one, squarefree_one⟩, Nat.coprime_one_left h⟩

lemma eligible_of_mem {h z d : ℕ} (hd : d ∈ sieveSupport h z) : eligible d :=
  (mem_support_iff.mp hd).2.1

lemma pos_of_mem {h z d : ℕ} (hd : d ∈ sieveSupport h z) : 0 < d :=
  (mem_support_iff.mp hd).1.1

lemma le_of_mem {h z d : ℕ} (hd : d ∈ sieveSupport h z) : d ≤ z :=
  (mem_support_iff.mp hd).1.2

lemma coprime_of_mem {h z d : ℕ} (hd : d ∈ sieveSupport h z) : Nat.Coprime d h :=
  (mem_support_iff.mp hd).2.2

lemma mem_support_of_dvd {h z d n : ℕ} (hn : n ∈ sieveSupport h z) (hd : d ∣ n) :
    d ∈ sieveSupport h z := by
  obtain ⟨⟨hn1, hnz⟩, ⟨hodd, hsq⟩, hcop⟩ := mem_support_iff.mp hn
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  exact mem_support_iff.mpr ⟨⟨hd0, (Nat.le_of_dvd (by omega) hd).trans hnz⟩,
    ⟨odd_of_dvd_odd hd hodd, Squarefree.squarefree_of_dvd hd hsq⟩,
    Nat.Coprime.coprime_dvd_left hd hcop⟩

lemma card_support_le (h z : ℕ) : (sieveSupport h z).card ≤ z := by
  have hsub : sieveSupport h z ⊆ Icc 1 z := fun d hd => mem_Icc.mpr (mem_support_iff.mp hd).1
  exact (card_le_card hsub).trans (by simp)

lemma sieveMass_ge_one {h z : ℕ} (hz : 1 ≤ z) : 1 ≤ sieveMass h z := by
  unfold sieveMass
  have := single_le_sum (f := hWeight) (fun i _ => hWeight_nonneg i)
    (one_mem_support (h := h) hz)
  simpa using this

lemma sieveMass_pos {h z : ℕ} (hz : 1 ≤ z) : 0 < sieveMass h z :=
  lt_of_lt_of_le one_pos (sieveMass_ge_one hz)

/-! ### Multiplicativity of `h` -/

lemma eligible_mul_iff {a b : ℕ} (hab : Nat.Coprime a b) :
    eligible (a * b) ↔ eligible a ∧ eligible b := by
  unfold eligible
  rw [Nat.odd_mul, Nat.squarefree_mul hab]
  tauto

lemma hWeight_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    hWeight (a * b) = hWeight a * hWeight b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  unfold hWeight
  by_cases hA : eligible a
  · by_cases hB : eligible b
    · rw [if_pos ((eligible_mul_iff hab).mpr ⟨hA, hB⟩), if_pos hA, if_pos hB,
        Nat.primeFactors_mul ha.ne' hb.ne', prod_union hab.disjoint_primeFactors]
    · rw [if_neg (fun hab' => hB ((eligible_mul_iff hab).mp hab').2), if_neg hB, mul_zero]
  · rw [if_neg (fun hab' => hA ((eligible_mul_iff hab).mp hab').1), if_neg hA, zero_mul]

/-! ### Totient identities on squarefree numbers -/

lemma totient_eq_prod {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have h' : d.totient = ∏ p ∈ d.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd.ne_zero) (h.trans (mul_comm _ _))
  rw [h', Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- `φ(d) h(d) = Σ_{a ∣ d} h(a) = ∏_{p ∣ d} (p-1)/(p-2)` for odd squarefree `d`. -/
lemma totient_mul_hWeight {d : ℕ} (hd : eligible d) :
    (d.totient : ℝ) * hWeight d = ∑ a ∈ d.divisors, hWeight a := by
  change _ = localMass d
  rw [localMass_eq_shiftFactor hd.2.ne_zero, totient_eq_prod hd.2]
  unfold hWeight shiftFactor
  rw [if_pos hd, ← prod_mul_distrib,
    filter_true_of_mem (fun p hp => prime_gt_two_of_odd hd.1 hp)]
  refine prod_congr rfl fun p _ => ?_
  rw [mul_one_div]

/-- `g(l) h(l) = 1` for odd squarefree `l`, where `g(l) = ∏_{p ∣ l} (p - 2)`. -/
lemma gProd_mul_hWeight {l : ℕ} (hl : eligible l) :
    (∏ p ∈ l.primeFactors, ((p : ℝ) - 2)) * hWeight l = 1 := by
  unfold hWeight
  rw [if_pos hl, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have hp2 : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd hl.1 hp
  exact mul_one_div_cancel (sub_pos.mpr hp2).ne'

/-- `φ(m) = Σ_{l ∣ m} ∏_{p ∣ l} (p - 2)` for squarefree `m`. -/
lemma totient_eq_sum_divisors {m : ℕ} (hm : Squarefree m) :
    (m.totient : ℝ) = ∑ l ∈ m.divisors, ∏ p ∈ l.primeFactors, ((p : ℝ) - 2) := by
  have hmul := ArithmeticFunction.IsMultiplicative.prodPrimeFactors (R := ℝ)
    (fun p : ℕ => (p : ℝ) - 2)
  have key := hmul.prodPrimeFactors_one_add_of_squarefree hm
  rw [totient_eq_prod hm]
  have lhs : ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) = ∏ p ∈ m.primeFactors,
      (1 + ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (p : ℝ) - 2) p) := by
    refine prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors, prod_singleton]
    ring
  rw [lhs, key]
  refine sum_congr rfl fun d hd => ?_
  rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne']

/-- The real totient as a multiplicative arithmetic function. -/
def phiR : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩

lemma phiR_apply (n : ℕ) : phiR n = (n.totient : ℝ) := rfl

lemma phiR_mult : phiR.IsMultiplicative := by
  refine ⟨by simp [phiR_apply], fun {m n} hmn => ?_⟩
  simp only [phiR_apply, Nat.totient_mul hmn, Nat.cast_mul]

lemma totient_lcm_mul_gcd (a b : ℕ) :
    ((a.lcm b).totient : ℝ) * ((a.gcd b).totient : ℝ) = (a.totient : ℝ) * (b.totient : ℝ) := by
  have := phiR_mult.lcm_apply_mul_gcd_apply (x := a) (y := b)
  simpa only [phiR_apply] using this

/-! ### Möbius sums -/

lemma sum_moebius_divisors (k : ℕ) :
    ∑ i ∈ k.divisors, (μ i : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

/-- `Σ_{d ∣ n, l ∣ d} μ(d) = μ(l) [n = l]` for squarefree `n`. -/
lemma sum_moebius_multiples {l n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors.filter (l ∣ ·), (μ d : ℝ) = if n = l then (μ l : ℝ) else 0 := by
  by_cases hln : l ∣ n
  · obtain ⟨k, rfl⟩ := hln
    have hn0 : l * k ≠ 0 := hn.ne_zero
    have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn0)
    have hk0 : k ≠ 0 := right_ne_zero_of_mul hn0
    have hcop : Nat.Coprime l k := Nat.coprime_of_squarefree_mul hn
    have hbij : ∑ d ∈ (l * k).divisors.filter (l ∣ ·), (μ d : ℝ) =
        ∑ f ∈ k.divisors, (μ (l * f) : ℝ) := by
      symm
      refine sum_nbij' (fun f => l * f) (fun d => d / l) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        rw [Nat.mem_divisors] at hf
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left l hf.1, hn0⟩,
          dvd_mul_right l f⟩
      · intro d hd
        obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
        rw [Nat.mem_divisors] at hd1 ⊢
        refine ⟨?_, hk0⟩
        have := Nat.div_dvd_div hd2 hd1.1
        rwa [Nat.mul_div_cancel_left k hl0] at this
      · intro f _
        exact Nat.mul_div_cancel_left f hl0
      · intro d hd
        exact Nat.mul_div_cancel' (mem_filter.mp hd).2
      · intro f _
        rfl
    rw [hbij]
    have hsplit : ∀ f ∈ k.divisors, (μ (l * f) : ℝ) = (μ l : ℝ) * (μ f : ℝ) := by
      intro f hf
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hf)), Int.cast_mul]
    rw [sum_congr rfl hsplit, ← mul_sum, sum_moebius_divisors]
    by_cases hk : k = 1
    · subst hk
      simp
    · have hne : l * k ≠ l := by
        intro he
        apply hk
        have h1 : l * k = l * 1 := by rw [mul_one]; exact he
        exact Nat.eq_of_mul_eq_mul_left hl0 h1
      rw [if_neg hk, if_neg hne, mul_zero]
  · have hempty : n.divisors.filter (l ∣ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro d hd hld
      exact hln (hld.trans (Nat.dvd_of_mem_divisors hd))
    have hne : n ≠ l := by
      intro he
      subst he
      exact hln dvd_rfl
    rw [hempty, sum_empty, if_neg hne]

end

end Goldbach.Linnik5Sel
