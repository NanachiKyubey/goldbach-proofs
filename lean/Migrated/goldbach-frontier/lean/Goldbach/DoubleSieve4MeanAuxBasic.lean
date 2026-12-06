import Goldbach.DoubleSieve4Defs
import Goldbach.DoubleSieveSignsCells

/-! # Double sieve 4, module M2m: divisor bookkeeping of the weights `ds4W`

Parameterized copies (`dsCell → ds4Cell`, `300/170 → 641/362`, `d ^ 30 ≤ n ^ 17 → d ^ 641 ≤ n ^ 362`,
`10000 → 10^8`, `2/15 → 83/641`) of the lemmas of `DoubleSieveSignsBasic`/`…SignsCells` (module M1 of
DS) that the mean module needs. The generic ones (`rootCount`, `sum_ite_card`, `rough_prime_ge`,
`iv_pos`, `card_squarefree_divisors_le`, `sublist_prod_primeFactorsList`) are imported from
`Goldbach.DsM1` unchanged. All declarations are in the namespace `Goldbach.Ds4M2m`. -/

namespace Goldbach.Ds4M2m

open Finset
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

lemma theta_pos : 0 < ds4Theta := by norm_num [ds4Theta]

lemma ds4Num_nil (τ : DSTable) : ds4Num τ [] = 0 := by
  have h : ds4Eligible [] = false := by decide
  simp [ds4Num, h]

lemma ds4Num_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (cells : List ℕ) :
    |ds4Num τ cells| ≤ 500000000 := by
  unfold ds4Num
  dsimp only
  split_ifs
  · exact hτ _
  · simp


/-- Number of square deductions. -/
def squareCount (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362).card

/-- The sign of the deductions: `+1` for the majorant, `-1` for the minorant. -/
def sgn (plus : Bool) : ℝ := if plus then 1 else -1

lemma coeff_eq {τ : DSTable} {plus : Bool} {X n d : ℕ} (hn : 1 < n) (hd : d ∣ n)
    (hrough : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q) :
    ds4Coeff τ plus X n d =
      (if d = 1 then 1 else 0) +
      (if Squarefree d ∧ d ^ 641 ≤ n ^ 362 then
        (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) / 100000000 else 0) +
      sgn plus * ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
        (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362 then 1024 else 0)) := by
  have hn0 : n ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (zero_dvd_iff.mp hd)
  have hcond : ¬ (n ≤ 1 ∨ d = 0 ∨ ∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) := by
    rintro (h | h | ⟨q, hq, hlt⟩)
    · omega
    · exact hd0 h
    · exact (hrough q (Nat.primeFactors_mono hd hn0 hq)).not_gt hlt
  unfold ds4Coeff
  rw [if_neg hcond]
  by_cases h1 : d = 1
  · subst h1
    simp [ds4Num_nil, Nat.not_prime_one, sgn]
  · rw [if_neg h1, if_neg h1, zero_add, sgn]

/-- The divisor sum of the coefficient, with every prime of `n` above the cutoff. The marks run
over the eligible squarefree divisors `d ^ 641 ≤ n ^ 362`. -/
lemma coeff_sum_eq {τ : DSTable} {plus : Bool} {X n : ℕ} (hn : 1 < n)
    (hrough : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q) :
    ∑ d ∈ n.divisors, ds4Coeff τ plus X n d =
      1 + (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
            (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ)) / 100000000 +
        sgn plus * (1024 * (DsM1.rootCount X n : ℝ) + 1024 * (squareCount n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [sum_congr rfl fun d hd => coeff_eq hn (Nat.dvd_of_mem_divisors hd) hrough,
    sum_add_distrib, sum_add_distrib, sum_ite_eq' n.divisors 1,
    if_pos (Nat.one_mem_divisors.mpr hn0), ← mul_sum, sum_add_distrib, DsM1.sum_ite_card,
    DsM1.sum_ite_card, ← sum_filter, ← sum_div]
  rw [DsM1.rootCount, squareCount]

lemma z_ge (X : ℕ) : x X ^ ds4Theta ≤ (sr2Z X ds4Theta : ℝ) := Nat.le_ceil _

lemma z_pos {X : ℕ} (hX : 0 < X) : 0 < sr2Z X ds4Theta :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _)

lemma cell_mono (n : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hn : 1 < n) :
    ds4Cell n p ≤ ds4Cell n q := by
  unfold ds4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  apply div_le_div_of_nonneg_right _ hlogn.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)

lemma cell_ge {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) ≤ x X) (hp : sr2Z X ds4Theta ≤ p) :
    83 ≤ ds4Cell n p := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 1 < x X := hn1.trans_le hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlognx : Real.log n ≤ Real.log (x X) := Real.log_le_log (by linarith) hnx
  have hpz : x X ^ ds4Theta ≤ (p : ℝ) := (z_ge X).trans (by exact_mod_cast hp)
  have hlogp : ds4Theta * Real.log (x X) ≤ Real.log p := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold ds4Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogn]
  have ht : ds4Theta = 83 / 641 := rfl
  rw [ht] at hlogp
  push_cast
  nlinarith

/-- At most seven prime factors with multiplicity in a rough integer `n ≤ x`
(`8 · 83/641 > 1`). -/
lemma factor_count_le {X n : ℕ} (hX : 1 < X) (hnx : (n : ℝ) ≤ x X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) :
    ∑ p ∈ n.primeFactors, n.factorization p ≤ 7 := by
  obtain ⟨hn0, hz⟩ := phi_eq_one_iff.mp hrough
  set j := ∑ p ∈ n.primeFactors, n.factorization p
  have hZ : sr2Z X ds4Theta ^ j ≤ n := by
    calc sr2Z X ds4Theta ^ j = ∏ p ∈ n.primeFactors, sr2Z X ds4Theta ^ n.factorization p :=
          (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hz p hp) _
      _ = n := DsM1.prod_factorization_eq hn0.ne'
  by_contra! hj
  have hx1 : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hZ1 : 1 ≤ sr2Z X ds4Theta := z_pos (by omega)
  have h8 : x X < (sr2Z X ds4Theta : ℝ) ^ 8 := calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < x X ^ (ds4Theta * ((8 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num [ds4Theta])
    _ = (x X ^ ds4Theta) ^ (8 : ℕ) := Real.rpow_mul_natCast hx0.le _ _
    _ ≤ (sr2Z X ds4Theta : ℝ) ^ 8 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) (z_ge X) 8
  have h8n : (sr2Z X ds4Theta : ℝ) ^ 8 ≤ (n : ℝ) := by
    have : sr2Z X ds4Theta ^ 8 ≤ n := (Nat.pow_le_pow_right hZ1 hj).trans hZ
    exact_mod_cast this
  linarith

lemma cell_le_of_le {m n q : ℕ} (hn : 1 < n) (hnm : n ≤ m) (hq : 0 < q) :
    ds4Cell m q ≤ ds4Cell n q := by
  unfold ds4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlognm : Real.log n ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast (zero_lt_one.trans hn)) (by exact_mod_cast hnm)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognm

lemma omega_le_seven {X n : ℕ} (hX : 1 < X) (hn1 : 0 < n) (hnx : (n : ℝ) ≤ x X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) : n.primeFactors.card ≤ 7 := by
  have hn0 : n ≠ 0 := by omega
  refine le_trans ?_ (factor_count_le hX hnx hrough)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors hp)

end
end Goldbach.Ds4M2m
