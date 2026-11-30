import BuchstabSwitching.Sieve.BonferroniEstimates
import BuchstabSwitching.Sieve.LinearSieveInduction
import BuchstabSwitching.Sieve.LinearSieveBJS
import BuchstabSwitching.External.BuchstabSeries.AdjointEvaluation
import BuchstabSwitchingK2.Sieve.PreSieveBonferroni
import BuchstabSwitchingK2.External.KernelSieveAssemblyK2
import BuchstabSwitchingK2.TailPureGRH.PreSievedRISpecs
import BuchstabSwitchingK2.TailPureGRH.BuchstabQuadrature1p2
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Hybrid Truncated Bonferroni Pre-Sieved Squarefree Rosser–Iwaniec Sieve (`BonferroniPreSievedRI`)

Constructs squarefree hybrid Bonferroni–Rosser–Iwaniec sieve specifications
`L : External.LowerSieveSpec N z` and `U : External.UpperSubSieveFamily N z y` by splitting
`sievePrimes N z = {p < z : p.Prime ∧ ¬ p ∣ N}` into three pairwise disjoint blocks
(`q1_cut ≤ p_star`):
1. `Q₁ = exactBlockPrimes N z q1_cut`: exact inclusion-exclusion on `{p < q1_cut}`;
2. `P₂ = bonfBlockPrimes N z q1_cut p_star`: truncated Bonferroni on `{q1_cut ≤ p < p_star}`
   (`|S₂| ≤ 2 * m` for `α⁺`, `|S₂| ≤ 2 * m + 1` for `α⁻`);
3. `P' = largeBlockPrimes N z p_star`: combinatorial Rosser–Iwaniec (`β = 2`) weights
   `DMinus D_RI` (`β⁻`) and `DPlus D_RI` (`β⁺`) on `{p_star ≤ p < z}`.

Key combinatorial identity for `L`:
Using `BuchstabSwitchingK2.bonf_bilinear_lower_real`,
`α⁺ β⁻ + α⁻ β⁺ - α⁺ β⁺ = α⁺ β⁻ + (α⁻ - α⁺) β⁺ ≤ I₀ I₁`.
Because `α⁺` (`|S₂| ≤ 2 * m`) and `α⁻ - α⁺` (`|S₂| = 2 * m + 1`) have disjoint supports on `P₂`,
the combined divisor set has exact Möbius weight `sqfreeMobiusLam d = (-1)^ω(d)` (`|lam d| = 1`),
is manifestly squarefree, and shrinks the pre-sieve divisor factor from `oddPrimorial p_star`
to `bonfDivisorCap q1_cut p_star (2 * m)` (for `U`) and `bonfDivisorCap q1_cut p_star (2 * m + 1)`
(for `L`).

Exports:
- `bonfPreSievedLowerSieveSpec` and `bonfPreSievedUpperSubSieveFamily`;
- Squarefree and support-level bounds (`bonfPreSievedLowerSieveSpec_squarefree`,
  `bonfPreSievedUpperSubSieveFamily_squarefree`, `bonfPreSievedLowerSieveSpec_le`,
  `bonfPreSievedUpperSubSieveFamily_le`);
- Exact totient main-term identities (`bonfPreSievedLower_totient_sum_eq`,
  `bonfPreSievedUpper_totient_sum_eq`);
- `N`-independent Bonferroni tail error `bonfTailErr q1_cut p_star m`, its analytic upper bound
  via `V2_ge_exp_neg_sum` (`bonfTailErr_le_of_sum_le`), and certified kernel bounds for concrete
  blocks (`q1 < 17, p_star = 251, m = 2` and `q1 < 11, p_star = 1009, m = 3`);
- All-levels BJS Theorem 6 main-term bounds (`bonfPreSievedLower_totient_sum_ge_bjs`,
  `bonfPreSievedUpper_totient_sum_le_bjs`, `bonfPreSievedUpper_totient_sum_le_bjs_additive`,
  plus `constDecaySeq` specializations) and finite-terminating per-level bounds
  (`bonfPreSievedLower_totient_sum_ge_finite`, `bonfPreSievedUpper_totient_sum_le_finite`),
  eliminating the Buchstab series premise unconditionally via
  `BuchstabSwitching.External.buchstabSeriesPremise_proved`.
-/

namespace BuchstabSwitchingK2.TailPureGRH

open BuchstabSwitching

section ComputableBonfHelpers

/-- Fixed `N`-independent odd primes in `[q1_cut, p_star)`. -/
def oddPrimesIn (q1_cut p_star : ℕ) : Finset ℕ :=
  (Finset.Ico q1_cut p_star).filter (fun p => p.Prime ∧ p ≠ 2)

/-- Uniform upper bound on pre-sieve divisors from `Q₁ × P₂` with `|S₂| ≤ k`:
`oddPrimorial q1_cut * (p_star - 1) ^ k`. -/
def bonfDivisorCap (q1_cut p_star k : ℕ) : ℕ :=
  oddPrimorial q1_cut * (p_star - 1) ^ k

/-- Fast trial-division filter for odd primes `< 1024`:
every odd prime satisfies `isOddPrimeCand p = true`, and for `p < 1024` it is exact. -/
def isOddPrimeCand (p : ℕ) : Bool :=
  (3 ≤ p) && (p % 2 != 0) &&
  (p == 3 || p % 3 != 0) && (p == 5 || p % 5 != 0) &&
  (p == 7 || p % 7 != 0) && (p == 11 || p % 11 != 0) &&
  (p == 13 || p % 13 != 0) && (p == 17 || p % 17 != 0) &&
  (p == 19 || p % 19 != 0) && (p == 23 || p % 23 != 0) &&
  (p == 29 || p % 29 != 0) && (p == 31 || p % 31 != 0)

/-- Pure `ℕ` accumulator bounding `D * ∑_{p ∈ [a, a+n), isOddPrimeCand p} 1 / (p - 1)` from above. -/
def sumInvPredNatAux (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | p, n + 1, acc =>
    let term := if isOddPrimeCand p then (D + (p - 2)) / (p - 1) else 0
    sumInvPredNatAux D (p + 1) n (acc + term)

/-- Pure `ℕ` accumulator bounding `D * ∑_{p ∈ [a, a+n), isOddPrimeCand p} 1 / (p - 1)^2` from above. -/
def sumInvPredSqNatAux (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | p, n + 1, acc =>
    let term := if isOddPrimeCand p then (D + ((p - 1) ^ 2 - 1)) / ((p - 1) ^ 2) else 0
    sumInvPredSqNatAux D (p + 1) n (acc + term)

theorem oddPrimorial_11 : oddPrimorial 11 = 105 := by decide +kernel
theorem oddPrimorial_13 : oddPrimorial 13 = 1155 := by decide +kernel
theorem oddPrimorial_17 : oddPrimorial 17 = 15015 := by decide +kernel
theorem oddPrimorial_23 : oddPrimorial 23 = 4849845 := by decide +kernel

theorem sumInvPredNat_17_251 : sumInvPredNatAux 100000 17 234 0 ≤ 65250 := by decide +kernel
theorem sumInvPredSqNat_17_251 : sumInvPredSqNatAux 100000 17 234 0 ≤ 1750 := by decide +kernel

theorem sumInvPredNat_11_1009 : sumInvPredNatAux 100000 11 998 0 ≤ 105530 := by decide +kernel
theorem sumInvPredSqNat_11_1009 : sumInvPredSqNatAux 100000 11 998 0 ≤ 3570 := by decide +kernel

end ComputableBonfHelpers

noncomputable section

section ThreeBlockPrimeSplit

/-- Exact inclusion-exclusion prime block `Q₁ = {p ∈ sievePrimes N z | p < q1_cut}`. -/
def exactBlockPrimes (N z q1_cut : ℕ) : Finset ℕ :=
  (sievePrimes N z).filter (· < q1_cut)

/-- Truncated Bonferroni prime block `P₂ = {p ∈ sievePrimes N z | q1_cut ≤ p ∧ p < p_star}`. -/
def bonfBlockPrimes (N z q1_cut p_star : ℕ) : Finset ℕ :=
  (sievePrimes N z).filter (fun p => q1_cut ≤ p ∧ p < p_star)

/-- `N`-independent relative Bonferroni tail error constant on `oddPrimesIn q1_cut p_star`
at truncation order `2 * m`:
`(∑ p ∈ P₂_full, gTot p) ^ (2 * m + 1) / ((2 * m + 1)! * V2 gTot P₂_full)`. -/
def bonfTailErr (q1_cut p_star m : ℕ) : ℝ :=
  (∑ p ∈ oddPrimesIn q1_cut p_star, gTot p) ^ (2 * m + 1) /
    ((Nat.factorial (2 * m + 1) : ℝ) * V2 gTot (oddPrimesIn q1_cut p_star))

theorem exactBlockPrimes_eq_smallBlock (N z q1_cut : ℕ) :
    exactBlockPrimes N z q1_cut = smallBlockPrimes N z q1_cut := rfl

theorem disjoint_exactBlock_bonfBlock (N z q1_cut p_star : ℕ) :
    Disjoint (exactBlockPrimes N z q1_cut) (bonfBlockPrimes N z q1_cut p_star) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hp1 := (Finset.mem_filter.mp h1).2
  have hp2 := (Finset.mem_filter.mp h2).2
  lia

theorem disjoint_exactBlock_largeBlock {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star) :
    Disjoint (exactBlockPrimes N z q1_cut) (largeBlockPrimes N z p_star) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hp1 := (Finset.mem_filter.mp h1).2
  have hp2 := (Finset.mem_filter.mp h2).2
  lia

theorem disjoint_bonfBlock_largeBlock (N z q1_cut p_star : ℕ) :
    Disjoint (bonfBlockPrimes N z q1_cut p_star) (largeBlockPrimes N z p_star) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hp1 := (Finset.mem_filter.mp h1).2
  have hp2 := (Finset.mem_filter.mp h2).2
  lia

theorem exactBlock_union_bonfBlock_eq_smallBlock {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star) :
    exactBlockPrimes N z q1_cut ∪ bonfBlockPrimes N z q1_cut p_star =
      smallBlockPrimes N z p_star := by
  ext p
  simp only [exactBlockPrimes, bonfBlockPrimes, smallBlockPrimes, Finset.mem_union,
    Finset.mem_filter]
  constructor
  · rintro (⟨hp, hlt⟩ | ⟨hp, _, hlt⟩)
    · exact ⟨hp, by lia⟩
    · exact ⟨hp, hlt⟩
  · rintro ⟨hp, hlt⟩
    by_cases h : p < q1_cut
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, by lia, hlt⟩

theorem threeBlock_union_eq_sievePrimes {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star) :
    (exactBlockPrimes N z q1_cut ∪ bonfBlockPrimes N z q1_cut p_star) ∪
      largeBlockPrimes N z p_star = sievePrimes N z := by
  rw [exactBlock_union_bonfBlock_eq_smallBlock hq1, smallBlock_union_largeBlock]

theorem exactBlockPrimes_prime {N z q1_cut : ℕ} :
    ∀ p ∈ exactBlockPrimes N z q1_cut, p.Prime :=
  fun _ hp => sievePrimes_prime _ (Finset.filter_subset _ _ hp)

theorem bonfBlockPrimes_prime {N z q1_cut p_star : ℕ} :
    ∀ p ∈ bonfBlockPrimes N z q1_cut p_star, p.Prime :=
  fun _ hp => sievePrimes_prime _ (Finset.filter_subset _ _ hp)

theorem bonfBlockPrimes_subset_oddPrimesIn {N z q1_cut p_star : ℕ} (hEven : Even N) :
    bonfBlockPrimes N z q1_cut p_star ⊆ oddPrimesIn q1_cut p_star := by
  intro p hp
  have hm := Finset.mem_filter.mp hp
  have hsp := mem_sievePrimes_iff.mp hm.1
  have hp3 := three_le_of_mem_sievePrimes hEven hm.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hm.2, hsp.2.1, by lia⟩

theorem gTot_mem_Ico_unit_of_ge_three {p : ℕ} (hp3 : 3 ≤ p) :
    0 ≤ gTot p ∧ gTot p < 1 := by
  have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  unfold gTot
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

theorem gTot_mem_Ico_unit_of_even {N z p : ℕ} (hEven : Even N) (hp : p ∈ sievePrimes N z) :
    0 ≤ gTot p ∧ gTot p < 1 :=
  gTot_mem_Ico_unit_of_ge_three (three_le_of_mem_sievePrimes hEven hp)

theorem gTot_oddPrimesIn_unit {q1_cut p_star : ℕ} :
    ∀ p ∈ oddPrimesIn q1_cut p_star, 0 ≤ gTot p ∧ gTot p < 1 := by
  intro p hp
  have hm := (Finset.mem_filter.mp hp).2
  have hp2 : 2 ≤ p := hm.1.two_le
  exact gTot_mem_Ico_unit_of_ge_three (by lia)

theorem V2_gTot_eq_sieveV (T : Finset ℕ) : V2 gTot T = sieveV gTot T := rfl

theorem VN_eq_threeBlock_prod {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star) :
    BuchstabSwitching.External.VN N z =
      sieveV gTot (exactBlockPrimes N z q1_cut) *
        V2 gTot (bonfBlockPrimes N z q1_cut p_star) *
        sieveV gTot (largeBlockPrimes N z p_star) := by
  rw [← sieveV_gTot_sievePrimes_eq_VN, ← threeBlock_union_eq_sievePrimes (q1_cut := q1_cut)
    (p_star := p_star) hq1]
  have hdisj12 : Disjoint (exactBlockPrimes N z q1_cut) (bonfBlockPrimes N z q1_cut p_star) :=
    disjoint_exactBlock_bonfBlock N z q1_cut p_star
  have hdisj123 :
      Disjoint (exactBlockPrimes N z q1_cut ∪ bonfBlockPrimes N z q1_cut p_star)
        (largeBlockPrimes N z p_star) := by
    rw [exactBlock_union_bonfBlock_eq_smallBlock hq1]
    exact disjoint_smallBlock_largeBlock N z p_star
  unfold sieveV V2
  rw [Finset.prod_union hdisj123, Finset.prod_union hdisj12]

theorem bonfTailErr_nonneg (q1_cut p_star m : ℕ) : 0 ≤ bonfTailErr q1_cut p_star m := by
  unfold bonfTailErr
  have hS : 0 ≤ ∑ p ∈ oddPrimesIn q1_cut p_star, gTot p :=
    Finset.sum_nonneg fun p hp => (gTot_oddPrimesIn_unit p hp).1
  have hV : 0 < V2 gTot (oddPrimesIn q1_cut p_star) :=
    V2_pos fun p hp => (gTot_oddPrimesIn_unit p hp).2
  have hF : (0 : ℝ) < (Nat.factorial (2 * m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_nonneg (pow_nonneg hS _) (mul_pos hF hV).le

/-- Analytic upper bound on `bonfTailErr q1_cut p_star m` from any upper bounds
`∑ gTot ≤ S_ub` and `∑ gTot^2 ≤ S2_ub` via `BonferroniEstimates.V2_ge_exp_neg_sum`.
Works for arbitrarily large `p_star` without enumerating `oddPrimesIn`. -/
theorem bonfTailErr_le_of_sum_le {q1_cut p_star m : ℕ} {S_ub S2_ub : ℝ}
    (hq1 : 3 ≤ q1_cut) (hS_nn : 0 ≤ S_ub)
    (hS : ∑ p ∈ oddPrimesIn q1_cut p_star, gTot p ≤ S_ub)
    (hS2 : ∑ p ∈ oddPrimesIn q1_cut p_star, (gTot p) ^ 2 ≤ S2_ub) :
    bonfTailErr q1_cut p_star m ≤
      S_ub ^ (2 * m + 1) *
        Real.exp (S_ub + (1 / (2 * (1 - 1 / ((q1_cut : ℝ) - 1)))) * S2_ub) /
        (Nat.factorial (2 * m + 1) : ℝ) := by
  set T := oddPrimesIn q1_cut p_star
  set w_max : ℝ := 1 / ((q1_cut : ℝ) - 1)
  have hq1_r : (3 : ℝ) ≤ (q1_cut : ℝ) := by exact_mod_cast hq1
  have hwmax_lt1 : w_max < 1 := by
    dsimp [w_max]; rw [div_lt_one (by linarith)]; linarith
  have hw_le : ∀ p ∈ T, 0 ≤ gTot p ∧ gTot p ≤ w_max := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hpq : q1_cut ≤ p := (Finset.mem_Ico.mp hm.1).1
    have hpq_r : (q1_cut : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpq
    refine ⟨(gTot_oddPrimesIn_unit p hp).1, ?_⟩
    dsimp [gTot, w_max]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hV_lb : Real.exp (-(∑ p ∈ T, gTot p +
      (1 / (2 * (1 - w_max))) * ∑ p ∈ T, (gTot p) ^ 2)) ≤ V2 gTot T :=
    V2_ge_exp_neg_sum hwmax_lt1 hw_le
  have hcoeff_nn : 0 ≤ 1 / (2 * (1 - w_max)) := by
    have : 0 < 1 - w_max := sub_pos.mpr hwmax_lt1
    positivity
  have hexp_le :
      Real.exp (-(S_ub + (1 / (2 * (1 - w_max))) * S2_ub)) ≤ V2 gTot T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hV_lb
    have hmul : (1 / (2 * (1 - w_max))) * ∑ p ∈ T, (gTot p) ^ 2 ≤
        (1 / (2 * (1 - w_max))) * S2_ub :=
      mul_le_mul_of_nonneg_left hS2 hcoeff_nn
    linarith
  have hS_sum_nn : 0 ≤ ∑ p ∈ T, gTot p :=
    Finset.sum_nonneg fun p hp => (gTot_oddPrimesIn_unit p hp).1
  have hpow_le : (∑ p ∈ T, gTot p) ^ (2 * m + 1) ≤ S_ub ^ (2 * m + 1) :=
    pow_le_pow_left₀ hS_sum_nn hS (2 * m + 1)
  have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp_pos : 0 < Real.exp (-(S_ub + (1 / (2 * (1 - w_max))) * S2_ub)) := Real.exp_pos _
  have hV_pos : 0 < V2 gTot T := V2_pos fun p hp => (gTot_oddPrimesIn_unit p hp).2
  unfold bonfTailErr
  calc (∑ p ∈ T, gTot p) ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℝ) * V2 gTot T)
      ≤ S_ub ^ (2 * m + 1) /
          ((Nat.factorial (2 * m + 1) : ℝ) *
            Real.exp (-(S_ub + (1 / (2 * (1 - w_max))) * S2_ub))) := by
        exact div_le_div₀ (pow_nonneg hS_nn _) hpow_le
          (mul_pos hfact_pos hexp_pos)
          (mul_le_mul_of_nonneg_left hexp_le hfact_pos.le)
    _ = S_ub ^ (2 * m + 1) *
          Real.exp (S_ub + (1 / (2 * (1 - w_max))) * S2_ub) /
          (Nat.factorial (2 * m + 1) : ℝ) := by
        rw [Real.exp_neg]
        field_simp [hfact_pos.ne', (Real.exp_pos _).ne']

/-- Coarse `S2_ub`-free analytic upper bound on `bonfTailErr` using
`∑ (gTot p)^2 ≤ (1 / (q1_cut - 1)) * ∑ gTot p`. -/
theorem bonfTailErr_le_of_sum_le_simple {q1_cut p_star m : ℕ} {S_ub : ℝ}
    (hq1 : 3 ≤ q1_cut) (hS_nn : 0 ≤ S_ub)
    (hS : ∑ p ∈ oddPrimesIn q1_cut p_star, gTot p ≤ S_ub) :
    bonfTailErr q1_cut p_star m ≤
      S_ub ^ (2 * m + 1) *
        Real.exp ((1 + 1 / (2 * ((q1_cut : ℝ) - 2))) * S_ub) /
        (Nat.factorial (2 * m + 1) : ℝ) := by
  have hq1_r : (3 : ℝ) ≤ (q1_cut : ℝ) := by exact_mod_cast hq1
  have hS2 : ∑ p ∈ oddPrimesIn q1_cut p_star, (gTot p) ^ 2 ≤
      (1 / ((q1_cut : ℝ) - 1)) * S_ub := by
    have h1 : ∑ p ∈ oddPrimesIn q1_cut p_star, (gTot p) ^ 2 ≤
        ∑ p ∈ oddPrimesIn q1_cut p_star, (1 / ((q1_cut : ℝ) - 1)) * gTot p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpq : (q1_cut : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hgle : gTot p ≤ 1 / ((q1_cut : ℝ) - 1) := by
        unfold gTot; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have hgnn : 0 ≤ gTot p := (gTot_oddPrimesIn_unit p hp).1
      rw [sq]
      exact mul_le_mul_of_nonneg_right hgle hgnn
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hS (div_nonneg zero_le_one (by linarith)))
  have hbase := bonfTailErr_le_of_sum_le (m := m) hq1 hS_nn hS hS2
  have harg :
      S_ub + 1 / (2 * (1 - 1 / ((q1_cut : ℝ) - 1))) * ((1 / ((q1_cut : ℝ) - 1)) * S_ub) =
        (1 + 1 / (2 * ((q1_cut : ℝ) - 2))) * S_ub := by
    have hne1 : (q1_cut : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (q1_cut : ℝ) - 2 ≠ 0 := by linarith
    have h1sub : (1 : ℝ) - 1 / ((q1_cut : ℝ) - 1) = ((q1_cut : ℝ) - 2) / ((q1_cut : ℝ) - 1) := by
      field_simp [hne1]; ring
    rw [h1sub]
    field_simp [hne1, hne2]
  rwa [harg] at hbase

/-- `N`-independent upper bound on `RTrunc gTot P₂ (2 * m)` for `P₂ = bonfBlockPrimes N z q1_cut p_star`,
combining `RTrunc_anti_even` and `RTrunc_even_analytic_ub`. -/
theorem RTrunc_bonfBlock_le_one_add_bonfTailErr {N z q1_cut p_star m : ℕ} (hEven : Even N) :
    RTrunc gTot (bonfBlockPrimes N z q1_cut p_star) (2 * m) ≤ 1 + bonfTailErr q1_cut p_star m := by
  have hev : Even (2 * m) := even_two_mul m
  have hsub : bonfBlockPrimes N z q1_cut p_star ⊆ oddPrimesIn q1_cut p_star :=
    bonfBlockPrimes_subset_oddPrimesIn hEven
  have h1 := RTrunc_anti_even hsub hev
    (gTot_oddPrimesIn_unit (q1_cut := q1_cut) (p_star := p_star))
  have h2 := RTrunc_even_analytic_ub hev
    (gTot_oddPrimesIn_unit (q1_cut := q1_cut) (p_star := p_star))
  exact h1.trans h2

/-- `N`-independent upper bound on `elemSym gTot P₂ (2 * m + 1) / V2 gTot P₂` for
`P₂ = bonfBlockPrimes N z q1_cut p_star`, combining `V2_anti` and `elemSym_le_pow_div_factorial`. -/
theorem elemSym_div_V2_bonfBlock_le_bonfTailErr {N z q1_cut p_star m : ℕ} (hEven : Even N) :
    elemSym gTot (bonfBlockPrimes N z q1_cut p_star) (2 * m + 1) /
        V2 gTot (bonfBlockPrimes N z q1_cut p_star) ≤
      bonfTailErr q1_cut p_star m := by
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set T := oddPrimesIn q1_cut p_star
  have hsub : P₂ ⊆ T := bonfBlockPrimes_subset_oddPrimesIn hEven
  have hV_T_pos : 0 < V2 gTot T := V2_pos fun p hp => (gTot_oddPrimesIn_unit p hp).2
  have hV_anti : V2 gTot T ≤ V2 gTot P₂ := V2_anti hsub gTot_oddPrimesIn_unit
  have helem_mono : elemSym gTot P₂ (2 * m + 1) ≤ elemSym gTot T (2 * m + 1) := by
    unfold elemSym
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hsub) ?_
    intro S hS _
    exact Finset.prod_nonneg fun p hp => (gTot_oddPrimesIn_unit p ((Finset.mem_powersetCard.mp hS).1 hp)).1
  have helem_ub : elemSym gTot T (2 * m + 1) ≤
      (∑ p ∈ T, gTot p) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) :=
    elemSym_le_pow_div_factorial (fun p hp => (gTot_oddPrimesIn_unit p hp).1) (2 * m + 1)
  have helem_nn : 0 ≤ elemSym gTot T (2 * m + 1) :=
    elemSym_nonneg (fun p hp => (gTot_oddPrimesIn_unit p hp).1) (2 * m + 1)
  have hstep1 : elemSym gTot P₂ (2 * m + 1) / V2 gTot P₂ ≤
      elemSym gTot T (2 * m + 1) / V2 gTot T :=
    div_le_div₀ helem_nn helem_mono hV_T_pos hV_anti
  have hstep2 : elemSym gTot T (2 * m + 1) / V2 gTot T ≤ bonfTailErr q1_cut p_star m := by
    unfold bonfTailErr
    rw [← div_div]
    exact div_le_div_of_nonneg_right helem_ub hV_T_pos.le
  exact hstep1.trans hstep2

end ThreeBlockPrimeSplit

section HybridBonferroniDivisors

private lemma primeFactors_prod_primes_b {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).primeFactors = R := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_ne,
      hp.primeFactors, ih hs, Finset.insert_eq]

private lemma squarefree_prod_primes_b {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Squarefree (∏ p ∈ R, p) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr fun heq => hps (heq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma totient_prod_primes_b {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Nat.totient (∏ p ∈ R, p) = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr fun heq => hps (heq ▸ hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma inv_totient_prod_primes_b {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (1 : ℝ) / (Nat.totient (∏ p ∈ R, p) : ℝ) = ∏ p ∈ R, gTot p := by
  rw [totient_prod_primes_b hR, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (hR p hp).one_lt.le
  rw [Nat.cast_sub hp1, Nat.cast_one, gTot, one_div]

private lemma ite_iff_and_mul_zero_b {R P Q : Prop} [Decidable R] [Decidable P] [Decidable Q]
    (h : R ↔ P ∧ Q) (x y : ℝ) :
    (if R then x * y else 0) = (if P then x else 0) * (if Q then y else 0) := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hR : R := h.mpr ⟨hP, hQ⟩
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hQ (h.mp hr).2
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mp hr).1
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mp hr).1
    simp [hP, hQ, hR]

/-- Three-block squarefree divisor set built from exact inclusion-exclusion on `Q₁`,
a cardinality predicate `C₂` on `P₂`, and a Rosser–Iwaniec predicate `W` on `P'`. -/
def hybridBonfDset (Q₁ P₂ P' : Finset ℕ)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] : Finset ℕ :=
  ((Q₁.powerset ×ˢ P₂.powerset.filter C₂) ×ˢ P'.powerset.filter W).image
    (fun SST => ∏ p ∈ (SST.1.1 ∪ SST.1.2) ∪ SST.2, p)

private lemma prod_three_union_injOn {Q₁ P₂ P' : Finset ℕ}
    (h12 : Disjoint Q₁ P₂) (h13 : Disjoint Q₁ P') (h23 : Disjoint P₂ P')
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun SST : (Finset ℕ × Finset ℕ) × Finset ℕ => ∏ p ∈ (SST.1.1 ∪ SST.1.2) ∪ SST.2, p)
      ((((Q₁.powerset ×ˢ P₂.powerset.filter C₂) ×ˢ P'.powerset.filter W :
        Finset ((Finset ℕ × Finset ℕ) × Finset ℕ))) :
        Set ((Finset ℕ × Finset ℕ) × Finset ℕ)) := by
  intro a ha b hb hEq
  have ha' := Finset.mem_product.mp ha
  have ha1 := Finset.mem_product.mp ha'.1
  have hb' := Finset.mem_product.mp hb
  have hb1 := Finset.mem_product.mp hb'.1
  have hS1a : a.1.1 ⊆ Q₁ := Finset.mem_powerset.mp ha1.1
  have hS2a : a.1.2 ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp ha1.2).1
  have hTa : a.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp ha'.2).1
  have hS1b : b.1.1 ⊆ Q₁ := Finset.mem_powerset.mp hb1.1
  have hS2b : b.1.2 ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hb1.2).1
  have hTb : b.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hb'.2).1
  have hpra : ∀ p ∈ (a.1.1 ∪ a.1.2) ∪ a.2, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS1a hS2a) hTa hp)
  have hprb : ∀ p ∈ (b.1.1 ∪ b.1.2) ∪ b.2, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS1b hS2b) hTb hp)
  have hunion : (a.1.1 ∪ a.1.2) ∪ a.2 = (b.1.1 ∪ b.1.2) ∪ b.2 := by
    dsimp only at hEq
    rw [← primeFactors_prod_primes_b hpra, ← primeFactors_prod_primes_b hprb, hEq]
  have h1 : a.1.1 = b.1.1 := by
    ext p; constructor
    · intro hp
      have hm : p ∈ (b.1.1 ∪ b.1.2) ∪ b.2 := hunion ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      rcases Finset.mem_union.mp hm with hm' | h3
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact h1'
        · exact absurd (hS2b h2') (Finset.disjoint_left.mp h12 (hS1a hp))
      · exact absurd (hTb h3) (Finset.disjoint_left.mp h13 (hS1a hp))
    · intro hp
      have hm : p ∈ (a.1.1 ∪ a.1.2) ∪ a.2 := hunion.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      rcases Finset.mem_union.mp hm with hm' | h3
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact h1'
        · exact absurd (hS2a h2') (Finset.disjoint_left.mp h12 (hS1b hp))
      · exact absurd (hTa h3) (Finset.disjoint_left.mp h13 (hS1b hp))
  have h2 : a.1.2 = b.1.2 := by
    ext p; constructor
    · intro hp
      have hm : p ∈ (b.1.1 ∪ b.1.2) ∪ b.2 := hunion ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      rcases Finset.mem_union.mp hm with hm' | h3
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact absurd (hS2a hp) (Finset.disjoint_left.mp h12 (hS1b h1'))
        · exact h2'
      · exact absurd (hTb h3) (Finset.disjoint_left.mp h23 (hS2a hp))
    · intro hp
      have hm : p ∈ (a.1.1 ∪ a.1.2) ∪ a.2 := hunion.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      rcases Finset.mem_union.mp hm with hm' | h3
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact absurd (hS2b hp) (Finset.disjoint_left.mp h12 (hS1a h1'))
        · exact h2'
      · exact absurd (hTa h3) (Finset.disjoint_left.mp h23 (hS2b hp))
  have h3 : a.2 = b.2 := by
    ext p; constructor
    · intro hp
      have hm : p ∈ (b.1.1 ∪ b.1.2) ∪ b.2 := hunion ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hm with hm' | h3'
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact absurd (hTa hp) (Finset.disjoint_left.mp h13 (hS1b h1'))
        · exact absurd (hTa hp) (Finset.disjoint_left.mp h23 (hS2b h2'))
      · exact h3'
    · intro hp
      have hm : p ∈ (a.1.1 ∪ a.1.2) ∪ a.2 := hunion.symm ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hm with hm' | h3'
      · rcases Finset.mem_union.mp hm' with h1' | h2'
        · exact absurd (hTb hp) (Finset.disjoint_left.mp h13 (hS1a h1'))
        · exact absurd (hTb hp) (Finset.disjoint_left.mp h23 (hS2a h2'))
      · exact h3'
  exact Prod.ext (Prod.ext h1 h2) h3

private lemma sqfreeMobiusLam_prod_three {Q₁ P₂ P' S₁ S₂ T : Finset ℕ}
    (h12 : Disjoint Q₁ P₂) (h13 : Disjoint Q₁ P') (h23 : Disjoint P₂ P')
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (hS₁ : S₁ ⊆ Q₁) (hS₂ : S₂ ⊆ P₂) (hT : T ⊆ P') :
    sqfreeMobiusLam (∏ p ∈ (S₁ ∪ S₂) ∪ T, p) =
      (-1 : ℝ) ^ (S₁.card + S₂.card) * (-1 : ℝ) ^ T.card := by
  have hpr : ∀ p ∈ (S₁ ∪ S₂) ∪ T, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hT hp)
  have hd12 : Disjoint S₁ S₂ :=
    Finset.disjoint_of_subset_left hS₁ (Finset.disjoint_of_subset_right hS₂ h12)
  have hd123 : Disjoint (S₁ ∪ S₂) T :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left hS₁ (Finset.disjoint_of_subset_right hT h13),
       Finset.disjoint_of_subset_left hS₂ (Finset.disjoint_of_subset_right hT h23)⟩
  unfold sqfreeMobiusLam
  rw [primeFactors_prod_primes_b hpr, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, pow_add]

theorem hybridBonfDset_squarefree {Q₁ P₂ P' : Finset ℕ}
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] :
    ∀ d ∈ hybridBonfDset Q₁ P₂ P' C₂ W, Squarefree d := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
  have hm := Finset.mem_product.mp hmem
  have hm1 := Finset.mem_product.mp hm.1
  have hS₁ : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hm1.1
  have hS₂ : S₂ ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hm1.2).1
  have hT : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hm.2).1
  exact squarefree_prod_primes_b fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hT hp)

private lemma hybridBonfDset_pos_cop_smooth {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] :
    ∀ d ∈ hybridBonfDset (exactBlockPrimes N z q1_cut)
        (bonfBlockPrimes N z q1_cut p_star) (largeBlockPrimes N z p_star) C₂ W,
      (1 ≤ d ∧ Nat.Coprime N d) ∧ (∀ r : ℕ, r.Prime → r ∣ d → r < z) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
  have hm := Finset.mem_product.mp hmem
  have hm1 := Finset.mem_product.mp hm.1
  have hS₁ : S₁ ⊆ exactBlockPrimes N z q1_cut := Finset.mem_powerset.mp hm1.1
  have hS₂ : S₂ ⊆ bonfBlockPrimes N z q1_cut p_star :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hm1.2).1
  have hT : T ⊆ largeBlockPrimes N z p_star :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hm.2).1
  have hsub : (S₁ ∪ S₂) ∪ T ⊆ sievePrimes N z := by
    rw [← threeBlock_union_eq_sievePrimes hq1]
    exact Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hT
  have hpr : ∀ p ∈ (S₁ ∪ S₂) ∪ T, p.Prime := fun p hp => sievePrimes_prime p (hsub hp)
  have hpos : 1 ≤ ∏ p ∈ (S₁ ∪ S₂) ∪ T, p := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hcop : Nat.Coprime N (∏ p ∈ (S₁ ∪ S₂) ∪ T, p) :=
    Nat.Coprime.prod_right fun p hp => by
      have hsp := mem_sievePrimes_iff.mp (hsub hp)
      exact Nat.coprime_comm.mp (hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2)
  have hsmooth : ∀ r : ℕ, r.Prime → r ∣ ∏ p ∈ (S₁ ∪ S₂) ∪ T, p → r < z := by
    intro r hr hrd
    have hmem' : r ∈ (∏ p ∈ (S₁ ∪ S₂) ∪ T, p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrd, by lia⟩
    rw [primeFactors_prod_primes_b hpr] at hmem'
    exact (mem_sievePrimes_iff.mp (hsub hmem')).1
  exact ⟨⟨hpos, hcop⟩, hsmooth⟩

/-- Disjointness of the even-truncated (`|S₂| ≤ 2 * m`) and exact-odd (`|S₂| = 2 * m + 1`)
three-block divisor sets. -/
theorem disjoint_hybridBonfDset_even_odd {Q₁ P₂ P' : Finset ℕ}
    (h12 : Disjoint Q₁ P₂) (_h13 : Disjoint Q₁ P') (h23 : Disjoint P₂ P')
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (m : ℕ) (W₁ W₂ : Finset ℕ → Prop) [DecidablePred W₁] [DecidablePred W₂] :
    Disjoint
      (hybridBonfDset Q₁ P₂ P' (fun S₂ => S₂.card ≤ 2 * m) W₁)
      (hybridBonfDset Q₁ P₂ P' (fun S₂ => S₂.card = 2 * m + 1) W₂) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rcases Finset.mem_image.mp hd1 with ⟨⟨⟨S₁, S₂⟩, T₁⟩, h1, rfl⟩
  rcases Finset.mem_image.mp hd2 with ⟨⟨⟨R₁, R₂⟩, T₂⟩, h2, hEq⟩
  have hm1 := Finset.mem_product.mp h1
  have hm1' := Finset.mem_product.mp hm1.1
  have hm2 := Finset.mem_product.mp h2
  have hm2' := Finset.mem_product.mp hm2.1
  have hS₁ : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hm1'.1
  have hS₂ : S₂ ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hm1'.2).1
  have hS₂_le : S₂.card ≤ 2 * m := (Finset.mem_filter.mp hm1'.2).2
  have hT₁ : T₁ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hm1.2).1
  have hR₁ : R₁ ⊆ Q₁ := Finset.mem_powerset.mp hm2'.1
  have hR₂ : R₂ ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hm2'.2).1
  have hR₂_eq : R₂.card = 2 * m + 1 := (Finset.mem_filter.mp hm2'.2).2
  have hT₂ : T₂ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hm2.2).1
  have hpr1 : ∀ p ∈ (S₁ ∪ S₂) ∪ T₁, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hT₁ hp)
  have hpr2 : ∀ p ∈ (R₁ ∪ R₂) ∪ T₂, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hR₁ hR₂) hT₂ hp)
  have hunion : (R₁ ∪ R₂) ∪ T₂ = (S₁ ∪ S₂) ∪ T₁ := by
    rw [← primeFactors_prod_primes_b hpr2, ← primeFactors_prod_primes_b hpr1, hEq]
  have hS₂_eq_R₂ : R₂ = S₂ := by
    ext p; constructor
    · intro hp
      have hm : p ∈ (S₁ ∪ S₂) ∪ T₁ := hunion ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      rcases Finset.mem_union.mp hm with hm' | ht
      · rcases Finset.mem_union.mp hm' with hq | hp2
        · exact absurd (hR₂ hp) (Finset.disjoint_left.mp h12 (hS₁ hq))
        · exact hp2
      · exact absurd (hT₁ ht) (Finset.disjoint_left.mp h23 (hR₂ hp))
    · intro hp
      have hm : p ∈ (R₁ ∪ R₂) ∪ T₂ := hunion.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      rcases Finset.mem_union.mp hm with hm' | ht
      · rcases Finset.mem_union.mp hm' with hq | hp2
        · exact absurd (hS₂ hp) (Finset.disjoint_left.mp h12 (hR₁ hq))
        · exact hp2
      · exact absurd (hT₂ ht) (Finset.disjoint_left.mp h23 (hS₂ hp))
  rw [hS₂_eq_R₂] at hR₂_eq
  lia

/-- Exact factorization of the pointwise divisibility sum over `hybridBonfDset Q₁ P₂ P' C₂ W`. -/
theorem hybridBonf_divisibility_sum_eq {Q₁ P₂ P' : Finset ℕ}
    (h12 : Disjoint Q₁ P₂) (h13 : Disjoint Q₁ P') (h23 : Disjoint P₂ P')
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] (a : ℕ) :
    (∑ d ∈ hybridBonfDset Q₁ P₂ P' C₂ W, if d ∣ a then sqfreeMobiusLam d else 0) =
      (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter C₂,
        if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) *
      (∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter W, (-1 : ℝ) ^ T.card) := by
  unfold hybridBonfDset
  rw [Finset.sum_image (prod_three_union_injOn h12 h13 h23 hprime C₂ W)]
  rw [Finset.sum_product]
  have hinner :
      (∑ S ∈ Q₁.powerset ×ˢ P₂.powerset.filter C₂, ∑ T ∈ P'.powerset.filter W,
        if (∏ p ∈ (S.1 ∪ S.2) ∪ T, p) ∣ a then sqfreeMobiusLam (∏ p ∈ (S.1 ∪ S.2) ∪ T, p) else 0) =
      (∑ S ∈ Q₁.powerset ×ˢ P₂.powerset.filter C₂,
        if (∀ p ∈ S.1, p ∣ a) ∧ (∀ p ∈ S.2, p ∣ a) then (-1 : ℝ) ^ (S.1.card + S.2.card) else 0) *
      (∑ T ∈ P'.powerset.filter W, if ∀ p ∈ T, p ∣ a then (-1 : ℝ) ^ T.card else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hS' := Finset.mem_product.mp hS
    have hS₁ : S.1 ⊆ Q₁ := Finset.mem_powerset.mp hS'.1
    have hS₂ : S.2 ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS'.2).1
    have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hpr : ∀ p ∈ (S.1 ∪ S.2) ∪ T, p.Prime := fun p hp =>
      hprime p (Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hTsub hp)
    have hdvd_iff :
        (∏ p ∈ (S.1 ∪ S.2) ∪ T, p) ∣ a ↔
          ((∀ p ∈ S.1, p ∣ a) ∧ (∀ p ∈ S.2, p ∣ a)) ∧ (∀ p ∈ T, p ∣ a) := by
      rw [← forall_dvd_iff_prod_dvd_of_prime hpr a]
      simp [or_imp, forall_and, and_assoc]
    rw [sqfreeMobiusLam_prod_three h12 h13 h23 hprime hS₁ hS₂ hTsub]
    exact ite_iff_and_mul_zero_b hdvd_iff ((-1 : ℝ) ^ (S.1.card + S.2.card)) ((-1 : ℝ) ^ T.card)
  rw [hinner, Finset.sum_product]
  congr 1
  have hfilt : (P'.filter (fun p => p ∣ a)).powerset.filter W =
      (P'.powerset.filter W).filter (fun T => ∀ p ∈ T, p ∣ a) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hWT⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hWT⟩,
        fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
    · rintro ⟨⟨hTP', hWT⟩, hTa⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP' hp, hTa p hp⟩, hWT⟩
  rw [hfilt]
  exact (Finset.sum_filter (s := P'.powerset.filter W)
    (p := fun T => ∀ p ∈ T, p ∣ a) (f := fun T => (-1 : ℝ) ^ T.card)).symm

/-- Exact factorization of the totient-reciprocal sum over `hybridBonfDset Q₁ P₂ P' C₂ W`. -/
theorem hybridBonf_totient_sum_eq {Q₁ P₂ P' : Finset ℕ}
    (h12 : Disjoint Q₁ P₂) (h13 : Disjoint Q₁ P') (h23 : Disjoint P₂ P')
    (hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime)
    (C₂ : Finset ℕ → Prop) [DecidablePred C₂]
    (W : Finset ℕ → Prop) [DecidablePred W] :
    (∑ d ∈ hybridBonfDset Q₁ P₂ P' C₂ W, sqfreeMobiusLam d / (Nat.totient d : ℝ)) =
      sieveV gTot Q₁ *
        (∑ S₂ ∈ P₂.powerset.filter C₂, (-1 : ℝ) ^ S₂.card * ∏ p ∈ S₂, gTot p) *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gTot p) := by
  unfold hybridBonfDset
  rw [Finset.sum_image (prod_three_union_injOn h12 h13 h23 hprime C₂ W)]
  rw [Finset.sum_product, Finset.sum_product, sieveV_eq_sum_powerset]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hS₁sub : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hS₁
  have hS₂sub : S₂ ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
  have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hpr : ∀ p ∈ (S₁ ∪ S₂) ∪ T, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union (Finset.union_subset_union hS₁sub hS₂sub) hTsub hp)
  have hd12 : Disjoint S₁ S₂ :=
    Finset.disjoint_of_subset_left hS₁sub (Finset.disjoint_of_subset_right hS₂sub h12)
  have hd123 : Disjoint (S₁ ∪ S₂) T :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left hS₁sub (Finset.disjoint_of_subset_right hTsub h13),
       Finset.disjoint_of_subset_left hS₂sub (Finset.disjoint_of_subset_right hTsub h23)⟩
  rw [sqfreeMobiusLam_prod_three h12 h13 h23 hprime hS₁sub hS₂sub hTsub, div_eq_mul_one_div,
    inv_totient_prod_primes_b hpr, Finset.prod_union hd123, Finset.prod_union hd12, pow_add]
  ring

private lemma sum_powerset_le_eq_gTrunc (w : ℕ → ℝ) (P₂ : Finset ℕ) (k : ℕ) :
    (∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ k),
      (-1 : ℝ) ^ S₂.card * ∏ p ∈ S₂, w p) = gTrunc w P₂ k := by
  unfold gTrunc elemSym
  have hbij :
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ∑ S ∈ P₂.powersetCard j, ∏ p ∈ S, w p) =
      ∑ j ∈ Finset.range (k + 1), ∑ S ∈ P₂.powersetCard j, (-1 : ℝ) ^ S.card * ∏ p ∈ S, w p := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hbij]
  symm
  have hpart : P₂.powerset.filter (fun S₂ => S₂.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun j => P₂.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩
      exact ⟨S.card, by lia, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩
      exact ⟨hsub, by lia⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
      (fun j => P₂.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hi hj
    have hci := (Finset.mem_powersetCard.mp hi).2
    have hcj := (Finset.mem_powersetCard.mp hj).2
    exact hij (hci.symm.trans hcj)
  rw [hpart, Finset.sum_biUnion hdisj]

private lemma sum_powerset_eq_card_eq_elemSym (w : ℕ → ℝ) (P₂ : Finset ℕ) (k : ℕ) :
    (∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card = k),
      (-1 : ℝ) ^ S₂.card * ∏ p ∈ S₂, w p) = (-1 : ℝ) ^ k * elemSym w P₂ k := by
  have hfilt : P₂.powerset.filter (fun S₂ => S₂.card = k) = P₂.powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilt, elemSym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private lemma bonf_pointwise_real (Q₁ P₂ : Finset ℕ) (a m : ℕ) (hdisj : Disjoint Q₁ P₂) :
    (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m + 1),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) ≤
      (if (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) then (1 : ℝ) else 0) ∧
    (if (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) then (1 : ℝ) else 0) ≤
      (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m),
        if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) := by
  have hz := bonferroni_hybrid_pointwise Q₁ P₂ a m hdisj
  constructor
  · have h1 := Int.cast_le (R := ℝ).mpr hz.1
    push_cast at h1
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using h1
  · have h2 := Int.cast_le (R := ℝ).mpr hz.2
    push_cast at h2
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using h2

private lemma bonf_alpha_odd_sub_even_eq (Q₁ P₂ : Finset ℕ) (a m : ℕ) :
    (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m + 1),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) -
    (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) =
    ∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card = 2 * m + 1),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  have hunion : P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m + 1) =
      P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m) ∪
        P₂.powerset.filter (fun S₂ => S₂.card = 2 * m + 1) := by
    ext S₂
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hsub, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hsub, by lia⟩
      · exact Or.inr ⟨hsub, heq⟩
    · rintro (⟨hsub, hle⟩ | ⟨hsub, heq⟩)
      · exact ⟨hsub, by lia⟩
      · exact ⟨hsub, by lia⟩
  have hdisj : Disjoint
      (P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m))
      (P₂.powerset.filter (fun S₂ => S₂.card = 2 * m + 1)) := by
    rw [Finset.disjoint_left]
    intro S₂ h1 h2
    have hle := (Finset.mem_filter.mp h1).2
    have heq := (Finset.mem_filter.mp h2).2
    lia
  rw [hunion, Finset.sum_union hdisj]
  ring

end HybridBonferroniDivisors

section BonfPreSievedSieveSpecs

private lemma sieve_indicator_threeBlock_iff {N z q1_cut p_star : ℕ} (hq1 : q1_cut ≤ p_star) (a : ℕ) :
    (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
      (((∀ p ∈ exactBlockPrimes N z q1_cut, ¬ p ∣ a) ∧
          (∀ p ∈ bonfBlockPrimes N z q1_cut p_star, ¬ p ∣ a)) ∧
        (largeBlockPrimes N z p_star).filter (fun p => p ∣ a) = ∅) := by
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  constructor
  · intro hall
    refine ⟨⟨fun r hr => ?_, fun r hr => ?_⟩, ?_⟩
    · have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr)
      exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2
    · have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr)
      exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr'.1)
      exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2 hr'.2
  · rintro ⟨⟨hQ₁, hP₂⟩, hP'⟩ r hr hpr hndvd
    have hmem : r ∈ (Q₁ ∪ P₂) ∪ P' := by
      rw [threeBlock_union_eq_sievePrimes hq1]
      exact mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hndvd⟩
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hQ₁ r h1
      · exact hP₂ r h2
    · intro hra
      exact Finset.notMem_empty r (hP' ▸ Finset.mem_filter.mpr ⟨h3, hra⟩)

/-- **Hybrid Truncated Bonferroni Pre-Sieved Squarefree Rosser–Iwaniec Lower Sieve Spec**:
combines exact IE on `Q₁ = {p < q1_cut}`, truncated Bonferroni (`|S₂| ≤ 2 * m` / `|S₂| = 2 * m + 1`)
on `P₂ = {q1_cut ≤ p < p_star}`, and Rosser–Iwaniec `DMinus` / `DPlus` on `P' = {p_star ≤ p < z}`
via `BuchstabSwitchingK2.bonf_bilinear_lower_real`, preserving exact weight `|lam d| = 1` and
squarefreeness on every divisor `d`. -/
def bonfPreSievedLowerSieveSpec (N z q1_cut p_star m : ℕ) (hq1 : q1_cut ≤ p_star)
    (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    BuchstabSwitchingK2.External.LowerSieveSpec N z where
  Dset :=
    hybridBonfDset (exactBlockPrimes N z q1_cut) (bonfBlockPrimes N z q1_cut p_star)
      (largeBlockPrimes N z p_star) (fun S₂ => S₂.card ≤ 2 * m) (DMinus D_RI) ∪
    hybridBonfDset (exactBlockPrimes N z q1_cut) (bonfBlockPrimes N z q1_cut p_star)
      (largeBlockPrimes N z p_star) (fun S₂ => S₂.card = 2 * m + 1) (DPlus D_RI)
  lam := sqfreeMobiusLam
  Dset_pos_cop := fun d hd => by
    rcases Finset.mem_union.mp hd with h1 | h2
    · exact (hybridBonfDset_pos_cop_smooth hq1 _ (DMinus D_RI) d h1).1
    · exact (hybridBonfDset_pos_cop_smooth hq1 _ (DPlus D_RI) d h2).1
  Dset_smooth := fun d hd => by
    rcases Finset.mem_union.mp hd with h1 | h2
    · exact (hybridBonfDset_pos_cop_smooth hq1 _ (DMinus D_RI) d h1).2
    · exact (hybridBonfDset_pos_cop_smooth hq1 _ (DPlus D_RI) d h2).2
  lam_abs := fun d _ => abs_sqfreeMobiusLam_le_one d
  lower_dom := by
    intro a
    set Q₁ := exactBlockPrimes N z q1_cut
    set P₂ := bonfBlockPrimes N z q1_cut p_star
    set P' := largeBlockPrimes N z p_star
    have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z q1_cut p_star
    have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
    have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z q1_cut p_star
    have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
      rw [threeBlock_union_eq_sievePrimes hq1]
      exact sievePrimes_prime
    have hdisjD := disjoint_hybridBonfDset_even_odd h12 h13 h23 hprime m (DMinus D_RI) (DPlus D_RI)
    rw [Finset.sum_union hdisjD,
      hybridBonf_divisibility_sum_eq h12 h13 h23 hprime _ (DMinus D_RI) a,
      hybridBonf_divisibility_sum_eq h12 h13 h23 hprime _ (DPlus D_RI) a]
    set αp : ℝ := ∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0
    set αm : ℝ := ∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m + 1),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0
    set βm : ℝ := ∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter (DMinus D_RI), (-1 : ℝ) ^ T.card
    set βp : ℝ := ∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter (DPlus D_RI), (-1 : ℝ) ^ T.card
    set I₀ : ℝ := if (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) then (1 : ℝ) else 0
    set I₁ : ℝ := if P'.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0
    have hdiff : ∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card = 2 * m + 1),
        (if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0) =
        αm - αp := (bonf_alpha_odd_sub_even_eq Q₁ P₂ a m).symm
    rw [hdiff]
    have hP'_pos : ∀ p ∈ P'.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
      (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
    have hα := bonf_pointwise_real Q₁ P₂ a m h12
    have hβ_lo : βm ≤ I₁ := by
      have hri := rosser_iwaniec_pointwise_lower (P'.filter (fun p => p ∣ a)) D_RI hP'_pos hD_RI
      have hcast := Int.cast_le (R := ℝ).mpr hri
      push_cast at hcast
      simpa [βm, I₁, apply_ite (Int.cast : ℤ → ℝ)] using hcast
    have hβ_hi : I₁ ≤ βp :=
      rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ a)) D_RI hP'_pos hD_RI
    have hI₀_nn : 0 ≤ I₀ := by dsimp [I₀]; split_ifs <;> norm_num
    have hI₁_nn : 0 ≤ I₁ := by dsimp [I₁]; split_ifs <;> norm_num
    have hbilin := BuchstabSwitchingK2.bonf_bilinear_lower_real hI₀_nn hI₁_nn hα.1 hα.2 hβ_lo hβ_hi
    have hprod : I₀ * I₁ =
        if (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) then (1 : ℝ) else 0 := by
      have h := ite_iff_and_mul_zero_b (sieve_indicator_threeBlock_iff (N := N) (z := z) hq1 a)
        (1 : ℝ) (1 : ℝ)
      simp only [one_mul] at h
      exact h.symm
    linarith

/-- **Hybrid Truncated Bonferroni Pre-Sieved Squarefree Rosser–Iwaniec Upper Sub-Sieve Family**:
combines exact IE on `Q₁ = {p < q1_cut}`, truncated Bonferroni (`|S₂| ≤ 2 * m`) on
`P₂ = {q1_cut ≤ p < p_star}`, and Rosser–Iwaniec `DPlus (D_RI q)` on `P' = {p_star ≤ p < z}`
via `BuchstabSwitchingK2.bonf_bilinear_upper_real`. -/
def bonfPreSievedUpperSubSieveFamily (N z y q1_cut p_star m : ℕ) (hq1 : q1_cut ≤ p_star)
    (D_RI : ℕ → ℝ) (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q) :
    BuchstabSwitchingK2.External.UpperSubSieveFamily N z y where
  Dset q :=
    hybridBonfDset (exactBlockPrimes N z q1_cut) (bonfBlockPrimes N z q1_cut p_star)
      (largeBlockPrimes N z p_star) (fun S₂ => S₂.card ≤ 2 * m) (DPlus (D_RI q))
  lam _ := sqfreeMobiusLam
  Dset_pos_cop := fun q _ d hd => (hybridBonfDset_pos_cop_smooth hq1 _ (DPlus (D_RI q)) d hd).1
  Dset_smooth := fun q _ d hd => (hybridBonfDset_pos_cop_smooth hq1 _ (DPlus (D_RI q)) d hd).2
  lam_abs := fun _ _ d _ => abs_sqfreeMobiusLam_le_one d
  upper_dom := by
    intro q hq a
    set Q₁ := exactBlockPrimes N z q1_cut
    set P₂ := bonfBlockPrimes N z q1_cut p_star
    set P' := largeBlockPrimes N z p_star
    have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z q1_cut p_star
    have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
    have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z q1_cut p_star
    have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
      rw [threeBlock_union_eq_sievePrimes hq1]
      exact sievePrimes_prime
    rw [hybridBonf_divisibility_sum_eq h12 h13 h23 hprime _ (DPlus (D_RI q)) a]
    set I₀ : ℝ := if (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) then (1 : ℝ) else 0
    set I₁ : ℝ := if P'.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0
    have hP'_pos : ∀ p ∈ P'.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
      (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
    have hα := bonf_pointwise_real Q₁ P₂ a m h12
    have hβ_hi := rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ a)) (D_RI q) hP'_pos
      (hD_RI q hq)
    have hI₀_nn : 0 ≤ I₀ := by dsimp [I₀]; split_ifs <;> norm_num
    have hI₁_nn : 0 ≤ I₁ := by dsimp [I₁]; split_ifs <;> norm_num
    have hbilin := BuchstabSwitchingK2.bonf_bilinear_upper_real hI₀_nn hI₁_nn hα.2 hβ_hi
    have hprod : I₀ * I₁ =
        if (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) then (1 : ℝ) else 0 := by
      have h := ite_iff_and_mul_zero_b (sieve_indicator_threeBlock_iff (N := N) (z := z) hq1 a)
        (1 : ℝ) (1 : ℝ)
      simp only [one_mul] at h
      exact h.symm
    linarith

/-- Every divisor in `bonfPreSievedLowerSieveSpec` is squarefree. -/
theorem bonfPreSievedLowerSieveSpec_squarefree (N z q1_cut p_star m : ℕ) (hq1 : q1_cut ≤ p_star)
    (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    ∀ d ∈ (bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI).Dset, Squarefree d := by
  intro d hd
  have hprime : ∀ p ∈ (exactBlockPrimes N z q1_cut ∪ bonfBlockPrimes N z q1_cut p_star) ∪
      largeBlockPrimes N z p_star, p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  rcases Finset.mem_union.mp hd with h1 | h2
  · exact hybridBonfDset_squarefree hprime _ (DMinus D_RI) d h1
  · exact hybridBonfDset_squarefree hprime _ (DPlus D_RI) d h2

/-- Every divisor in `bonfPreSievedUpperSubSieveFamily` is squarefree. -/
theorem bonfPreSievedUpperSubSieveFamily_squarefree (N z y q1_cut p_star m : ℕ)
    (hq1 : q1_cut ≤ p_star) (D_RI : ℕ → ℝ)
    (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q) :
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      ∀ d ∈ (bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI).Dset q,
        Squarefree d := by
  intro q _
  refine hybridBonfDset_squarefree ?_ _ (DPlus (D_RI q))
  rw [threeBlock_union_eq_sievePrimes hq1]
  exact sievePrimes_prime

private lemma prod_exactBlock_bonfBlock_le_cap {N z q1_cut p_star k : ℕ}
    (hEven : Even N) (hp_star : 2 ≤ p_star)
    {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ exactBlockPrimes N z q1_cut)
    (hS₂ : S₂ ⊆ bonfBlockPrimes N z q1_cut p_star)
    (hcard : S₂.card ≤ k) :
    ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (bonfDivisorCap q1_cut p_star k : ℝ) := by
  have hd12 : Disjoint S₁ S₂ :=
    Finset.disjoint_of_subset_left hS₁
      (Finset.disjoint_of_subset_right hS₂ (disjoint_exactBlock_bonfBlock N z q1_cut p_star))
  have h1 : ∏ p ∈ S₁, p ≤ oddPrimorial q1_cut := by
    have hle1 : ∏ p ∈ S₁, p ≤ ∏ p ∈ exactBlockPrimes N z q1_cut, p :=
      Finset.prod_le_prod_of_subset_of_one_le hS₁ fun p hp _ => (exactBlockPrimes_prime p hp).pos
    exact hle1.trans (prod_smallBlockPrimes_le_oddPrimorial hEven)
  have h2 : ∏ p ∈ S₂, p ≤ (p_star - 1) ^ k := by
    have hle : ∏ p ∈ S₂, p ≤ (p_star - 1) ^ S₂.card := by
      calc ∏ p ∈ S₂, p ≤ ∏ _p ∈ S₂, (p_star - 1) := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hlt := (Finset.mem_filter.mp (hS₂ hp)).2.2
            lia
        _ = (p_star - 1) ^ S₂.card := by rw [Finset.prod_const]
    exact hle.trans (Nat.pow_le_pow_right (by lia) hcard)
  have hnat : ∏ p ∈ S₁ ∪ S₂, p ≤ bonfDivisorCap q1_cut p_star k := by
    rw [Finset.prod_union hd12]
    exact Nat.mul_le_mul h1 h2
  exact_mod_cast hnat

/-- Support level bound for `bonfPreSievedLowerSieveSpec`: every `d ∈ L.Dset` satisfies
`(d : ℝ) ≤ D_A` whenever `2 ≤ p_star`, `1 < D_RI`, `z ≤ D_RI`, and
`(bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) * D_RI ≤ D_A`. -/
theorem bonfPreSievedLowerSieveSpec_le {N z q1_cut p_star m : ℕ}
    (hEven : Even N) (hq1 : q1_cut ≤ p_star) (hp_star : 2 ≤ p_star) {D_RI D_A : ℝ}
    (hD_RI1 : 1 < D_RI) (hzD : (z : ℝ) ≤ D_RI)
    (hprod : (bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) * D_RI ≤ D_A) :
    ∀ d ∈ (bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI1.le).Dset,
      (d : ℝ) ≤ D_A := by
  intro d hd
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hdisj123 : Disjoint (Q₁ ∪ P₂) P' := by
    rw [exactBlock_union_bonfBlock_eq_smallBlock hq1]
    exact disjoint_smallBlock_largeBlock N z p_star
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · rcases Finset.mem_image.mp hd1 with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
    have hm := Finset.mem_product.mp hmem
    have hm1 := Finset.mem_product.mp hm.1
    have hS₁ : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hm1.1
    have hS₂_f := Finset.mem_filter.mp hm1.2
    have hS₂ : S₂ ⊆ P₂ := Finset.mem_powerset.mp hS₂_f.1
    have hT_f := Finset.mem_filter.mp hm.2
    have hT : T ⊆ P' := Finset.mem_powerset.mp hT_f.1
    have hdisjST : Disjoint (S₁ ∪ S₂) T :=
      Finset.disjoint_of_subset_left (Finset.union_subset_union hS₁ hS₂)
        (Finset.disjoint_of_subset_right hT hdisj123)
    have hcap : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) :=
      prod_exactBlock_bonfBlock_le_cap hEven hp_star hS₁ hS₂ (by lia)
    have hT_lt : (∏ p ∈ T, (p : ℝ)) < D_RI := by
      have hlt : ∀ p ∈ T, (p : ℝ) < D_RI := fun p hp =>
        lt_of_lt_of_le (by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ (hT hp))).1) hzD
      exact DMinus_prod_lt D_RI T hD_RI1 hT_f.2 (fun _ => hlt)
    rw [Finset.prod_union hdisjST, Nat.cast_mul]
    have hT_cast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D_RI := by simpa [Nat.cast_prod] using hT_lt.le
    exact le_trans (mul_le_mul hcap hT_cast (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hprod
  · rcases Finset.mem_image.mp hd2 with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
    have hm := Finset.mem_product.mp hmem
    have hm1 := Finset.mem_product.mp hm.1
    have hS₁ : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hm1.1
    have hS₂_f := Finset.mem_filter.mp hm1.2
    have hS₂ : S₂ ⊆ P₂ := Finset.mem_powerset.mp hS₂_f.1
    have hT_f := Finset.mem_filter.mp hm.2
    have hT : T ⊆ P' := Finset.mem_powerset.mp hT_f.1
    have hdisjST : Disjoint (S₁ ∪ S₂) T :=
      Finset.disjoint_of_subset_left (Finset.union_subset_union hS₁ hS₂)
        (Finset.disjoint_of_subset_right hT hdisj123)
    have hcap : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) :=
      prod_exactBlock_bonfBlock_le_cap hEven hp_star hS₁ hS₂ (by lia)
    have hT_lt : (∏ p ∈ T, (p : ℝ)) < D_RI :=
      DPlus_prod_lt D_RI T hD_RI1 hT_f.2
    rw [Finset.prod_union hdisjST, Nat.cast_mul]
    have hT_cast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D_RI := by simpa [Nat.cast_prod] using hT_lt.le
    exact le_trans (mul_le_mul hcap hT_cast (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hprod

/-- Support level bound for `bonfPreSievedUpperSubSieveFamily`: every `q ∈ midPrimes N z y` and
`d ∈ U.Dset q` satisfy `((q * d : ℕ) : ℝ) ≤ D_A` whenever `2 ≤ p_star`, `1 < D_RI q`, and
`(q : ℝ) * ((bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D_RI q) ≤ D_A`. -/
theorem bonfPreSievedUpperSubSieveFamily_le {N z y q1_cut p_star m : ℕ}
    (hEven : Even N) (hq1 : q1_cut ≤ p_star) (hp_star : 2 ≤ p_star)
    {D_RI : ℕ → ℝ} {D_A : ℝ}
    (hD_RI1 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_RI q)
    (hprod : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (q : ℝ) * ((bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D_RI q) ≤ D_A) :
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      ∀ d ∈ (bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI
        (fun q hq => (hD_RI1 q hq).le)).Dset q,
        ((q * d : ℕ) : ℝ) ≤ D_A := by
  intro q hq d hd
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hdisj123 : Disjoint (Q₁ ∪ P₂) P' := by
    rw [exactBlock_union_bonfBlock_eq_smallBlock hq1]
    exact disjoint_smallBlock_largeBlock N z p_star
  rcases Finset.mem_image.mp hd with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
  have hm := Finset.mem_product.mp hmem
  have hm1 := Finset.mem_product.mp hm.1
  have hS₁ : S₁ ⊆ Q₁ := Finset.mem_powerset.mp hm1.1
  have hS₂_f := Finset.mem_filter.mp hm1.2
  have hS₂ : S₂ ⊆ P₂ := Finset.mem_powerset.mp hS₂_f.1
  have hT_f := Finset.mem_filter.mp hm.2
  have hT : T ⊆ P' := Finset.mem_powerset.mp hT_f.1
  have hdisjST : Disjoint (S₁ ∪ S₂) T :=
    Finset.disjoint_of_subset_left (Finset.union_subset_union hS₁ hS₂)
      (Finset.disjoint_of_subset_right hT hdisj123)
  have hcap : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) :=
    prod_exactBlock_bonfBlock_le_cap hEven hp_star hS₁ hS₂ hS₂_f.2
  have hT_lt : (∏ p ∈ T, (p : ℝ)) < D_RI q :=
    DPlus_prod_lt (D_RI q) T (hD_RI1 q hq) hT_f.2
  have hT_cast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D_RI q := by simpa [Nat.cast_prod] using hT_lt.le
  rw [Finset.prod_union hdisjST, Nat.cast_mul, Nat.cast_mul]
  have hd_le : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ) ≤
      (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D_RI q :=
    mul_le_mul hcap hT_cast (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg q)) (hprod q hq)

end BonfPreSievedSieveSpecs

section BonfTotientMainTermBounds

/-- Exact combinatorial identity for the lower-sieve totient sum in terms of `sieveV`,
`gTrunc`, `elemSym`, and `T_sum`. -/
theorem bonfPreSievedLower_totient_sum_eq (N z q1_cut p_star m : ℕ) (hq1 : q1_cut ≤ p_star)
    (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    let L := bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI
    let Q₁ := exactBlockPrimes N z q1_cut
    let P₂ := bonfBlockPrimes N z q1_cut p_star
    let P' := largeBlockPrimes N z p_star
    (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) =
      sieveV gTot Q₁ *
        (gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') -
          elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P')) := by
  intro L Q₁ P₂ P'
  have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z q1_cut p_star
  have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
  have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z q1_cut p_star
  have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  have hdisjD := disjoint_hybridBonfDset_even_odd h12 h13 h23 hprime m (DMinus D_RI) (DPlus D_RI)
  change (∑ d ∈ hybridBonfDset Q₁ P₂ P' (fun S₂ => S₂.card ≤ 2 * m) (DMinus D_RI) ∪
      hybridBonfDset Q₁ P₂ P' (fun S₂ => S₂.card = 2 * m + 1) (DPlus D_RI),
      sqfreeMobiusLam d / (Nat.totient d : ℝ)) = _
  rw [Finset.sum_union hdisjD,
    hybridBonf_totient_sum_eq h12 h13 h23 hprime _ (DMinus D_RI),
    hybridBonf_totient_sum_eq h12 h13 h23 hprime _ (DPlus D_RI),
    sum_powerset_le_eq_gTrunc, sum_powerset_eq_card_eq_elemSym,
    ri_main_term_lower_eq gTot D_RI P' hP'_pos,
    ri_main_term_upper_eq gTot D_RI P' hP'_pos]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [hodd]
  ring

/-- Exact combinatorial identity for the shifted upper-sieve totient sum at `q ∈ midPrimes N z y`. -/
theorem bonfPreSievedUpper_totient_sum_eq (N z y q1_cut p_star m : ℕ) (hq1 : q1_cut ≤ p_star)
    (D_RI : ℕ → ℝ) (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q)
    {q : ℕ} (hq : q ∈ BuchstabSwitchingK2.midPrimes N z y) :
    let U := bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI
    let Q₁ := exactBlockPrimes N z q1_cut
    let P₂ := bonfBlockPrimes N z q1_cut p_star
    let P' := largeBlockPrimes N z p_star
    (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
      (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P')) := by
  intro U Q₁ P₂ P'
  have hq_mem := Finset.mem_filter.mp hq
  have hq_ge_z : z ≤ q := (Finset.mem_Ico.mp hq_mem.1).1
  have hq_pr : q.Prime := hq_mem.2.1
  have hfactor :
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
        (1 / ((q : ℝ) - 1)) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hnotdvd : ¬ q ∣ d := fun hqd => by
      have hlt := U.Dset_smooth q hq d hd q hq_pr hqd
      lia
    have hcop : Nat.Coprime q d := hq_pr.coprime_iff_not_dvd.mpr hnotdvd
    rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr, Nat.cast_mul,
      Nat.cast_sub hq_pr.one_lt.le, Nat.cast_one, div_eq_mul_inv, mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, one_mul]
    ring
  rw [hfactor]
  congr 1
  have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z q1_cut p_star
  have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
  have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z q1_cut p_star
  have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  change (∑ d ∈ hybridBonfDset Q₁ P₂ P' (fun S₂ => S₂.card ≤ 2 * m) (DPlus (D_RI q)),
      sqfreeMobiusLam d / (Nat.totient d : ℝ)) = _
  rw [hybridBonf_totient_sum_eq h12 h13 h23 hprime _ (DPlus (D_RI q)),
    sum_powerset_le_eq_gTrunc, ri_main_term_upper_eq gTot (D_RI q) P' hP'_pos]

private lemma bjs_T_sum_even_ub {N z p_star : ℕ} {D_RI ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let P' := largeBlockPrimes N z p_star
    let s := Real.log D_RI / Real.log (z : ℝ)
    sieveV gTot P' * (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) ≤
      sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' := by
  intro P' s
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s +
            ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; lia
    have hev : (2 * k) % 2 = 0 := by lia
    have hDz' : if (2 * k) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
      simp [hev, hDz]
    exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
  have hIcc_eq : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P'.card, φ (2 * k) = ∑ k ∈ Finset.range P'.card, φ (2 * (k + 1)) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hf_sum : ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s ≤ 1 - buchstabf cBuchstab s := by
    have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      hs_ge2 P'.card
    linarith
  have hE_sum :
      ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s ≤
        ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    rw [hIcc_eq (fun j => E_bjs (1 + ε) j s)]
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * (k + 1)) s (by lia) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1))) * Real.exp 2 * h_bjs s := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1)) ≤ C2_bjs c_seq ε :=
            (tauBJS_even_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) (Real.exp_pos 2).le)
            (h_bjs_nonneg s)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have h2 :
      sieveV gTot P' *
          (∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s +
            ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) ≤
        sieveV gTot P' *
          ((1 - buchstabf cBuchstab s) + ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) :=
    mul_le_mul_of_nonneg_left (add_le_add hf_sum hE_sum) hVP'_nn
  linarith

private lemma bjs_T_sum_odd_ub {N z p_star : ℕ} {D_RI ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let P' := largeBlockPrimes N z p_star
    let s := Real.log D_RI / Real.log (z : ℝ)
    sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' ≤
      sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) := by
  intro P' s
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge1 : 1 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1), one_mul]
    exact Real.log_le_log (by positivity) hDz
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hIcc_eq : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P'.card, φ (2 * k - 1) = ∑ k ∈ Finset.range P'.card, φ (2 * k + 1) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s +
            ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s) := by
    rw [hIcc_eq (fun j => T_sum gTot j D_RI P'), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 : 1 ≤ 2 * k + 1 := by lia
    have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
      simp [hDz]
    exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
  have hF_sum : 1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s ≤ buchstabF cBuchstab s :=
    BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs_ge1 P'.card
  have hE_sum :
      ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
        ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * k + 1) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * k + 1) s (by lia) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1)) * Real.exp 2 * h_bjs s := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1) ≤ C1_bjs c_seq ε :=
            (tauBJS_odd_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) (Real.exp_pos 2).le)
            (h_bjs_nonneg s)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have h2 :
      sieveV gTot P' *
          (1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s +
            ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s) ≤
        sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) :=
    mul_le_mul_of_nonneg_left (add_le_add hF_sum hE_sum) hVP'_nn
  linarith

/-- **All-Levels BJS Lower-Sieve Totient Sum Bound** for `bonfPreSievedLowerSieveSpec`:
unconditional on the Buchstab series via `buchstabSeriesPremise_proved`, parametrized by
`AllLevelsMertensCond` on `P' = {p_star ≤ p < z}` and bounded cleanly by the `N`-independent
Bonferroni tail error `bonfTailErr q1_cut p_star m`. -/
theorem bonfPreSievedLower_totient_sum_ge_bjs {N z q1_cut p_star m : ℕ} {D_RI ε : ℝ}
    {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε))
    (hf_nn : 0 ≤ buchstabf cBuchstab (Real.log D_RI / Real.log (z : ℝ)) -
      ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs (Real.log D_RI / Real.log (z : ℝ))) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        ((buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) -
          bonfTailErr q1_cut p_star m *
            (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s)) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) := by
  intro s hD_RI L
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hDz1 : (z : ℝ) ≤ D_RI := by nlinarith
  have hQ₁_nn : 0 ≤ sieveV gTot Q₁ := sieveV_gTot_smallBlock_nonneg hEven
  have hwP₂ : ∀ p ∈ P₂, 0 ≤ gTot p ∧ gTot p < 1 := fun p hp =>
    gTot_mem_Ico_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hV₂_pos : 0 < V2 gTot P₂ := V2_pos fun p hp => (hwP₂ p hp).2
  have hgTrunc_ge : V2 gTot P₂ ≤ gTrunc gTot P₂ (2 * m) :=
    V2_le_gTrunc_of_even (even_two_mul m) hwP₂
  have hgTrunc_nn : 0 ≤ gTrunc gTot P₂ (2 * m) := le_trans hV₂_pos.le hgTrunc_ge
  have helem_nn : 0 ≤ elemSym gTot P₂ (2 * m + 1) :=
    elemSym_nonneg (fun p hp => (hwP₂ p hp).1) (2 * m + 1)
  have helem_le : elemSym gTot P₂ (2 * m + 1) ≤ V2 gTot P₂ * bonfTailErr q1_cut p_star m := by
    have hdiv := elemSym_div_V2_bonfBlock_le_bonfTailErr (N := N) (z := z) (q1_cut := q1_cut)
      (p_star := p_star) (m := m) hEven
    have h := (div_le_iff₀ hV₂_pos).mp hdiv
    linarith
  have hVP'_nn : 0 ≤ sieveV gTot P' :=
    sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2
  have hW_minus := bjs_T_sum_even_ub hEven hz2 hDz hε0 hε hc hMertens
  have hW_plus := bjs_T_sum_odd_ub hEven hz2 hDz1 hε0 hε hc hMertens
  have hF_nn : 0 ≤ buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    have hs1 : 1 ≤ s := by
      rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1), one_mul]
      exact Real.log_le_log (by positivity) hDz1
    have hF1 : 1 ≤ buchstabF cBuchstab s := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs1 0
      simpa using hbr
    have hC1_nn : 0 ≤ C1_bjs c_seq ε := tsum_nonneg fun k =>
      tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) _
    have hh_nn : 0 ≤ h_bjs s := h_bjs_nonneg s
    have hE_nn : 0 ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by positivity
    linarith
  have hterm1 :
      V2 gTot P₂ * (sieveV gTot P' *
          (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s)) ≤
        gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') := by
    calc V2 gTot P₂ * (sieveV gTot P' *
            (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s))
        ≤ gTrunc gTot P₂ (2 * m) * (sieveV gTot P' *
            (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s)) :=
          mul_le_mul_of_nonneg_right hgTrunc_ge (mul_nonneg hVP'_nn hf_nn)
      _ ≤ gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') :=
          mul_le_mul_of_nonneg_left hW_minus hgTrunc_nn
  have hterm2 :
      elemSym gTot P₂ (2 * m + 1) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P') ≤
        (V2 gTot P₂ * bonfTailErr q1_cut p_star m) *
          (sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s)) := by
    calc elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P')
        ≤ elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s)) :=
          mul_le_mul_of_nonneg_left hW_plus helem_nn
      _ ≤ (V2 gTot P₂ * bonfTailErr q1_cut p_star m) *
            (sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s)) :=
          mul_le_mul_of_nonneg_right helem_le (mul_nonneg hVP'_nn hF_nn)
  rw [bonfPreSievedLower_totient_sum_eq N z q1_cut p_star m hq1 D_RI hD_RI,
    VN_eq_threeBlock_prod hq1]
  have hdiff :
      V2 gTot P₂ * sieveV gTot P' *
          ((buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) -
            bonfTailErr q1_cut p_star m *
              (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s)) ≤
        gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') -
          elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P') := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hQ₁_nn
  linarith

/-- Specialization of `bonfPreSievedLower_totient_sum_ge_bjs` to `constDecaySeq`. -/
theorem bonfPreSievedLower_totient_sum_ge_bjs_const {N z q1_cut p_star m : ℕ} {D_RI ε : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε))
    (hf_nn : 0 ≤ buchstabf cBuchstab (Real.log D_RI / Real.log (z : ℝ)) -
      ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (Real.log D_RI / Real.log (z : ℝ))) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        ((buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) -
          bonfTailErr q1_cut p_star m *
            (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s)) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) :=
  bonfPreSievedLower_totient_sum_ge_bjs hEven hz2 hq1 hDz hε0 hε validDecaySeq_const hMertens hf_nn

/-- **All-Levels BJS Upper-Sieve Shifted Totient Sum Bound** for
`bonfPreSievedUpperSubSieveFamily`: unconditional on the Buchstab series via
`buchstabSeriesPremise_proved`, with multiplicative Bonferroni factor
`(1 + bonfTailErr q1_cut p_star m)`. -/
theorem bonfPreSievedUpper_totient_sum_le_bjs {N z y q1_cut p_star m : ℕ}
    {D_RI : ℕ → ℝ} {ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          ((1 + bonfTailErr q1_cut p_star m) *
            (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)) := by
  intro hD_RI U q hq s_q
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hQ₁_nn : 0 ≤ sieveV gTot Q₁ := sieveV_gTot_smallBlock_nonneg hEven
  have hwP₂ : ∀ p ∈ P₂, 0 ≤ gTot p ∧ gTot p < 1 := fun p hp =>
    gTot_mem_Ico_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hV₂_pos : 0 < V2 gTot P₂ := V2_pos fun p hp => (hwP₂ p hp).2
  have hgTrunc_nn : 0 ≤ gTrunc gTot P₂ (2 * m) :=
    le_trans hV₂_pos.le (V2_le_gTrunc_of_even (even_two_mul m) hwP₂)
  have hgTrunc_le : gTrunc gTot P₂ (2 * m) ≤ V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m) := by
    have hR := RTrunc_bonfBlock_le_one_add_bonfTailErr (N := N) (z := z) (q1_cut := q1_cut)
      (p_star := p_star) (m := m) hEven
    have h := (div_le_iff₀ hV₂_pos).mp hR
    linarith
  have hVP'_nn : 0 ≤ sieveV gTot P' :=
    sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2
  have hW_plus := bjs_T_sum_odd_ub hEven hz2 (hDz q hq) hε0 hε hc hMertens
  have hF_nn : 0 ≤ buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q := by
    have hs1 : 1 ≤ s_q := by
      rw [show s_q = Real.log (D_RI q) / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1),
        one_mul]
      exact Real.log_le_log (by positivity) (hDz q hq)
    have hF1 : 1 ≤ buchstabF cBuchstab s_q := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs1 0
      simpa using hbr
    have hC1_nn : 0 ≤ C1_bjs c_seq ε := tsum_nonneg fun k =>
      tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) _
    have hh_nn : 0 ≤ h_bjs s_q := h_bjs_nonneg s_q
    have hE_nn : 0 ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q := by positivity
    linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
    linarith
  rw [bonfPreSievedUpper_totient_sum_eq N z y q1_cut p_star m hq1 D_RI hD_RI hq,
    VN_eq_threeBlock_prod hq1]
  have hcore :
      gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P') ≤
        (V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
          (sieveV gTot P' *
            (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)) := by
    calc gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P')
        ≤ gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)) :=
          mul_le_mul_of_nonneg_left hW_plus hgTrunc_nn
      _ ≤ (V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)) :=
          mul_le_mul_of_nonneg_right hgTrunc_le (mul_nonneg hVP'_nn hF_nn)
  have h1 := mul_le_mul_of_nonneg_left hcore hQ₁_nn
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hq_sub_pos).le
  calc (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P'))
      = (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ * (gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P'))) := by ring
    _ ≤ (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ *
          ((V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)))) := h2
    _ = (sieveV gTot Q₁ * V2 gTot P₂ * sieveV gTot P' / ((q : ℝ) - 1)) *
          ((1 + bonfTailErr q1_cut p_star m) *
            (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q)) := by ring

/-- Specialization of `bonfPreSievedUpper_totient_sum_le_bjs` to `constDecaySeq`. -/
theorem bonfPreSievedUpper_totient_sum_le_bjs_const {N z y q1_cut p_star m : ℕ}
    {D_RI : ℕ → ℝ} {ε : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          ((1 + bonfTailErr q1_cut p_star m) *
            (buchstabF cBuchstab s_q + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s_q)) :=
  bonfPreSievedUpper_totient_sum_le_bjs hEven hz2 hq1 hDz hε0 hε validDecaySeq_const hMertens

/-- **Additive-Error Bridge for `BuchstabQuadrature1p2.combined_L_sub_half_U_lower`**:
for `D_RI q = D_U / q`, converts the multiplicative `(1 + bonfTailErr)` upper bound into
`(VN N z / (q - 1)) * (buchstabF cBuchstab ((log D_U - log q) / log z) + err_U)` ready to plug
directly into `combined_L_sub_half_U_lower` and `stieltjes_*_ub`. -/
theorem bonfPreSievedUpper_totient_sum_le_bjs_additive {N z y q1_cut p_star m : ℕ}
    {D_U ε err_U F_max : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star) (hDU_pos : 0 < D_U)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_U / (q : ℝ))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε))
    (hF_max : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤ F_max)
    (herr : bonfTailErr q1_cut p_star m * F_max +
      (1 + bonfTailErr q1_cut p_star m) * (ε * C1_bjs c_seq ε) ≤ err_U) :
    let D_RI : ℕ → ℝ := fun q => D_U / (q : ℝ)
    let hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U) := by
  intro D_RI hD_RI U q hq
  have hbase := bonfPreSievedUpper_totient_sum_le_bjs (m := m) (D_RI := D_RI)
    hEven hz2 hq1 hDz hε0 hε hc hMertens q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
  have hlog_eq : Real.log (D_RI q) / Real.log (z : ℝ) =
      (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ) := by
    dsimp [D_RI]
    rw [Real.log_div hDU_pos.ne' hq_pos.ne']
  rw [hlog_eq] at hbase
  have hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z := by
    rw [← sieveV_gTot_sievePrimes_eq_VN]
    exact sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven hp).2
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
    linarith
  have hh_le_one : Real.exp 2 * h_bjs ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤ 1 := by
    set sq := (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)
    have hle_exp : h_bjs sq ≤ Real.exp (-2) := by
      by_cases h2 : sq ≤ 2
      · rw [h_bjs_of_le_two h2]
      · push Not at h2
        by_cases h3 : sq ≤ 3
        · rw [h_bjs_of_two_to_three h2.le h3]
          exact Real.exp_le_exp.mpr (by linarith)
        · push Not at h3
          rw [h_bjs_of_three_le h3.le]
          have h3s : 3 / sq ≤ 1 := (div_le_one (by linarith)).mpr h3.le
          have hex : Real.exp (-sq) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          calc (3 / sq) * Real.exp (-sq) ≤ 1 * Real.exp (-2) :=
                mul_le_mul h3s hex (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-2) := one_mul _
    calc Real.exp 2 * h_bjs sq ≤ Real.exp 2 * Real.exp (-2) :=
          mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos 2).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hC1_nn : 0 ≤ C1_bjs c_seq ε := tsum_nonneg fun k =>
    tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) _
  have hb_nn : 0 ≤ bonfTailErr q1_cut p_star m := bonfTailErr_nonneg q1_cut p_star m
  have hbjs_le : ε * C1_bjs c_seq ε * Real.exp 2 *
      h_bjs ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤ ε * C1_bjs c_seq ε := by
    have h1 : (ε * C1_bjs c_seq ε) *
        (Real.exp 2 * h_bjs ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ))) ≤
        (ε * C1_bjs c_seq ε) * 1 :=
      mul_le_mul_of_nonneg_left hh_le_one (mul_nonneg hε0.le hC1_nn)
    linarith
  have hfactor_le :
      (1 + bonfTailErr q1_cut p_star m) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) +
            ε * C1_bjs c_seq ε * Real.exp 2 *
              h_bjs ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ))) ≤
        buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U := by
    have h1 : bonfTailErr q1_cut p_star m *
        buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤
        bonfTailErr q1_cut p_star m * F_max :=
      mul_le_mul_of_nonneg_left (hF_max q hq) hb_nn
    have h2 : (1 + bonfTailErr q1_cut p_star m) *
        (ε * C1_bjs c_seq ε * Real.exp 2 *
          h_bjs ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ))) ≤
        (1 + bonfTailErr q1_cut p_star m) * (ε * C1_bjs c_seq ε) :=
      mul_le_mul_of_nonneg_left hbjs_le (by linarith)
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left hfactor_le (div_nonneg hVN_nn hq_sub_pos.le))

/-- **Finite-Terminating Per-Level Lower-Sieve Totient Sum Bound** for
`bonfPreSievedLowerSieveSpec` (mirrors `finite_buchstab_lower_bound`, accepting arbitrary
`K_seq ≥ 1` without requiring `ε ≤ 1 / 74`). -/
theorem bonfPreSievedLower_totient_sum_ge_finite {N z q1_cut p_star m : ℕ} {D_RI : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (K_even K_odd : ℕ)
    (hTerm_even : ∀ k, K_even < k → T_sum gTot (2 * k) D_RI (largeBlockPrimes N z p_star) = 0)
    (hTerm_odd : ∀ k, K_odd ≤ k → T_sum gTot (2 * k + 1) D_RI (largeBlockPrimes N z p_star) = 0)
    (K_seq u_seq : ℕ → ℝ)
    (hK_even : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ K_seq (2 * k))
    (hu_even : ∀ k ∈ Finset.Icc 1 K_even,
      1 ≤ u_seq (2 * k) ∧ u_seq (2 * k) ≤ u_bjs (2 * k) D_RI (z : ℝ))
    (hCond_even : ∀ k ∈ Finset.Icc 1 K_even,
      AllLevelsMertensCondFrom gTot (largeBlockPrimes N z p_star)
        (u_seq (2 * k)) (K_seq (2 * k)))
    (hK_odd : ∀ k ∈ Finset.range K_odd, 1 ≤ K_seq (2 * k + 1))
    (hu_odd : ∀ k ∈ Finset.range K_odd,
      1 ≤ u_seq (2 * k + 1) ∧ u_seq (2 * k + 1) ≤ u_bjs (2 * k + 1) D_RI (z : ℝ))
    (hCond_odd : ∀ k ∈ Finset.range K_odd,
      AllLevelsMertensCondFrom gTot (largeBlockPrimes N z p_star)
        (u_seq (2 * k + 1)) (K_seq (2 * k + 1)))
    (hf_nn : 0 ≤ buchstabf cBuchstab (Real.log D_RI / Real.log (z : ℝ)) -
      ∑ k ∈ Finset.Icc 1 K_even,
        E_bjs (K_seq (2 * k)) (2 * k) (Real.log D_RI / Real.log (z : ℝ))) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := bonfPreSievedLowerSieveSpec N z q1_cut p_star m hq1 D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        ((buchstabf cBuchstab s -
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) -
          bonfTailErr q1_cut p_star m *
            (buchstabF cBuchstab s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s)) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) := by
  intro s hD_RI L
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hDz1 : (z : ℝ) ≤ D_RI := by nlinarith
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hQ₁_nn : 0 ≤ sieveV gTot Q₁ := sieveV_gTot_smallBlock_nonneg hEven
  have hwP₂ : ∀ p ∈ P₂, 0 ≤ gTot p ∧ gTot p < 1 := fun p hp =>
    gTot_mem_Ico_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hV₂_pos : 0 < V2 gTot P₂ := V2_pos fun p hp => (hwP₂ p hp).2
  have hgTrunc_ge : V2 gTot P₂ ≤ gTrunc gTot P₂ (2 * m) :=
    V2_le_gTrunc_of_even (even_two_mul m) hwP₂
  have hgTrunc_nn : 0 ≤ gTrunc gTot P₂ (2 * m) := le_trans hV₂_pos.le hgTrunc_ge
  have helem_nn : 0 ≤ elemSym gTot P₂ (2 * m + 1) :=
    elemSym_nonneg (fun p hp => (hwP₂ p hp).1) (2 * m + 1)
  have helem_le : elemSym gTot P₂ (2 * m + 1) ≤ V2 gTot P₂ * bonfTailErr q1_cut p_star m := by
    have hdiv := elemSym_div_V2_bonfBlock_le_bonfTailErr (N := N) (z := z) (q1_cut := q1_cut)
      (p_star := p_star) (m := m) hEven
    have h := (div_le_iff₀ hV₂_pos).mp hdiv
    linarith
  have hT_even_split :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' =
        ∑ k ∈ Finset.Icc 1 K_even, T_sum gTot (2 * k) D_RI P' := by
    rcases le_or_gt K_even P'.card with hKP | hPK
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hKP)]
      intro k hk hnk; rw [Finset.mem_Icc] at hk hnk; exact hTerm_even k (by lia)
    · rw [Finset.sum_subset (Finset.Icc_subset_Icc_right hPK.le)]
      intro k hk hnk; rw [Finset.mem_Icc] at hk hnk; exact T_sum_eq_zero_of_card_lt (by lia)
  have hW_minus :
      sieveV gTot P' * (buchstabf cBuchstab s -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) ≤
        sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' := by
    rw [hT_even_split]
    have hT_ub :
        ∑ k ∈ Finset.Icc 1 K_even, T_sum gTot (2 * k) D_RI P' ≤
          sieveV gTot P' *
            (∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s +
              ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; lia
      have hev : (2 * k) % 2 = 0 := by lia
      have hDz' : if (2 * k) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
        simp [hev, hDz]
      exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk1 hz1 hDz' hP' hg
        (hK_even k hk) (hu_even k hk).1 (hu_even k hk).2 (hCond_even k hk)
    have hf_br := BuchstabSwitching.External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      hs_ge2 K_even
    have h2 :
        sieveV gTot P' *
            (buchstabf cBuchstab s - ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) ≤
          sieveV gTot P' *
            ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s) -
              ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) :=
      mul_le_mul_of_nonneg_left (by linarith) hVP'_nn
    linarith
  have hIcc_odd :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' =
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) D_RI P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_odd_split :
      ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) D_RI P' =
        ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) D_RI P' := by
    rcases le_or_gt K_odd P'.card with hKP | hPK
    · rw [← Finset.sum_subset (Finset.range_mono hKP)]
      intro k hk hnk; rw [Finset.mem_range] at hk hnk; exact hTerm_odd k (by lia)
    · rw [Finset.sum_subset (Finset.range_mono hPK.le)]
      intro k hk hnk; rw [Finset.mem_range] at hk hnk; exact T_sum_eq_zero_of_card_lt (by lia)
  have hW_plus :
      sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' ≤
        sieveV gTot P' * (buchstabF cBuchstab s +
          ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s) := by
    rw [hIcc_odd, hT_odd_split]
    have hT_ub :
        ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) D_RI P' ≤
          sieveV gTot P' *
            (∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ 2 * k + 1 := by lia
      have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
        simp [hDz1]
      exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk1 hz1 hDz' hP' hg
        (hK_odd k hk) (hu_odd k hk).1 (hu_odd k hk).2 (hCond_odd k hk)
    have hF_br := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      hs_ge1 K_odd
    have h2 :
        sieveV gTot P' *
            (1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s) ≤
          sieveV gTot P' *
            (buchstabF cBuchstab s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s) :=
      mul_le_mul_of_nonneg_left (add_le_add hF_br le_rfl) hVP'_nn
    linarith
  have hF_nn : 0 ≤ buchstabF cBuchstab s +
      ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s := by
    have hF1 : 1 ≤ buchstabF cBuchstab s := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs_ge1 0
      simpa using hbr
    have hE_nn : 0 ≤ ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s :=
      Finset.sum_nonneg fun k hk => E_bjs_nonneg (hK_odd k hk) (2 * k + 1) s
    linarith
  have hterm1 :
      V2 gTot P₂ * (sieveV gTot P' * (buchstabf cBuchstab s -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s)) ≤
        gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') := by
    calc V2 gTot P₂ * (sieveV gTot P' * (buchstabf cBuchstab s -
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s))
        ≤ gTrunc gTot P₂ (2 * m) * (sieveV gTot P' * (buchstabf cBuchstab s -
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s)) :=
          mul_le_mul_of_nonneg_right hgTrunc_ge (mul_nonneg hVP'_nn hf_nn)
      _ ≤ gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') :=
          mul_le_mul_of_nonneg_left hW_minus hgTrunc_nn
  have hterm2 :
      elemSym gTot P₂ (2 * m + 1) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P') ≤
        (V2 gTot P₂ * bonfTailErr q1_cut p_star m) *
          (sieveV gTot P' * (buchstabF cBuchstab s +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s)) := by
    calc elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P')
        ≤ elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' * (buchstabF cBuchstab s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s)) :=
          mul_le_mul_of_nonneg_left hW_plus helem_nn
      _ ≤ (V2 gTot P₂ * bonfTailErr q1_cut p_star m) *
            (sieveV gTot P' * (buchstabF cBuchstab s +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s)) :=
          mul_le_mul_of_nonneg_right helem_le (mul_nonneg hVP'_nn hF_nn)
  rw [bonfPreSievedLower_totient_sum_eq N z q1_cut p_star m hq1 D_RI hD_RI,
    VN_eq_threeBlock_prod hq1]
  have hdiff :
      V2 gTot P₂ * sieveV gTot P' *
          ((buchstabf cBuchstab s -
              ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) -
            bonfTailErr q1_cut p_star m *
              (buchstabF cBuchstab s +
                ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s)) ≤
        gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') -
          elemSym gTot P₂ (2 * m + 1) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P') := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hQ₁_nn
  linarith

/-- **Finite-Terminating Per-Level Upper-Sieve Shifted Totient Sum Bound** for
`bonfPreSievedUpperSubSieveFamily` (mirrors `finite_buchstab_upper_bound`, accepting arbitrary
`K_seq ≥ 1` without requiring `ε ≤ 1 / 74`). -/
theorem bonfPreSievedUpper_totient_sum_le_finite {N z y q1_cut p_star m : ℕ} {D_RI : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hq1 : q1_cut ≤ p_star)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    {q : ℕ} (hq : q ∈ BuchstabSwitchingK2.midPrimes N z y)
    (K_odd : ℕ)
    (hTerm : ∀ k, K_odd ≤ k → T_sum gTot (2 * k + 1) (D_RI q) (largeBlockPrimes N z p_star) = 0)
    (K_seq u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ K_seq (2 * k + 1))
    (hu_seq : ∀ k ∈ Finset.range K_odd,
      1 ≤ u_seq (2 * k + 1) ∧ u_seq (2 * k + 1) ≤ u_bjs (2 * k + 1) (D_RI q) (z : ℝ))
    (hCond : ∀ k ∈ Finset.range K_odd,
      AllLevelsMertensCondFrom gTot (largeBlockPrimes N z p_star)
        (u_seq (2 * k + 1)) (K_seq (2 * k + 1))) :
    let hD_RI : ∀ r ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI r := fun r hr =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz r hr)
    let U := bonfPreSievedUpperSubSieveFamily N z y q1_cut p_star m hq1 D_RI hD_RI
    let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
    (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
      (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
        ((1 + bonfTailErr q1_cut p_star m) *
          (buchstabF cBuchstab s_q +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)) := by
  intro hD_RI U s_q
  set Q₁ := exactBlockPrimes N z q1_cut
  set P₂ := bonfBlockPrimes N z q1_cut p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge1 : 1 ≤ s_q := by
    rw [show s_q = Real.log (D_RI q) / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1),
      one_mul]
    exact Real.log_le_log (by positivity) (hDz q hq)
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hQ₁_nn : 0 ≤ sieveV gTot Q₁ := sieveV_gTot_smallBlock_nonneg hEven
  have hwP₂ : ∀ p ∈ P₂, 0 ≤ gTot p ∧ gTot p < 1 := fun p hp =>
    gTot_mem_Ico_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hV₂_pos : 0 < V2 gTot P₂ := V2_pos fun p hp => (hwP₂ p hp).2
  have hgTrunc_nn : 0 ≤ gTrunc gTot P₂ (2 * m) :=
    le_trans hV₂_pos.le (V2_le_gTrunc_of_even (even_two_mul m) hwP₂)
  have hgTrunc_le : gTrunc gTot P₂ (2 * m) ≤ V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m) := by
    have hR := RTrunc_bonfBlock_le_one_add_bonfTailErr (N := N) (z := z) (q1_cut := q1_cut)
      (p_star := p_star) (m := m) hEven
    have h := (div_le_iff₀ hV₂_pos).mp hR
    linarith
  have hIcc_eq :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P' =
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) (D_RI q) P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_split :
      ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) (D_RI q) P' =
        ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P' := by
    rcases le_or_gt K_odd P'.card with hKP | hPK
    · rw [← Finset.sum_subset (Finset.range_mono hKP)]
      intro k hk hnk; rw [Finset.mem_range] at hk hnk; exact hTerm k (by lia)
    · rw [Finset.sum_subset (Finset.range_mono hPK.le)]
      intro k hk hnk; rw [Finset.mem_range] at hk hnk; exact T_sum_eq_zero_of_card_lt (by lia)
  have hW_plus :
      sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P' ≤
        sieveV gTot P' * (buchstabF cBuchstab s_q +
          ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by
    rw [hIcc_eq, hT_split]
    have hT_ub :
        ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P' ≤
          sieveV gTot P' *
            (∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ 2 * k + 1 := by lia
      have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI q else (z : ℝ) ≤ D_RI q := by
        simp [hDz q hq]
      exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk1 hz1 hDz' hP' hg
        (hK_seq k hk) (hu_seq k hk).1 (hu_seq k hk).2 (hCond k hk)
    have hF_br := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      hs_ge1 K_odd
    have h2 :
        sieveV gTot P' *
            (1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) ≤
          sieveV gTot P' *
            (buchstabF cBuchstab s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) :=
      mul_le_mul_of_nonneg_left (add_le_add hF_br le_rfl) hVP'_nn
    linarith
  have hF_nn : 0 ≤ buchstabF cBuchstab s_q +
      ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q := by
    have hF1 : 1 ≤ buchstabF cBuchstab s_q := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs_ge1 0
      simpa using hbr
    have hE_nn : 0 ≤ ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q :=
      Finset.sum_nonneg fun k hk => E_bjs_nonneg (hK_seq k hk) (2 * k + 1) s_q
    linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
    linarith
  rw [bonfPreSievedUpper_totient_sum_eq N z y q1_cut p_star m hq1 D_RI hD_RI hq,
    VN_eq_threeBlock_prod hq1]
  have hcore :
      gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P') ≤
        (V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
          (sieveV gTot P' *
            (buchstabF cBuchstab s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)) := by
    calc gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P')
        ≤ gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q +
                ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)) :=
          mul_le_mul_of_nonneg_left hW_plus hgTrunc_nn
      _ ≤ (V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q +
                ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)) :=
          mul_le_mul_of_nonneg_right hgTrunc_le (mul_nonneg hVP'_nn hF_nn)
  have h1 := mul_le_mul_of_nonneg_left hcore hQ₁_nn
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hq_sub_pos).le
  calc (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P'))
      = (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ * (gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P'))) := by ring
    _ ≤ (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q₁ *
          ((V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s_q +
                ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)))) := h2
    _ = (sieveV gTot Q₁ * V2 gTot P₂ * sieveV gTot P' / ((q : ℝ) - 1)) *
          ((1 + bonfTailErr q1_cut p_star m) *
            (buchstabF cBuchstab s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q)) := by ring

end BonfTotientMainTermBounds

section CertifiedBonfCalibrations

private lemma prime_mod_ne_zero_of_ne {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    (p == q || p % q != 0) = true := by
  by_cases heq : p = q
  · simp [heq]
  · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    right
    intro hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · lia
    · exact heq hself.symm

private lemma isOddPrimeCand_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    isOddPrimeCand p = true := by
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hmod2 : p % 2 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · lia
    · exact hp2 h2.symm
  unfold isOddPrimeCand
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp3, hmod2⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 3) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 5) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 7) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 11) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 13) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 17) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 19) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 23) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 29) (by lia)⟩,
    by simpa using prime_mod_ne_zero_of_ne hp (q := 31) (by lia)⟩

private lemma sumInvPredNatAux_eq (D : ℕ) :
    ∀ n a acc : ℕ,
      sumInvPredNatAux D a n acc =
        acc + ∑ p ∈ Finset.Ico a (a + n),
          if isOddPrimeCand p then (D + (p - 2)) / (p - 1) else 0
  | 0, a, acc => by simp [sumInvPredNatAux]
  | n + 1, a, acc => by
    rw [sumInvPredNatAux, sumInvPredNatAux_eq D n (a + 1)]
    have hIco : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hnot : a ∉ Finset.Ico (a + 1) (a + 1 + n) := by simp
    rw [hIco, Finset.sum_insert hnot]
    ring

private lemma sumInvPredSqNatAux_eq (D : ℕ) :
    ∀ n a acc : ℕ,
      sumInvPredSqNatAux D a n acc =
        acc + ∑ p ∈ Finset.Ico a (a + n),
          if isOddPrimeCand p then (D + ((p - 1) ^ 2 - 1)) / ((p - 1) ^ 2) else 0
  | 0, a, acc => by simp [sumInvPredSqNatAux]
  | n + 1, a, acc => by
    rw [sumInvPredSqNatAux, sumInvPredSqNatAux_eq D n (a + 1)]
    have hIco : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hnot : a ∉ Finset.Ico (a + 1) (a + 1 + n) := by simp
    rw [hIco, Finset.sum_insert hnot]
    ring

private lemma one_div_le_nat_ceil_div {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ≤ (((D + (m - 1)) / m : ℕ) : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_div_iff₀ hm' hD', one_mul]
  have hnat : D ≤ (D + (m - 1)) / m * m := by
    have hrem : (D + (m - 1)) % m ≤ m - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hm)
    have hdm := Nat.div_add_mod (D + (m - 1)) m
    lia
  exact_mod_cast hnat

private lemma sum_gTot_le_natAux {D q1_cut p_star : ℕ} (hD : 0 < D) (hq1 : q1_cut ≤ p_star) :
    ∑ p ∈ oddPrimesIn q1_cut p_star, gTot p ≤
      (sumInvPredNatAux D q1_cut (p_star - q1_cut) 0 : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsum_eq := sumInvPredNatAux_eq D (p_star - q1_cut) q1_cut 0
  rw [zero_add, show q1_cut + (p_star - q1_cut) = p_star by lia] at hsum_eq
  rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
  have hsub : oddPrimesIn q1_cut p_star ⊆ Finset.Ico q1_cut p_star := Finset.filter_subset _ _
  calc ∑ p ∈ oddPrimesIn q1_cut p_star, gTot p
      ≤ ∑ p ∈ oddPrimesIn q1_cut p_star,
          ((if isOddPrimeCand p then (D + (p - 2)) / (p - 1) else 0 : ℕ) : ℝ) / (D : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hmem := (Finset.mem_filter.mp hp).2
        have hcand := isOddPrimeCand_of_prime_ne_two hmem.1 hmem.2
        have hp3 : 3 ≤ p := by have := hmem.1.two_le; lia
        simp only [hcand, ↓reduceIte]
        have hbd := one_div_le_nat_ceil_div hD (m := p - 1) (by lia)
        have hsub2 : p - 1 - 1 = p - 2 := by lia
        rw [hsub2] at hbd
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by lia), Nat.cast_one]
        simpa [gTot, hcast] using hbd
    _ ≤ ∑ p ∈ Finset.Ico q1_cut p_star,
          ((if isOddPrimeCand p then (D + (p - 2)) / (p - 1) else 0 : ℕ) : ℝ) / (D : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma sum_gTot_sq_le_natAux {D q1_cut p_star : ℕ} (hD : 0 < D) (hq1 : q1_cut ≤ p_star) :
    ∑ p ∈ oddPrimesIn q1_cut p_star, (gTot p) ^ 2 ≤
      (sumInvPredSqNatAux D q1_cut (p_star - q1_cut) 0 : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsum_eq := sumInvPredSqNatAux_eq D (p_star - q1_cut) q1_cut 0
  rw [zero_add, show q1_cut + (p_star - q1_cut) = p_star by lia] at hsum_eq
  rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
  have hsub : oddPrimesIn q1_cut p_star ⊆ Finset.Ico q1_cut p_star := Finset.filter_subset _ _
  calc ∑ p ∈ oddPrimesIn q1_cut p_star, (gTot p) ^ 2
      ≤ ∑ p ∈ oddPrimesIn q1_cut p_star,
          ((if isOddPrimeCand p then (D + ((p - 1) ^ 2 - 1)) / ((p - 1) ^ 2) else 0 : ℕ) : ℝ) /
            (D : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hmem := (Finset.mem_filter.mp hp).2
        have hcand := isOddPrimeCand_of_prime_ne_two hmem.1 hmem.2
        have hp3 : 3 ≤ p := by have := hmem.1.two_le; lia
        simp only [hcand, ↓reduceIte]
        have hpos : 0 < (p - 1) ^ 2 := pow_pos (by lia) 2
        have hbd := one_div_le_nat_ceil_div hD (m := (p - 1) ^ 2) hpos
        have hcast : (((p - 1) ^ 2 : ℕ) : ℝ) = ((p : ℝ) - 1) ^ 2 := by
          rw [Nat.cast_pow, Nat.cast_sub (by lia), Nat.cast_one]
        simpa [gTot, one_div, inv_pow, hcast] using hbd
    _ ≤ ∑ p ∈ Finset.Ico q1_cut p_star,
          ((if isOddPrimeCand p then (D + ((p - 1) ^ 2 - 1)) / ((p - 1) ^ 2) else 0 : ℕ) : ℝ) /
            (D : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Certified kernel bound `bonfTailErr 17 251 2 ≤ 192 / 100000` (exact `1.905e-3`),
with pre-sieve divisor caps `bonfDivisorCap 17 251 4 < 10^14` and
`bonfDivisorCap 17 251 5 < 1.5 * 10^16`. -/
theorem bonfTailErr_17_251_2_le : bonfTailErr 17 251 2 ≤ 192 / 100000 := by
  have hS : ∑ p ∈ oddPrimesIn 17 251, gTot p ≤ (6525 / 10000 : ℝ) := by
    have h1 := sum_gTot_le_natAux (D := 100000) (q1_cut := 17) (p_star := 251) (by lia) (by lia)
    have h2 : (sumInvPredNatAux 100000 17 234 0 : ℝ) ≤ (65250 : ℝ) := by
      exact_mod_cast sumInvPredNat_17_251
    have h3 : (sumInvPredNatAux 100000 17 234 0 : ℝ) / (100000 : ℝ) ≤ 6525 / 10000 := by linarith
    exact h1.trans h3
  have hS2 : ∑ p ∈ oddPrimesIn 17 251, (gTot p) ^ 2 ≤ (175 / 10000 : ℝ) := by
    have h1 := sum_gTot_sq_le_natAux (D := 100000) (q1_cut := 17) (p_star := 251) (by lia) (by lia)
    have h2 : (sumInvPredSqNatAux 100000 17 234 0 : ℝ) ≤ (1750 : ℝ) := by
      exact_mod_cast sumInvPredSqNat_17_251
    have h3 : (sumInvPredSqNatAux 100000 17 234 0 : ℝ) / (100000 : ℝ) ≤ 175 / 10000 := by linarith
    exact h1.trans h3
  have hbase := bonfTailErr_le_of_sum_le (q1_cut := 17) (p_star := 251) (m := 2)
    (by lia) (by norm_num) hS hS2
  have hexp_arg : (6525 / 10000 : ℝ) + (1 / (2 * (1 - 1 / (((17 : ℕ) : ℝ) - 1)))) * (175 / 10000) =
      (3971 / 6000 : ℝ) := by norm_num
  rw [hexp_arg] at hbase
  have hexp_ub : Real.exp (3971 / 6000 : ℝ) ≤ (194 / 100 : ℝ) := by
    have ht := exp_le_taylor7 (x := (3971 / 6000 : ℝ)) (by norm_num) (by norm_num)
    norm_num at ht
    linarith
  have hfact5 : (Nat.factorial (2 * 2 + 1) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfact5] at hbase
  have hnum : (6525 / 10000 : ℝ) ^ (2 * 2 + 1) * Real.exp (3971 / 6000 : ℝ) ≤
      (6525 / 10000 : ℝ) ^ 5 * (194 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hexp_ub (by positivity)
  have hdiv : (6525 / 10000 : ℝ) ^ (2 * 2 + 1) * Real.exp (3971 / 6000 : ℝ) / 120 ≤
      (6525 / 10000 : ℝ) ^ 5 * (194 / 100 : ℝ) / 120 :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have hfinal : (6525 / 10000 : ℝ) ^ 5 * (194 / 100 : ℝ) / 120 ≤ 192 / 100000 := by norm_num
  exact hbase.trans (hdiv.trans hfinal)

/-- Certified kernel bound `bonfTailErr 11 1009 3 ≤ 86 / 100000` (exact `8.41e-4`),
with pre-sieve divisor caps `bonfDivisorCap 11 1009 6 < 1.11 * 10^20` and
`bonfDivisorCap 11 1009 7 < 1.12 * 10^23`. -/
theorem bonfTailErr_11_1009_3_le : bonfTailErr 11 1009 3 ≤ 86 / 100000 := by
  have hS : ∑ p ∈ oddPrimesIn 11 1009, gTot p ≤ (10553 / 10000 : ℝ) := by
    have h1 := sum_gTot_le_natAux (D := 100000) (q1_cut := 11) (p_star := 1009) (by lia) (by lia)
    have h2 : (sumInvPredNatAux 100000 11 998 0 : ℝ) ≤ (105530 : ℝ) := by
      exact_mod_cast sumInvPredNat_11_1009
    have h3 : (sumInvPredNatAux 100000 11 998 0 : ℝ) / (100000 : ℝ) ≤ 10553 / 10000 := by linarith
    exact h1.trans h3
  have hS2 : ∑ p ∈ oddPrimesIn 11 1009, (gTot p) ^ 2 ≤ (357 / 10000 : ℝ) := by
    have h1 := sum_gTot_sq_le_natAux (D := 100000) (q1_cut := 11) (p_star := 1009) (by lia) (by lia)
    have h2 : (sumInvPredSqNatAux 100000 11 998 0 : ℝ) ≤ (3570 : ℝ) := by
      exact_mod_cast sumInvPredSqNat_11_1009
    have h3 : (sumInvPredSqNatAux 100000 11 998 0 : ℝ) / (100000 : ℝ) ≤ 357 / 10000 := by linarith
    exact h1.trans h3
  have hbase := bonfTailErr_le_of_sum_le (q1_cut := 11) (p_star := 1009) (m := 3)
    (by lia) (by norm_num) hS hS2
  have hexp_arg : (10553 / 10000 : ℝ) + (1 / (2 * (1 - 1 / (((11 : ℕ) : ℝ) - 1)))) * (357 / 10000) =
      (16127 / 15000 : ℝ) := by norm_num
  rw [hexp_arg] at hbase
  have hexp_ub : Real.exp (16127 / 15000 : ℝ) ≤ (294 / 100 : ℝ) := by
    have hsplit : Real.exp (16127 / 15000 : ℝ) =
        Real.exp (16127 / 30000 : ℝ) * Real.exp (16127 / 30000 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht := exp_le_taylor7 (x := (16127 / 30000 : ℝ)) (by norm_num) (by norm_num)
    have ht_le : Real.exp (16127 / 30000 : ℝ) ≤ (1714 / 1000 : ℝ) := by
      norm_num at ht; linarith
    rw [hsplit]
    have hnn := (Real.exp_pos (16127 / 30000 : ℝ)).le
    have hsq := mul_le_mul ht_le ht_le hnn (by norm_num)
    linarith
  have hfact7 : (Nat.factorial (2 * 3 + 1) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfact7] at hbase
  have hnum : (10553 / 10000 : ℝ) ^ (2 * 3 + 1) * Real.exp (16127 / 15000 : ℝ) ≤
      (10553 / 10000 : ℝ) ^ 7 * (294 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hexp_ub (by positivity)
  have hdiv : (10553 / 10000 : ℝ) ^ (2 * 3 + 1) * Real.exp (16127 / 15000 : ℝ) / 5040 ≤
      (10553 / 10000 : ℝ) ^ 7 * (294 / 100 : ℝ) / 5040 :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have hfinal : (10553 / 10000 : ℝ) ^ 7 * (294 / 100 : ℝ) / 5040 ≤ 86 / 100000 := by norm_num
  exact hbase.trans (hdiv.trans hfinal)

theorem bonfDivisorCap_17_251_4 : bonfDivisorCap 17 251 4 = 58652343750000 := by
  unfold bonfDivisorCap; rw [oddPrimorial_17]; norm_num
theorem bonfDivisorCap_17_251_5 : bonfDivisorCap 17 251 5 = 14663085937500000 := by
  unfold bonfDivisorCap; rw [oddPrimorial_17]; norm_num
theorem bonfDivisorCap_11_1009_6 :
    bonfDivisorCap 11 1009 6 = 110141881671871365120 := by
  unfold bonfDivisorCap; rw [oddPrimorial_11]; norm_num
theorem bonfDivisorCap_11_1009_7 :
    bonfDivisorCap 11 1009 7 = 111023016725246336040960 := by
  unfold bonfDivisorCap; rw [oddPrimorial_11]; norm_num
theorem bonfDivisorCap_29_100003_6 :
    bonfDivisorCap 29 100003 6 = 111559821241496457697313585698690971840 := by
  unfold bonfDivisorCap; rw [oddPrimorial_29]; norm_num
theorem bonfDivisorCap_29_100003_7 :
    bonfDivisorCap 29 100003 7 = 11156205243792128762646753197040494565943680 := by
  unfold bonfDivisorCap; rw [oddPrimorial_29]; norm_num

end CertifiedBonfCalibrations

end

end BuchstabSwitchingK2.TailPureGRH
