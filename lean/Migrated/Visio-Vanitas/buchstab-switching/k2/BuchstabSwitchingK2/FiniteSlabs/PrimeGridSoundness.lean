import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.SharedData
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness of Finite Prime Grids & Analytic Chebyshev Enclosures (`PrimeGridSoundness.lean`)

Proves directly from `hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise` (via
`CesaroExplicitFormula`) and `decide`-verified small-prime composite elimination:

1. **Exact Prime-Bin Quantities** for any log-bin `[lo, hi]` and grid cell `[(j-1)/s, j/s]`:
   - `primeCount`, `oddPrimeBinCount` (`π(e^hi) - π(e^lo)`),
   - `oddPrimeBinMass` (`∑ 1 / (p - 1)`), `oddPrimeBinInvMass` (`H(lo, hi) = ∑ 1 / p`),
   - `oddPrimeBinSquareMass` (`∑ 1 / (p * (p - 1))`), `oddPrimeBinInvSqMass` (`∑ 1 / p^2`),
   - `invLogPrimeSum` (`∑ 1 / (p * log p)`), `chebyshevBinTheta` (`∑ log p`),
   - `primePowerMoment` (`∑_{p ≤ x} p^k`), `normalizedPrimePowerMoment` (`∑ p^k / e^{(k+1)t}`),
   - `oddPrimeBinSurvival` (`∏ (1 - 1 / (p - 1))`), `survivalVN` (`V_N(z)`).
2. **Composite-Elimination Sieve (`≤ 13,367` & `13,367^2 > e^19`) & `decide` Exact Small Primes**:
   - 3-line composite-elimination lemma `prime_gt_13367_not_dvd` + exact Eratosthenes equivalence
     up to `13,368^2 > e^19`;
   - Symbolic primality equivalence `isPrimeSmall_iff` for all `n < 16,384` (covering `≤ 13,367`);
   - High-precision (`10^18` rounded once to `SCALE = 10^10`) `decide`-verified small-bin engine
     certifying `SharedDataInternal.sharedGrid1` on bins `1..9` (`p ≤ 8,103 < 13,367`) bit-exactly.
3. **All-Range Chebyshev `ψ(x)` & `ϑ(x)` Bounds from `hGRH`**:
   - Re-exports `|ϑ(x) - x| ≤ 40 * x^(3/4)` on `x ≥ 10^20` and proves the intermediate bound
     `|ϑ(x) - x| ≤ 45 * x^(3/4)` on `x ≥ 10^12` directly from `abs_cesaroPsi1_sub_half_sq_le_of_pos`.
4. **Master Discrete Abel Summation (`Finset.sum_Ico` Telescoping) & Analytic Enclosures**:
   - Outward real & `GridI`/`SciHi` enclosures for prime-bin count, reciprocal mass `H(u, v)`,
     shifted reciprocal mass, inverse-log sums, prime-power moments `∑ p^k`, and survival `V_N(z)`.
5. **`PrimeBinValid`, `PrimeGridValid`, & Consumer Bridges** for `OrdinaryBudget.lean` and
   `SwitchedRemainder.lean`, including `sharedGrid1_small_valid` and `PrimeGridValid.survivalVN_ge_prod`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.SmoothExplicitFormula

/-! ## Section 1: Exact Prime-Bin Definitions & Structural Properties -/

/-- Lower log-endpoint `(j - 1) / stepInv` of grid bin `j`. -/
noncomputable def binLo (stepInv j : ℕ) : ℝ :=
  ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)

/-- Upper log-endpoint `j / stepInv` of grid bin `j`. -/
noncomputable def binHi (stepInv j : ℕ) : ℝ :=
  (j : ℝ) / (stepInv : ℝ)

/-- All primes `p` in the integer half-open interval `(A, B]`. -/
def primesIoc (A B : ℕ) : Finset ℕ :=
  (Finset.Ioc A B).filter Nat.Prime

/-- All odd primes `p > 2` in the integer half-open interval `(A, B]`. -/
def oddPrimesIoc (A B : ℕ) : Finset ℕ :=
  (Finset.Ioc A B).filter (fun p => p.Prime ∧ 2 < p)

/-- All primes `p` with `e^lo < p ≤ e^hi`, i.e., `⌊e^lo⌋ < p ≤ ⌊e^hi⌋`. -/
noncomputable def primesInBin (lo hi : ℝ) : Finset ℕ :=
  primesIoc (Nat.floor (Real.exp lo)) (Nat.floor (Real.exp hi))

/-- All odd primes `p ≥ 3` with `e^lo < p ≤ e^hi`. -/
noncomputable def oddPrimesInBin (lo hi : ℝ) : Finset ℕ :=
  oddPrimesIoc (Nat.floor (Real.exp lo)) (Nat.floor (Real.exp hi))

/-- Prime counting function `π(x) = #{p ≤ x | p.Prime}`. -/
noncomputable def primeCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 (Nat.floor x)).filter Nat.Prime).card

/-- Odd-prime bin count `#{p ∈ oddPrimesInBin lo hi}`. -/
noncomputable def oddPrimeBinCount (lo hi : ℝ) : ℕ :=
  (oddPrimesInBin lo hi).card

/-- Shifted reciprocal prime mass `∑_{p ∈ (e^lo, e^hi], p odd prime} 1 / (p - 1)`. -/
noncomputable def oddPrimeBinMass (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / ((p : ℝ) - 1)

/-- Pure harmonic reciprocal prime mass `H(lo, hi) = ∑_{p ∈ (e^lo, e^hi], p odd prime} 1 / p`. -/
noncomputable def oddPrimeBinInvMass (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / (p : ℝ)

/-- Shifted square reciprocal mass `∑_{p ∈ (e^lo, e^hi], p odd prime} 1 / (p * (p - 1))`. -/
noncomputable def oddPrimeBinSquareMass (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))

/-- Pure square reciprocal mass `∑_{p ∈ (e^lo, e^hi], p odd prime} 1 / p^2`. -/
noncomputable def oddPrimeBinInvSqMass (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / ((p : ℝ) ^ 2)

/-- Inverse-log weighted prime sum `∑_{p ∈ (e^lo, e^hi], p odd prime} 1 / (p * log p)`. -/
noncomputable def invLogPrimeSum (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))

/-- Bin Chebyshev weight `∑_{p ∈ (e^lo, e^hi], p odd prime} log p`. -/
noncomputable def chebyshevBinTheta (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, Real.log (p : ℝ)

/-- Prime-power moment `∑_{p ≤ x, p.Prime} p^k`. -/
noncomputable def primePowerMoment (k : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (p : ℝ) ^ k

/-- Bin prime-power moment `∑_{p ∈ (e^lo, e^hi], p odd prime} p^k`. -/
noncomputable def oddPrimeBinPowerMoment (k : ℕ) (lo hi : ℝ) : ℝ :=
  ∑ p ∈ oddPrimesInBin lo hi, (p : ℝ) ^ k

/-- Normalized prime-power moment `e^{-(k+1)t} * ∑_{p ≤ e^t} p^k`. -/
noncomputable def normalizedPrimePowerMoment (k : ℕ) (t : ℝ) : ℝ :=
  primePowerMoment k (Real.exp t) / Real.exp (((k : ℝ) + 1) * t)

/-- Odd-prime local sieve survival product `∏_{p ∈ (e^lo, e^hi]} (1 - 1 / (p - 1))`. -/
noncomputable def oddPrimeBinSurvival (lo hi : ℝ) : ℝ :=
  ∏ p ∈ oddPrimesInBin lo hi, (1 - (1 : ℝ) / ((p : ℝ) - 1))

/-- Shifted-prime sieve survival product `V_N(z) = ∏_{p ≤ z, p ∤ N} (1 - 1 / (p - 1))`. -/
noncomputable def survivalVN (N : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    (1 - (1 : ℝ) / ((p : ℝ) - 1))

/-- Quadratic-weight zero-sum bound matching `beta_zero_bound` in `verify_42p83_to_661.py`. -/
noncomputable def betaZeroBoundReal (logMod minLog : ℝ) : ℝ :=
  max (3 / 5 : ℝ) ((50 / 193 : ℝ) * logMod - (115 / 386 : ℝ) + (3 / 5 : ℝ) * Real.exp (-minLog / 2))

/-- Primitive quadratic-weight offset bound matching `qPrim1NoExtraHi`/`qPrim2NoExtraHi`. -/
noncomputable def qPrimBaseReal (pPower : ℕ) (lo hi : ℝ) : ℝ :=
  max 0 ((50 / 193 : ℝ) * ((pPower : ℝ) * hi) - (1 / 16 : ℝ) +
    (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo)))

/-! ### Elementary Identities & Comparisons on Prime-Bin Quantities -/

theorem binLo_le_binHi (stepInv j : ℕ) : binLo stepInv j ≤ binHi stepInv j := by
  unfold binLo binHi
  rcases eq_or_ne stepInv 0 with rfl | hs
  · simp
  · have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hsR.le

theorem binLo_nonneg (stepInv j : ℕ) : 0 ≤ binLo stepInv j := by
  unfold binLo; positivity

theorem binHi_nonneg (stepInv j : ℕ) : 0 ≤ binHi stepInv j := by
  unfold binHi; positivity

theorem binLo_succ (stepInv j : ℕ) : binLo stepInv (j + 1) = binHi stepInv j := by
  simp [binLo, binHi]

theorem mem_oddPrimesInBin_iff {lo hi : ℝ} {p : ℕ} :
    p ∈ oddPrimesInBin lo hi ↔
      Real.exp lo < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp hi ∧ p.Prime ∧ 2 < p := by
  unfold oddPrimesInBin oddPrimesIoc
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have h1 : Nat.floor (Real.exp lo) < p ↔ Real.exp lo < (p : ℝ) :=
    Nat.floor_lt (Real.exp_pos lo).le
  have h2 : p ≤ Nat.floor (Real.exp hi) ↔ (p : ℝ) ≤ Real.exp hi :=
    Nat.le_floor_iff (Real.exp_pos hi).le
  rw [h1, h2]
  tauto

theorem mem_primesInBin_iff {lo hi : ℝ} {p : ℕ} :
    p ∈ primesInBin lo hi ↔
      Real.exp lo < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp hi ∧ p.Prime := by
  unfold primesInBin primesIoc
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have h1 : Nat.floor (Real.exp lo) < p ↔ Real.exp lo < (p : ℝ) :=
    Nat.floor_lt (Real.exp_pos lo).le
  have h2 : p ≤ Nat.floor (Real.exp hi) ↔ (p : ℝ) ≤ Real.exp hi :=
    Nat.le_floor_iff (Real.exp_pos hi).le
  rw [h1, h2]
  tauto

theorem oddPrimesInBin_eq_primesInBin_of_ge_one {lo hi : ℝ} (hlo : 1 ≤ lo) :
    oddPrimesInBin lo hi = primesInBin lo hi := by
  ext p
  rw [mem_oddPrimesInBin_iff, mem_primesInBin_iff]
  constructor
  · rintro ⟨h1, h2, hpr, _⟩; exact ⟨h1, h2, hpr⟩
  · rintro ⟨h1, h2, hpr⟩
    have he : (2 : ℝ) < Real.exp lo := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact lt_of_lt_of_le h2e (Real.exp_le_exp.mpr hlo)
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_trans he h1
    exact ⟨h1, h2, hpr, by exact_mod_cast hp2⟩

theorem primeCount_sub_eq_primesInBin_card {lo hi : ℝ} (h : lo ≤ hi) :
    primeCount (Real.exp hi) - primeCount (Real.exp lo) = (primesInBin lo hi).card := by
  unfold primeCount primesInBin primesIoc
  set A := Nat.floor (Real.exp lo)
  set B := Nat.floor (Real.exp hi)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr h)
  have hdisj : Disjoint ((Finset.Icc 1 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion : (Finset.Icc 1 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime =
      (Finset.Icc 1 B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hAB⟩, hp⟩
      · exact ⟨⟨by lia, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ A
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

theorem oddPrimeBinMass_nonneg (lo hi : ℝ) : 0 ≤ oddPrimeBinMass lo hi := by
  unfold oddPrimeBinMass
  refine Finset.sum_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  exact div_nonneg zero_le_one (by linarith)

theorem oddPrimeBinInvMass_nonneg (lo hi : ℝ) : 0 ≤ oddPrimeBinInvMass lo hi := by
  unfold oddPrimeBinInvMass
  exact Finset.sum_nonneg fun p _ => by positivity

theorem oddPrimeBinSquareMass_nonneg (lo hi : ℝ) : 0 ≤ oddPrimeBinSquareMass lo hi := by
  unfold oddPrimeBinSquareMass
  refine Finset.sum_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  exact div_nonneg zero_le_one (by nlinarith)

theorem oddPrimeBinInvMass_le_mass (lo hi : ℝ) :
    oddPrimeBinInvMass lo hi ≤ oddPrimeBinMass lo hi := by
  unfold oddPrimeBinInvMass oddPrimeBinMass
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem oddPrimeBinInvSqMass_le_squareMass (lo hi : ℝ) :
    oddPrimeBinInvSqMass lo hi ≤ oddPrimeBinSquareMass lo hi := by
  unfold oddPrimeBinInvSqMass oddPrimeBinSquareMass
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

theorem oddPrimeBinMass_sub_invMass_eq_squareMass (lo hi : ℝ) :
    oddPrimeBinMass lo hi - oddPrimeBinInvMass lo hi = oddPrimeBinSquareMass lo hi := by
  unfold oddPrimeBinMass oddPrimeBinInvMass oddPrimeBinSquareMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

theorem oddPrimeBinSquareMass_le_mass_mul_exp_neg (lo hi : ℝ) :
    oddPrimeBinSquareMass lo hi ≤ oddPrimeBinMass lo hi * Real.exp (-lo) := by
  unfold oddPrimeBinSquareMass oddPrimeBinMass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rcases mem_oddPrimesInBin_iff.mp hp with ⟨hlo, _, _, hp2⟩
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hinv : (1 : ℝ) / (p : ℝ) ≤ Real.exp (-lo) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos lo) hlo.le
  calc (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      = (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) := by rw [one_div_mul_one_div, mul_comm]
    _ ≤ (1 / ((p : ℝ) - 1)) * Real.exp (-lo) :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg zero_le_one (by linarith))

theorem sum_Ioc_inv_mul_pred_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 / (A : ℝ) - 1 / (B : ℝ) := by
  have hbij : ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      ∑ k ∈ Finset.Ico A B, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_Ioc.mp hn₁).1
      have h2 := (Finset.mem_Ioc.mp hn₂).1
      lia
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro n hn
      have hn1 : 1 < n := lt_of_le_of_lt hA (Finset.mem_Ioc.mp hn).1
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hadd : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by lia)
      rw [hsub, hadd]
      have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      ring
  rw [hbij, Finset.sum_Ico_eq_sum_range]
  have htele : ∑ j ∈ Finset.range (B - A),
      (1 / ((A + j : ℕ) : ℝ) - 1 / ((A + j + 1 : ℕ) : ℝ)) =
      1 / ((A + 0 : ℕ) : ℝ) - 1 / ((A + (B - A) : ℕ) : ℝ) := by
    simpa [Nat.add_assoc] using
      Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / ((A + j : ℕ) : ℝ)) (B - A)
  rw [htele, Nat.add_zero, Nat.add_sub_cancel' hAB]

theorem oddPrimeBinSquareMass_le_inv_floor {lo hi : ℝ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    oddPrimeBinSquareMass lo hi ≤
      1 / (Nat.floor (Real.exp lo) : ℝ) - 1 / (Nat.floor (Real.exp hi) : ℝ) := by
  unfold oddPrimeBinSquareMass oddPrimesInBin oddPrimesIoc
  set A := Nat.floor (Real.exp lo)
  set B := Nat.floor (Real.exp hi)
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Real.exp lo := by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr hlo]
    exact Nat.le_floor (by simpa using h1)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr hle)
  calc ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ 2 < p),
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by have := (Finset.mem_Ioc.mp hn).1; lia)
        exact div_nonneg zero_le_one (by nlinarith)
    _ = 1 / (A : ℝ) - 1 / (B : ℝ) := sum_Ioc_inv_mul_pred_le hA1 hAB

theorem oddPrimesInBin_union {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimesInBin u v ∪ oddPrimesInBin v w = oddPrimesInBin u w ∧
      Disjoint (oddPrimesInBin u v) (oddPrimesInBin v w) := by
  have hdisj : Disjoint (oddPrimesInBin u v) (oddPrimesInBin v w) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_oddPrimesInBin_iff.mp hp1).2.1
    have h2 := (mem_oddPrimesInBin_iff.mp hp2).1
    linarith
  refine ⟨?_, hdisj⟩
  ext p
  simp only [Finset.mem_union, mem_oddPrimesInBin_iff]
  have he1 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have he2 : Real.exp v ≤ Real.exp w := Real.exp_le_exp.mpr hvw
  constructor
  · rintro (⟨h1, h2, hpr, h3⟩ | ⟨h1, h2, hpr, h3⟩)
    · exact ⟨h1, h2.trans he2, hpr, h3⟩
    · exact ⟨lt_of_le_of_lt he1 h1, h2, hpr, h3⟩
  · rintro ⟨h1, h2, hpr, h3⟩
    by_cases hle : (p : ℝ) ≤ Real.exp v
    · exact Or.inl ⟨h1, hle, hpr, h3⟩
    · exact Or.inr ⟨lt_of_not_ge hle, h2, hpr, h3⟩

theorem oddPrimeBinCount_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimeBinCount u v + oddPrimeBinCount v w = oddPrimeBinCount u w := by
  unfold oddPrimeBinCount
  rcases oddPrimesInBin_union huv hvw with ⟨hu, hd⟩
  rw [← hu, Finset.card_union_of_disjoint hd]

theorem oddPrimeBinMass_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimeBinMass u v + oddPrimeBinMass v w = oddPrimeBinMass u w := by
  unfold oddPrimeBinMass
  rcases oddPrimesInBin_union huv hvw with ⟨hu, hd⟩
  rw [← hu, Finset.sum_union hd]

theorem oddPrimeBinInvMass_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimeBinInvMass u v + oddPrimeBinInvMass v w = oddPrimeBinInvMass u w := by
  unfold oddPrimeBinInvMass
  rcases oddPrimesInBin_union huv hvw with ⟨hu, hd⟩
  rw [← hu, Finset.sum_union hd]

theorem oddPrimeBinSquareMass_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimeBinSquareMass u v + oddPrimeBinSquareMass v w = oddPrimeBinSquareMass u w := by
  unfold oddPrimeBinSquareMass
  rcases oddPrimesInBin_union huv hvw with ⟨hu, hd⟩
  rw [← hu, Finset.sum_union hd]

theorem oddPrimeBinSurvival_mul {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    oddPrimeBinSurvival u v * oddPrimeBinSurvival v w = oddPrimeBinSurvival u w := by
  unfold oddPrimeBinSurvival
  rcases oddPrimesInBin_union huv hvw with ⟨hu, hd⟩
  rw [← hu, Finset.prod_union hd]

theorem oddPrimeBinSurvival_pos (lo hi : ℝ) : 0 < oddPrimeBinSurvival lo hi := by
  unfold oddPrimeBinSurvival
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  have hlt : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

theorem survivalVN_pos {N : ℕ} (heven : Even N) (z : ℝ) : 0 < survivalVN N z := by
  unfold survivalVN
  refine Finset.prod_pos fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hnd⟩
  have hp_ne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hpr.two_le
    exact_mod_cast (show 3 ≤ p by lia)
  have hlt : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih hfs fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hps (hfa.trans (hfg a (Finset.mem_insert_self a s)))

private lemma real_prod_le_prod_of_subset_le_one {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  have hsd_le1 : ∏ i ∈ t \ s, f i ≤ 1 := by
    have hsd := real_prod_le_prod (s := t \ s) (f := f) (g := fun _ => (1 : ℝ))
      (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
    simpa using hsd
  exact mul_le_of_le_one_right hs_nn hsd_le1

theorem survivalVN_two_le_of_even {N : ℕ} (heven : Even N) (z : ℝ) :
    survivalVN 2 z ≤ survivalVN N z := by
  unfold survivalVN
  have hsub : (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ N) ⊆
      (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hnd⟩
    exact Finset.mem_filter.mpr ⟨hI, hpr, fun h2 => hnd (h2.trans (even_iff_two_dvd.mp heven))⟩
  refine real_prod_le_prod_of_subset_le_one hsub (fun p hp => ?_) (fun p hp _ => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
    have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
    have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith

theorem survivalVN_two_eq_prod_oddPrimesInBin (z : ℝ) (_hz : 0 ≤ z) :
    survivalVN 2 (Real.exp z) = oddPrimeBinSurvival 0 z := by
  unfold survivalVN oddPrimeBinSurvival oddPrimesInBin oddPrimesIoc
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Real.exp_zero, Nat.floor_one]
  constructor
  · rintro ⟨⟨_, hle⟩, hpr, hnd⟩
    have hp2 : 2 < p := by
      have := hpr.two_le
      have hne : p ≠ 2 := fun h => hnd (by rw [h])
      lia
    exact ⟨⟨by lia, hle⟩, hpr, hp2⟩
  · rintro ⟨⟨_, hle⟩, hpr, hp2⟩
    refine ⟨⟨by lia, hle⟩, hpr, fun hd => ?_⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    lia

theorem prod_oddPrimeBinSurvival_eq_survivalVN_two {stepInv : ℕ} (_hs : 0 < stepInv) (zBin : ℕ) :
    ∏ j ∈ Finset.Icc 1 zBin, oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) =
      survivalVN 2 (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  rw [survivalVN_two_eq_prod_oddPrimesInBin _ (by positivity)]
  induction zBin with
  | zero =>
    simp [oddPrimeBinSurvival, oddPrimesInBin, oddPrimesIoc]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by lia : 1 ≤ k + 1), ih, binLo_succ]
    exact oddPrimeBinSurvival_mul (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _))

theorem oddPrimeBinSurvival_le_exp_neg_mass (lo hi : ℝ) :
    oddPrimeBinSurvival lo hi ≤ Real.exp (-oddPrimeBinMass lo hi) := by
  unfold oddPrimeBinSurvival oddPrimeBinMass
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine real_prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
    have hle : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  · linarith [Real.add_one_le_exp (-(1 / ((p : ℝ) - 1)))]

private lemma exp_neg_div_le_one_sub {x m : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) (hm1 : m < 1) :
    Real.exp (-(x / (1 - m))) ≤ 1 - x := by
  have h1m : 0 < 1 - m := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hstep : 1 / (1 - x) ≤ Real.exp (x / (1 - m)) := by
    have h1 : 1 / (1 - x) = 1 + x / (1 - x) := by field_simp [h1x.ne']; ring
    have h2 : x / (1 - x) ≤ x / (1 - m) := div_le_div_of_nonneg_left hx0 h1m (by linarith)
    have h3 : 1 + x / (1 - m) ≤ Real.exp (x / (1 - m)) := by
      linarith [Real.add_one_le_exp (x / (1 - m))]
    linarith
  rw [Real.exp_neg, ← one_div]
  have hinv := one_div_le_one_div_of_le (div_pos zero_lt_one h1x) hstep
  simpa [one_div_one_div] using hinv

theorem exp_neg_div_le_oddPrimeBinSurvival {lo hi m : ℝ} (hm1 : m < 1)
    (hmax : ∀ p ∈ oddPrimesInBin lo hi, (1 : ℝ) / ((p : ℝ) - 1) ≤ m) :
    Real.exp (-(oddPrimeBinMass lo hi / (1 - m))) ≤ oddPrimeBinSurvival lo hi := by
  unfold oddPrimeBinSurvival oddPrimeBinMass
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine real_prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
  exact exp_neg_div_le_one_sub (div_nonneg zero_le_one (by linarith)) (hmax p hp) hm1

theorem oddPrimeBinSurvival_ge_of_exp_lo {lo hi : ℝ} (hlo : 1 ≤ lo) :
    Real.exp (-(oddPrimeBinMass lo hi / (1 - 1 / (Real.exp lo - 1)))) ≤
      oddPrimeBinSurvival lo hi := by
  have hexp : (2 : ℝ) < Real.exp lo :=
    lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr hlo)
  have hm1 : 1 / (Real.exp lo - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine exp_neg_div_le_oddPrimeBinSurvival hm1 fun p hp => ?_
  have hlt := (mem_oddPrimesInBin_iff.mp hp).1
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem chebyshevBinTheta_eq_sub {lo hi : ℝ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    chebyshevBinTheta lo hi = Chebyshev.theta (Real.exp hi) - Chebyshev.theta (Real.exp lo) := by
  unfold chebyshevBinTheta Chebyshev.theta
  rw [oddPrimesInBin_eq_primesInBin_of_ge_one hlo]
  unfold primesInBin primesIoc
  set A := Nat.floor (Real.exp lo)
  set B := Nat.floor (Real.exp hi)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr hle)
  have hdisj : Disjoint ((Finset.Ioc 0 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion : (Finset.Ioc 0 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime =
      (Finset.Ioc 0 B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hAB⟩, hp⟩
      · exact ⟨⟨by lia, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle' : p ≤ A
      · exact Or.inl ⟨⟨h1, hle'⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

theorem oddPrimeBinCount_le_theta_div {lo hi : ℝ} (hlo : 0 < lo) :
    (oddPrimeBinCount lo hi : ℝ) ≤ chebyshevBinTheta lo hi / lo := by
  unfold oddPrimeBinCount chebyshevBinTheta
  rw [le_div_iff₀ hlo]
  have hsum : (oddPrimesInBin lo hi).card * lo ≤ ∑ p ∈ oddPrimesInBin lo hi, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have h1 := (mem_oddPrimesInBin_iff.mp hp).1
    exact (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos lo) h1)).mpr h1.le
  exact hsum

theorem theta_div_le_oddPrimeBinCount {lo hi : ℝ} (hhi : 0 < hi) :
    chebyshevBinTheta lo hi / hi ≤ (oddPrimeBinCount lo hi : ℝ) := by
  unfold oddPrimeBinCount chebyshevBinTheta
  rw [div_le_iff₀ hhi]
  have hsum : ∑ p ∈ oddPrimesInBin lo hi, Real.log (p : ℝ) ≤ (oddPrimesInBin lo hi).card * hi := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases mem_oddPrimesInBin_iff.mp hp with ⟨h1, h2, _, _⟩
    exact (Real.log_le_iff_le_exp (lt_trans (Real.exp_pos lo) h1)).mpr h2
  exact hsum

/-! ## Section 2: Composite-Elimination Sieve (`≤ 13,367`) & `decide`-Verified Exact Small Primes -/

/-- 3-line composite-elimination lemma: no smaller prime divides a larger prime. -/
theorem not_dvd_of_prime_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) : ¬ q ∣ p := by
  intro hdvd
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
  · exact hq.ne_one rfl
  · exact lt_irrefl _ hlt

/-- Composite-elimination lemma for any cutoff `M`: every prime `p > M` avoids all primes `≤ M`. -/
theorem prime_gt_not_dvd_le {M p : ℕ} (hp : p.Prime) (hgt : M < p) :
    ∀ q ≤ M, q.Prime → ¬ q ∣ p :=
  fun _ hqM hq => not_dvd_of_prime_gt hp hq (lt_of_le_of_lt hqM hgt)

/-- Concrete `13,367` composite-elimination sieve lemma (`13,368^2 > e^19`). -/
theorem prime_gt_13367_not_dvd {p : ℕ} (hp : p.Prime) (hgt : 13367 < p) :
    ∀ q ≤ 13367, q.Prime → ¬ q ∣ p :=
  prime_gt_not_dvd_le hp hgt

/-- Exact converse (Eratosthenes): an integer `2 ≤ n < (M + 1)^2` avoiding all primes `≤ M` is prime. -/
theorem prime_of_not_dvd_le_sqrt {M n : ℕ} (hn2 : 2 ≤ n) (hsq : n < (M + 1) * (M + 1))
    (hnd : ∀ q ≤ M, q.Prime → ¬ q ∣ n) : n.Prime := by
  by_contra hnot
  set q := n.minFac
  have hq_pr : q.Prime := Nat.minFac_prime (by lia)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_sq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnot
  have hq_le : q ≤ M := by
    by_contra hgt
    have hge : (M + 1) * (M + 1) ≤ q * q := Nat.mul_le_mul (by lia) (by lia)
    lia
  exact hnd q hq_le hq_pr hq_dvd

/-- Composite-elimination upper inclusion: for any prime wheel `Qs` with every `q ∈ Qs` prime and `≤ A`,
    every prime in `(A, B]` survives trial division by `Qs`. -/
theorem oddPrimesIoc_subset_compositeElim {A B : ℕ} (Qs : List ℕ)
    (hQs : ∀ q ∈ Qs, q.Prime ∧ q ≤ A) :
    oddPrimesIoc A B ⊆ (Finset.Ioc A B).filter (fun n => ∀ q ∈ Qs, ¬ q ∣ n) := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
  refine Finset.mem_filter.mpr ⟨hI, fun q hq => ?_⟩
  rcases hQs q hq with ⟨hq_pr, hq_le⟩
  exact not_dvd_of_prime_gt hpr hq_pr (lt_of_le_of_lt hq_le (Finset.mem_Ioc.mp hI).1)

/-- Nonnegative prime sums over `(A, B]` are bounded above by the composite-eliminated sum over `Qs`. -/
theorem sum_oddPrimesIoc_le_compositeElim {A B : ℕ} (Qs : List ℕ)
    (hQs : ∀ q ∈ Qs, q.Prime ∧ q ≤ A) {f : ℕ → ℝ} (hf : ∀ n ∈ Finset.Ioc A B, 0 ≤ f n) :
    ∑ p ∈ oddPrimesIoc A B, f p ≤
      ∑ n ∈ (Finset.Ioc A B).filter (fun n => ∀ q ∈ Qs, ¬ q ∣ n), f n :=
  Finset.sum_le_sum_of_subset_of_nonneg (oddPrimesIoc_subset_compositeElim Qs hQs)
    fun n hn _ => hf n (Finset.mem_filter.mp hn).1

/-- Exact Eratosthenes equality up to `13,368^2 > e^19`: for `13367 ≤ A` and `B < 13368 * 13368`,
    surviving composite elimination by all primes `≤ 13,367` is *equivalent* to being an odd prime. -/
theorem oddPrimesIoc_eq_compositeElim_13367 {A B : ℕ} (hA : 13367 ≤ A) (hB : B < 13368 * 13368) :
    oddPrimesIoc A B =
      (Finset.Ioc A B).filter (fun n => ∀ q ≤ 13367, q.Prime → ¬ q ∣ n) := by
  ext n
  simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpr, _⟩
    exact ⟨⟨h1, h2⟩, prime_gt_13367_not_dvd hpr (by lia)⟩
  · rintro ⟨⟨h1, h2⟩, hnd⟩
    exact ⟨⟨h1, h2⟩, prime_of_not_dvd_le_sqrt (M := 13367) (by lia) (by lia) hnd, by lia⟩

/-- Cutoff bridge `Real.exp 19 < 13368 * 13368`: every integer `n ≤ e^19` is covered by `13,367` sieve. -/
theorem exp_19_lt_13368_sq : Real.exp (19 : ℝ) < ((13368 * 13368 : ℕ) : ℝ) := by
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have h19 : Real.exp (19 : ℝ) = (Real.exp 1) ^ (19 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h19]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he 19) (by norm_num)

/-- Complete list of all 31 primes `≤ 127` (covering trial division up to `128^2 = 16,384 > 13,367`). -/
def primesLe127 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private theorem primesLe127_range_ok :
    (List.range 128).all (fun q => decide (q.Prime ↔ q ∈ primesLe127)) = true := by
  decide +kernel

theorem primesLe127_iff {q : ℕ} (hq : q ≤ 127) : q.Prime ↔ q ∈ primesLe127 := by
  have hmem : q ∈ List.range 128 := List.mem_range.mpr (by lia)
  have hall := List.all_eq_true.mp primesLe127_range_ok q hmem
  exact of_decide_eq_true hall

/-- Kernel-fast exact primality test for all `n < 16,384` (strictly covering `n ≤ 13,367` and `e^{9.5}`). -/
def isPrimeSmall (n : ℕ) : Bool :=
  Nat.ble 2 n && primesLe127.all (fun q => Nat.beq n q || !(Nat.beq (n % q) 0))

/-- Symbolic equivalence `isPrimeSmall n = true ↔ n.Prime` for all `n < 16,384` (zero large case split!). -/
theorem isPrimeSmall_iff {n : ℕ} (hn : n < 128 * 128) : isPrimeSmall n = true ↔ n.Prime := by
  have hbeq_false : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro hf heq; rw [heq, Nat.beq_refl] at hf; cases hf
    · intro hne; cases h : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hne
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hall⟩
    by_cases hmem : n ∈ primesLe127
    · have hle : n ≤ 127 := by
        have : ∀ q ∈ primesLe127, q ≤ 127 := by decide
        exact this n hmem
      exact (primesLe127_iff hle).mpr hmem
    · refine prime_of_not_dvd_le_sqrt (M := 127) hn2 hn fun q hq127 hq_pr hdvd => ?_
      have hq_mem : q ∈ primesLe127 := (primesLe127_iff hq127).mp hq_pr
      rcases hall q hq_mem with rfl | hnd
      · exact hmem hq_mem
      · exact (hbeq_false (n % q) 0).mp hnd (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  · intro hpr
    refine ⟨hpr.two_le, fun q hq_mem => ?_⟩
    have hq_le : q ≤ 127 := by
      have : ∀ r ∈ primesLe127, r ≤ 127 := by decide
      exact this q hq_mem
    have hq_pr : q.Prime := (primesLe127_iff hq_le).mpr hq_mem
    rcases eq_or_ne n q with rfl | hne
    · exact Or.inl rfl
    · right
      rw [hbeq_false]
      intro hmod
      have hdvd : q ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
      rcases hpr.eq_one_or_self_of_dvd q hdvd with h1 | hself
      · exact hq_pr.ne_one h1
      · exact hne hself.symm

/-- High-precision internal scale `10^18 = SCALE * 10^8` for zero-drift exact small-prime sums. -/
def EXTRA8 : ℤ := 100000000

/-- Internal `10^18` fixed-point scale matching `SCALE * EXTRA8`. -/
def PREC18 : ℤ := 1000000000000000000

theorem EXTRA8_pos : (0 : ℤ) < EXTRA8 := by decide
theorem PREC18_eq : PREC18 = SCALE * EXTRA8 := by decide
theorem PREC18_pos : (0 : ℤ) < PREC18 := by decide

/-- Accumulator for exact outward small-prime sums on `(A, B]` at `10^18` precision. -/
structure SmallBinAcc where
  cnt        : ℕ
  massLo18   : ℤ
  massHi18   : ℤ
  invMassLo18 : ℤ
  invMassHi18 : ℤ
  sqMassHi18 : ℤ
  survLo18   : ℤ
  survHi18   : ℤ
  deriving DecidableEq, Repr

/-- Single-step update of `SmallBinAcc` at integer `p`. -/
def smallBinStep (p : ℕ) (acc : SmallBinAcc) : SmallBinAcc :=
  if Nat.ble 3 p && isPrimeSmall p then
    let pZ : ℤ := p
    let pm1 : ℤ := p - 1
    let pm2 : ℤ := p - 2
    { cnt         := acc.cnt + 1
      massLo18    := acc.massLo18 + PREC18 / pm1
      massHi18    := acc.massHi18 + ceilDiv PREC18 pm1
      invMassLo18 := acc.invMassLo18 + PREC18 / pZ
      invMassHi18 := acc.invMassHi18 + ceilDiv PREC18 pZ
      sqMassHi18  := acc.sqMassHi18 + ceilDiv PREC18 (pZ * pm1)
      survLo18    := (acc.survLo18 * pm2) / pm1
      survHi18    := ceilDiv (acc.survHi18 * pm2) pm1 }
  else acc

/-- Accumulate `smallBinStep` over `cur, cur + 1, ..., cur + fuel - 1`. -/
def smallBinLoop : ℕ → ℕ → SmallBinAcc → SmallBinAcc
  | _, 0, acc => acc
  | cur, fuel + 1, acc => smallBinLoop (cur + 1) fuel (smallBinStep cur acc)

/-- Compute exact outward `10^18`-precision small-prime summary for `(A, B]`. -/
def computeSmallBin (A B : ℕ) : SmallBinAcc :=
  smallBinLoop (A + 1) (B - A) ⟨0, 0, 0, 0, 0, 0, PREC18, PREC18⟩

/-- Invariant tying `SmallBinAcc` to exact real prime sums over `oddPrimesIoc A cur`. -/
def SmallBinAccValid (A cur : ℕ) (acc : SmallBinAcc) : Prop :=
  acc.cnt = (oddPrimesIoc A cur).card ∧
  (acc.massLo18 : ℝ) / (PREC18 : ℝ) ≤
    (∑ p ∈ oddPrimesIoc A cur, (1 : ℝ) / ((p : ℝ) - 1)) ∧
  (∑ p ∈ oddPrimesIoc A cur, (1 : ℝ) / ((p : ℝ) - 1)) ≤
    (acc.massHi18 : ℝ) / (PREC18 : ℝ) ∧
  (acc.invMassLo18 : ℝ) / (PREC18 : ℝ) ≤
    (∑ p ∈ oddPrimesIoc A cur, (1 : ℝ) / (p : ℝ)) ∧
  (∑ p ∈ oddPrimesIoc A cur, (1 : ℝ) / (p : ℝ)) ≤
    (acc.invMassHi18 : ℝ) / (PREC18 : ℝ) ∧
  (∑ p ∈ oddPrimesIoc A cur, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
    (acc.sqMassHi18 : ℝ) / (PREC18 : ℝ) ∧
  0 ≤ acc.survLo18 ∧
  (acc.survLo18 : ℝ) / (PREC18 : ℝ) ≤
    (∏ p ∈ oddPrimesIoc A cur, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ∧
  (∏ p ∈ oddPrimesIoc A cur, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
    (acc.survHi18 : ℝ) / (PREC18 : ℝ)

private lemma oddPrimesIoc_succ_eq (A cur : ℕ) (hA : A ≤ cur) :
    oddPrimesIoc A (cur + 1) =
      if (cur + 1).Prime ∧ 2 < cur + 1 then
        insert (cur + 1) (oddPrimesIoc A cur)
      else oddPrimesIoc A cur := by
  ext p
  by_cases hc : (cur + 1).Prime ∧ 2 < cur + 1
  · simp only [hc.1, hc.2, and_self, ↓reduceIte, oddPrimesIoc, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr, hp2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by lia⟩, hpr, hp2⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hpr, hp2⟩)
      · exact ⟨⟨by lia, le_rfl⟩, hc⟩
      · exact ⟨⟨h1, by lia⟩, hpr, hp2⟩
  · simp only [hc, ↓reduceIte, oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr, hp2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact absurd ⟨hpr, hp2⟩ hc
      · exact ⟨⟨h1, by lia⟩, hpr, hp2⟩
    · rintro ⟨⟨h1, h2⟩, hpr, hp2⟩
      exact ⟨⟨h1, by lia⟩, hpr, hp2⟩

private lemma smallBinStep_valid {A cur : ℕ} {acc : SmallBinAcc}
    (hA : A ≤ cur) (hbound : cur + 1 < 128 * 128) (hacc : SmallBinAccValid A cur acc) :
    SmallBinAccValid A (cur + 1) (smallBinStep (cur + 1) acc) := by
  have hP : (0 : ℝ) < (PREC18 : ℝ) := by exact_mod_cast PREC18_pos
  have hcond : (Nat.ble 3 (cur + 1) && isPrimeSmall (cur + 1)) = true ↔
      (cur + 1).Prime ∧ 2 < cur + 1 := by
    simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSmall_iff hbound]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, by lia⟩
  have hnotMem : cur + 1 ∉ oddPrimesIoc A cur := by
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
    intro h; lia
  rcases hacc with ⟨hcnt, hmL, hmH, hiL, hiH, hsqH, hs0, hsL, hsH⟩
  by_cases hc : (cur + 1).Prime ∧ 2 < cur + 1
  · have hbt : (Nat.ble 3 (cur + 1) && isPrimeSmall (cur + 1)) = true := hcond.mpr hc
    have hset : oddPrimesIoc A (cur + 1) = insert (cur + 1) (oddPrimesIoc A cur) := by
      rw [oddPrimesIoc_succ_eq A cur hA]
      simp only [hc.1, hc.2, and_self, ↓reduceIte]
    have hp3 : 3 ≤ cur + 1 := by lia
    set p : ℕ := cur + 1
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by lia
    have hpm1_pos : (0 : ℤ) < (p : ℤ) - 1 := by lia
    have hpm2_nn : (0 : ℤ) ≤ (p : ℤ) - 2 := by lia
    have hpm1R_pos : (0 : ℝ) < (p : ℝ) - 1 := by exact_mod_cast hpm1_pos
    have hpm2R_nn : (0 : ℝ) ≤ (p : ℝ) - 2 := by exact_mod_cast hpm2_nn
    have hfac_eq : 1 - (1 : ℝ) / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [hpm1R_pos.ne']; ring
    unfold SmallBinAccValid smallBinStep
    simp only [hbt, ↓reduceIte, hset, Finset.card_insert_of_notMem hnotMem,
      Finset.sum_insert hnotMem, Finset.prod_insert hnotMem]
    refine ⟨by lia, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- massLo18
      push_cast; rw [add_div]
      have hed := ediv_real_le PREC18 hpm1_pos
      push_cast at hed
      have hterm : ((PREC18 / ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
        rw [div_le_iff₀ hP]
        calc ((PREC18 / ((p : ℤ) - 1) : ℤ) : ℝ)
            ≤ (PREC18 : ℝ) / ((p : ℝ) - 1) := hed
          _ = (1 / ((p : ℝ) - 1)) * (PREC18 : ℝ) := by ring
      linarith
    · -- massHi18
      push_cast; rw [add_div]
      have hcd := le_ceilDiv_real PREC18 hpm1_pos
      push_cast at hcd
      have hterm : 1 / ((p : ℝ) - 1) ≤ ((ceilDiv PREC18 ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ) := by
        rw [le_div_iff₀ hP]
        calc (1 / ((p : ℝ) - 1)) * (PREC18 : ℝ) = (PREC18 : ℝ) / ((p : ℝ) - 1) := by ring
          _ ≤ ((ceilDiv PREC18 ((p : ℤ) - 1) : ℤ) : ℝ) := hcd
      linarith
    · -- invMassLo18
      push_cast; rw [add_div]
      have hed := ediv_real_le PREC18 hpZ_pos
      push_cast at hed
      have hterm : ((PREC18 / (p : ℤ) : ℤ) : ℝ) / (PREC18 : ℝ) ≤ 1 / (p : ℝ) := by
        rw [div_le_iff₀ hP]
        calc ((PREC18 / (p : ℤ) : ℤ) : ℝ)
            ≤ (PREC18 : ℝ) / (p : ℝ) := hed
          _ = (1 / (p : ℝ)) * (PREC18 : ℝ) := by ring
      linarith
    · -- invMassHi18
      push_cast; rw [add_div]
      have hcd := le_ceilDiv_real PREC18 hpZ_pos
      push_cast at hcd
      have hterm : 1 / (p : ℝ) ≤ ((ceilDiv PREC18 (p : ℤ) : ℤ) : ℝ) / (PREC18 : ℝ) := by
        rw [le_div_iff₀ hP]
        calc (1 / (p : ℝ)) * (PREC18 : ℝ) = (PREC18 : ℝ) / (p : ℝ) := by ring
          _ ≤ ((ceilDiv PREC18 (p : ℤ) : ℤ) : ℝ) := hcd
      linarith
    · -- sqMassHi18
      push_cast; rw [add_div]
      have hcd := le_ceilDiv_real PREC18 (mul_pos hpZ_pos hpm1_pos)
      push_cast at hcd
      have hterm : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          ((ceilDiv PREC18 ((p : ℤ) * ((p : ℤ) - 1)) : ℤ) : ℝ) / (PREC18 : ℝ) := by
        rw [le_div_iff₀ hP]
        calc (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (PREC18 : ℝ)
            = (PREC18 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
          _ ≤ ((ceilDiv PREC18 ((p : ℤ) * ((p : ℤ) - 1)) : ℤ) : ℝ) := hcd
      linarith
    · -- 0 ≤ survLo18
      exact Int.ediv_nonneg (mul_nonneg hs0 hpm2_nn) hpm1_pos.le
    · -- survLo18 ≤ prod
      rw [hfac_eq]
      have hed := ediv_real_le (acc.survLo18 * ((p : ℤ) - 2)) hpm1_pos
      push_cast at hed
      have h1 : (((acc.survLo18 * ((p : ℤ) - 2)) / ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ) ≤
          ((p : ℝ) - 2) / ((p : ℝ) - 1) * ((acc.survLo18 : ℝ) / (PREC18 : ℝ)) := by
        calc (((acc.survLo18 * ((p : ℤ) - 2)) / ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ)
            ≤ ((acc.survLo18 : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1)) / (PREC18 : ℝ) :=
              div_le_div_of_nonneg_right hed hP.le
          _ = ((p : ℝ) - 2) / ((p : ℝ) - 1) * ((acc.survLo18 : ℝ) / (PREC18 : ℝ)) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left hsL (div_nonneg hpm2R_nn hpm1R_pos.le))
    · -- prod ≤ survHi18
      rw [hfac_eq]
      have hcd := le_ceilDiv_real (acc.survHi18 * ((p : ℤ) - 2)) hpm1_pos
      push_cast at hcd
      have h1 : ((p : ℝ) - 2) / ((p : ℝ) - 1) * ((acc.survHi18 : ℝ) / (PREC18 : ℝ)) ≤
          ((ceilDiv (acc.survHi18 * ((p : ℤ) - 2)) ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ) := by
        calc ((p : ℝ) - 2) / ((p : ℝ) - 1) * ((acc.survHi18 : ℝ) / (PREC18 : ℝ))
            = ((acc.survHi18 : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1)) / (PREC18 : ℝ) := by ring
          _ ≤ ((ceilDiv (acc.survHi18 * ((p : ℤ) - 2)) ((p : ℤ) - 1) : ℤ) : ℝ) / (PREC18 : ℝ) :=
              div_le_div_of_nonneg_right hcd hP.le
      exact (mul_le_mul_of_nonneg_left hsH (div_nonneg hpm2R_nn hpm1R_pos.le)).trans h1
  · have hbf : (Nat.ble 3 (cur + 1) && isPrimeSmall (cur + 1)) = false := by
      cases h : (Nat.ble 3 (cur + 1) && isPrimeSmall (cur + 1))
      · rfl
      · exact absurd (hcond.mp h) hc
    have hset : oddPrimesIoc A (cur + 1) = oddPrimesIoc A cur := by
      rw [oddPrimesIoc_succ_eq A cur hA]
      simp only [hc, ↓reduceIte]
    unfold SmallBinAccValid smallBinStep
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hset]
    exact ⟨hcnt, hmL, hmH, hiL, hiH, hsqH, hs0, hsL, hsH⟩

private lemma smallBinLoop_valid : ∀ (fuel A cur : ℕ) (acc : SmallBinAcc),
    A ≤ cur → cur + fuel < 128 * 128 →
    SmallBinAccValid A cur acc →
    SmallBinAccValid A (cur + fuel) (smallBinLoop (cur + 1) fuel acc)
  | 0, A, cur, acc, _, _, hacc => by simpa [smallBinLoop] using hacc
  | fuel + 1, A, cur, acc, hA, hbound, hacc => by
    have h1 := smallBinStep_valid hA (by lia) hacc
    have h2 := smallBinLoop_valid fuel A (cur + 1) (smallBinStep (cur + 1) acc) (by lia) (by lia) h1
    have heq : cur + 1 + fuel = cur + (fuel + 1) := by lia
    simpa [smallBinLoop, heq] using h2

/-- Soundness of `computeSmallBin A B` for all `A ≤ B < 16,384` (strictly covering `B ≤ 13,367`). -/
theorem computeSmallBin_valid {A B : ℕ} (hAB : A ≤ B) (hB : B < 128 * 128) :
    SmallBinAccValid A B (computeSmallBin A B) := by
  have hinit : SmallBinAccValid A A ⟨0, 0, 0, 0, 0, 0, PREC18, PREC18⟩ := by
    have hemp : oddPrimesIoc A A = ∅ := by
      simp [oddPrimesIoc]
    have hP : (PREC18 : ℝ) ≠ 0 := by exact_mod_cast PREC18_pos.ne'
    unfold SmallBinAccValid
    simp [hemp, PREC18_pos.le, div_self hP]
  have h := smallBinLoop_valid (B - A) A A ⟨0, 0, 0, 0, 0, 0, PREC18, PREC18⟩ le_rfl (by lia) hinit
  have hsum : A + (B - A) = B := Nat.add_sub_cancel' hAB
  simpa [computeSmallBin, hsum] using h

/-! ### `SciHi` Comparison & Exact Small-Bin Checker Soundness -/

theorem SciHi.ofNat_mem (n : ℕ) : SciHi.MemUpper (n : ℝ) (SciHi.ofNat n) := by
  unfold SciHi.ofNat
  by_cases hn : n = 0
  · subst hn; simp [SciHi.MemUpper, SciHi.val]
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    exact SciHi.normPos_mem (Nat.cast_nonneg n) (n : ℤ) 0 (by simp)

theorem SciHi.leBool_val_le {a b : SciHi} (ha : a.isWF = true) (hb : b.isWF = true)
    (hle : SciHi.leBool a b = true) : a.val ≤ b.val := by
  have hS : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
  have hH : (SCI_HI : ℝ) = (10 : ℝ) ^ (11 : ℤ) := by
    have : SCI_HI = (10 : ℤ) ^ 11 := by decide
    rw [this]; norm_num
  have hwf_nonneg : ∀ x : SciHi, x.isWF = true → 0 ≤ x.mant := by
    intro x hx
    unfold SciHi.isWF at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
      decide_eq_true_eq] at hx
    rcases hx with ⟨h0, _⟩ | ⟨hge, _⟩
    · omega
    · exact SCALE_nonneg.trans hge
  have ha0 : 0 ≤ a.mant := hwf_nonneg a ha
  have hb0 : 0 ≤ b.mant := hwf_nonneg b hb
  unfold SciHi.leBool at hle
  simp only [bleInt_eq, bltInt_eq, beq_iff_eq] at hle
  by_cases ham : a.mant ≤ 0
  · have ha_eq : a.mant = 0 := le_antisymm ham ha0
    unfold SciHi.val
    rw [ha_eq, Int.cast_zero, zero_mul]
    exact mul_nonneg (by exact_mod_cast hb0) (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le
  · simp only [ham, decide_false, Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hbm : b.mant ≤ 0
    · simp only [hbm, decide_true, ↓reduceIte, Bool.false_eq_true] at hle
    · simp only [hbm, decide_false, Bool.false_eq_true, ↓reduceIte] at hle
      by_cases hexp : a.exp10 = b.exp10
      · simp only [hexp, ↓reduceIte, decide_eq_true_eq] at hle
        unfold SciHi.val
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le
      · simp only [hexp, ↓reduceIte, decide_eq_true_eq] at hle
        have hlt_a : a.mant < SCI_HI := by
          unfold SciHi.isWF at ha
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
            decide_eq_true_eq] at ha
          rcases ha with ⟨h0, _⟩ | ⟨_, hlt⟩
          · omega
          · exact hlt
        have hge_b : SCALE ≤ b.mant := by
          unfold SciHi.isWF at hb
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
            decide_eq_true_eq] at hb
          rcases hb with ⟨h0, _⟩ | ⟨hge, _⟩
          · omega
          · exact hge
        have ha_ltR : (a.mant : ℝ) ≤ (10 : ℝ) ^ (11 : ℤ) :=
          hH ▸ (by exact_mod_cast hlt_a.le)
        have hb_geR : (10 : ℝ) ^ (10 : ℤ) ≤ (b.mant : ℝ) :=
          hS ▸ (by exact_mod_cast hge_b)
        have hexp_le : a.exp10 + 1 ≤ b.exp10 := by omega
        have hpow_le : (10 : ℝ) ^ (a.exp10 + 1) ≤ (10 : ℝ) ^ b.exp10 :=
          zpow_le_zpow_right₀ (by norm_num) hexp_le
        have htne : (10 : ℝ) ≠ 0 := by norm_num
        unfold SciHi.val
        calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
            ≤ (10 : ℝ) ^ (11 : ℤ) * (10 : ℝ) ^ a.exp10 :=
              mul_le_mul_of_nonneg_right ha_ltR (zpow_pos (by norm_num) _).le
          _ = (10 : ℝ) ^ (10 : ℤ) * (10 : ℝ) ^ (a.exp10 + 1) := by
              rw [← zpow_add₀ htne, ← zpow_add₀ htne]; congr 1; ring
          _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
              mul_le_mul hb_geR hpow_le (zpow_pos (by norm_num) _).le (by exact_mod_cast hb0)

/-- Exact computable `Bool` verifier checking `box : PrimeBinData` against `computeSmallBin A B`. -/
def checkSmallBinBox (A B : ℕ) (box : PrimeBinData) : Bool :=
  let acc := computeSmallBin A B
  let cntSci := SciHi.ofNat acc.cnt
  cntSci.isWF && box.countSci.isWF && SciHi.leBool cntSci box.countSci &&
  bleInt (ceilDiv acc.massHi18 EXTRA8) box.massHi &&
  bleInt (ceilDiv acc.sqMassHi18 EXTRA8) box.squareMassHi &&
  bleInt 0 box.survivalLo &&
  bleInt box.survivalLo (acc.survLo18 / EXTRA8) &&
  bleInt (ceilDiv acc.survHi18 EXTRA8) box.survivalHi

/-! ## Section 3: All-Range Chebyshev `ψ(x)` & `ϑ(x)` Bounds from `hGRH` -/

private lemma rpow_le_of_pow_le_pgrid {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : n ≠ 0)
    (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hb hn)

/-- Intermediate Cesàro `ψ₁` bound for `x ≥ 9 * 10^11` (`|ψ₁(x) - x²/2| ≤ 460 * x^(3/2)`). -/
theorem abs_cesaroPsi1_sub_half_sq_le_nine_ten_pow_11
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : (9 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 460 * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hmain := abs_cesaroPsi1_sub_half_sq_le_of_pos hRH hx_pos
  have h54 : x ^ (5 / 4 : ℝ) ≤ (11 / 10000 : ℝ) * x ^ (3 / 2 : ℝ) := by
    refine rpow_le_of_pow_le_pgrid (n := 4) (by positivity) (by norm_num) ?_
    have hl : (x ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((11 / 10000 : ℝ) * x ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
        (11 / 10000 : ℝ) ^ (4 : ℕ) * x ^ (6 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have hx5_nn : 0 ≤ x ^ (5 : ℕ) := pow_nonneg hx_pos.le 5
    have h1 : 1 ≤ (11 / 10000 : ℝ) ^ (4 : ℕ) * x := by
      have hnum : (1 : ℝ) ≤ (11 / 10000 : ℝ) ^ (4 : ℕ) * ((9 : ℝ) * (10 : ℝ) ^ (11 : ℕ)) := by
        norm_num
      exact hnum.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    calc x ^ (5 : ℕ) = 1 * x ^ (5 : ℕ) := (one_mul _).symm
      _ ≤ ((11 / 10000 : ℝ) ^ (4 : ℕ) * x) * x ^ (5 : ℕ) := mul_le_mul_of_nonneg_right h1 hx5_nn
      _ = (11 / 10000 : ℝ) ^ (4 : ℕ) * x ^ (6 : ℕ) := by ring
  linarith [Real.rpow_nonneg hx_pos.le (3 / 2 : ℝ)]

/-- **Intermediate Chebyshev `ψ(x)` Bound (`x ≥ 10^12`)** directly from `UpstreamGRHPremise`. -/
theorem abs_chebyshev_psi_sub_le_of_grh_ten_pow_12
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    |Chebyshev.psi x - x| ≤ 44 * x ^ (3 / 4 : ℝ) := by
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set r : ℝ := x ^ (3 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  set h : ℝ := 44 * r
  have hh_pos : 0 < h := by positivity
  have hr_le : r ≤ (1 / (10 : ℝ) ^ (3 : ℕ)) * x := by
    refine rpow_le_of_pow_le_pgrid (n := 4) (by positivity) (by norm_num) ?_
    have hl : r ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr4 : ((1 / (10 : ℝ) ^ (3 : ℕ)) * x) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (12 : ℕ)) * x ^ (4 : ℕ) := by rw [mul_pow]; norm_num
    rw [hl, hr4]
    have hx3_nn : 0 ≤ x ^ (3 : ℕ) := pow_nonneg hx_pos.le 3
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (12 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (3 : ℕ) = 1 * x ^ (3 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (12 : ℕ)) * x) * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1 hx3_nn
      _ = (1 / (10 : ℝ) ^ (12 : ℕ)) * x ^ (4 : ℕ) := by ring
  have hh_le : h ≤ (5 / 100 : ℝ) * x := by dsimp [h]; linarith
  have hhx : h ≤ x := by linarith
  have hxm_ge : (9 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x - h := by linarith
  have hxp_ge : (9 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x + h := by linarith
  have hx_ge : (9 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x := by linarith
  rcases cesaroPsi1_diff_bounds hh_pos.le hhx with ⟨hd_lo, hd_hi⟩
  have hb_x := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_nine_ten_pow_11 hRH hx_ge)
  have hb_xm := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_nine_ten_pow_11 hRH hxm_ge)
  have hb_xp := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_nine_ten_pow_11 hRH hxp_ge)
  have hr_sq : r * r = x ^ (3 / 2 : ℝ) := by
    dsimp [r]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  have hxm_32 : (x - h) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hxp_32 : (x + h) ^ (3 / 2 : ℝ) ≤ (108 / 100 : ℝ) * x ^ (3 / 2 : ℝ) := by
    have hc : ((105 / 100 : ℝ)) ^ (3 / 2 : ℝ) ≤ 108 / 100 := by
      refine rpow_le_of_pow_le_pgrid (n := 2) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (x + h) ^ (3 / 2 : ℝ)
        ≤ ((105 / 100 : ℝ) * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = ((105 / 100 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (108 / 100 : ℝ) * x ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
  have hub_mul : h * (Chebyshev.psi x - x) ≤ h * (44 * r) := by
    have h1 : h * Chebyshev.psi x ≤
        ((1 / 2) * (x + h) ^ 2 + 460 * (x + h) ^ (3 / 2 : ℝ)) -
          ((1 / 2) * x ^ 2 - 460 * x ^ (3 / 2 : ℝ)) := by linarith [hb_xp.2, hb_x.1]
    have h2 : ((1 / 2) * (x + h) ^ 2 + 460 * (x + h) ^ (3 / 2 : ℝ)) -
        ((1 / 2) * x ^ 2 - 460 * x ^ (3 / 2 : ℝ)) ≤
        h * x + (1 / 2) * h ^ 2 + 460 * ((208 / 100 : ℝ) * (r * r)) := by
      rw [← hr_sq] at hxp_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  have hlb_mul : h * (-44 * r) ≤ h * (Chebyshev.psi x - x) := by
    have h1 : ((1 / 2) * x ^ 2 - 460 * x ^ (3 / 2 : ℝ)) -
        ((1 / 2) * (x - h) ^ 2 + 460 * (x - h) ^ (3 / 2 : ℝ)) ≤
        h * Chebyshev.psi x := by linarith [hb_x.1, hb_xm.2]
    have h2 : h * x - (1 / 2) * h ^ 2 - 920 * (r * r) ≤
        ((1 / 2) * x ^ 2 - 460 * x ^ (3 / 2 : ℝ)) -
          ((1 / 2) * (x - h) ^ 2 + 460 * (x - h) ^ (3 / 2 : ℝ)) := by
      rw [← hr_sq] at hxm_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  rw [abs_le]
  exact ⟨by simpa [neg_mul] using le_of_mul_le_mul_left hlb_mul hh_pos,
    le_of_mul_le_mul_left hub_mul hh_pos⟩

/-- **Intermediate Chebyshev `ϑ(x)` Bound (`x ≥ 10^12`)** directly from `UpstreamGRHPremise`:
    `|Chebyshev.theta x - x| ≤ 45 * x ^ (3 / 4 : ℝ)`. -/
theorem abs_chebyshev_theta_sub_le_of_grh_ten_pow_12
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    |Chebyshev.theta x - x| ≤ 45 * x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have htheta_eq : CitedPremises.smoothedThetaAll (fun _ => (1 : ℝ)) x = Chebyshev.theta x := by
    unfold CitedPremises.smoothedThetaAll Chebyshev.theta
    have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
        (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
        fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun _ _ => mul_one _
  have hpsi_eq : smoothedPsiAll (fun _ => (1 : ℝ)) x = Chebyshev.psi x := by
    unfold smoothedPsiAll Chebyshev.psi
    refine Finset.sum_congr ?_ fun _ _ => mul_one _
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; lia
  have hdiff := abs_smoothedThetaAll_sub_psi_le (Φ := fun _ => (1 : ℝ)) (Φ_max := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one x
  rw [htheta_eq, hpsi_eq, mul_one] at hdiff
  have hsqrt_le : Real.sqrt x ≤ (1 / (10 : ℝ) ^ (3 : ℕ)) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_pgrid (n := 4) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (3 : ℕ)) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (12 : ℕ)) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have hx2_nn : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (12 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (12 : ℕ)) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2_nn
      _ = (1 / (10 : ℝ) ^ (12 : ℕ)) * x ^ (3 : ℕ) := by ring
  have hpsi_bd := abs_chebyshev_psi_sub_le_of_grh_ten_pow_12 hGRH hx
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

/-! ## Section 4: Master Discrete Abel Summation & Analytic GRH Prime-Bin Enclosures -/

/-- Exact discrete Abel summation identity on `Finset.Ioc A B` (`A ≤ B`). -/
theorem abel_sum_Ioc (S f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * f n =
      S B * f B - S A * f A + ∑ n ∈ Finset.Ico A B, S n * (f n - f (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ k hAk ih =>
    rw [Finset.sum_Ioc_succ_top hAk, Finset.sum_Ico_succ_top hAk, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Pointwise Chebyshev `ϑ` difference at integer `n ≥ 1`. -/
theorem chebyshev_theta_nat_sub {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hnotMem : n ∉ (Finset.Ioc 0 (n - 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]; intro h; lia
  by_cases hpr : n.Prime
  · have hfilt : (Finset.Ioc 0 n).filter Nat.Prime =
        insert n ((Finset.Ioc 0 (n - 1)).filter Nat.Prime) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, by lia⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by lia, le_rfl⟩, hpr⟩
        · exact ⟨⟨h1, by lia⟩, hp⟩
    rw [hfilt, Finset.sum_insert hnotMem]
    simp only [hpr, ↓reduceIte]
    ring
  · have hfilt : (Finset.Ioc 0 n).filter Nat.Prime =
        (Finset.Ioc 0 (n - 1)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact absurd hp hpr
        · exact ⟨⟨h1, by lia⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨h1, by lia⟩, hp⟩
    rw [hfilt, sub_self]
    simp only [hpr, ↓reduceIte]

/-- Chebyshev remainder `Rθ n = ϑ(n) - n`. -/
noncomputable def thetaRem (n : ℕ) : ℝ :=
  Chebyshev.theta (n : ℝ) - (n : ℝ)

/-- **Master Prime-Sum Abel Identity**: for any weight `f : ℕ → ℝ` and `1 ≤ A ≤ B`,
    `∑_{p ∈ (A, B]} log(p) * f(p)` decomposes exactly into `∑_{n ∈ (A, B]} f(n)` plus
    the boundary and telescoped `thetaRem` terms. -/
theorem sum_primesIoc_log_mul_eq (f : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ primesIoc A B, Real.log (p : ℝ) * f p =
      (∑ n ∈ Finset.Ioc A B, f n) +
        (thetaRem B * f B - thetaRem A * f A +
          ∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))) := by
  have hlhs : ∑ p ∈ primesIoc A B, Real.log (p : ℝ) * f p =
      ∑ n ∈ Finset.Ioc A B, (if n.Prime then Real.log (n : ℝ) else 0) * f n := by
    unfold primesIoc
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have hstep : ∀ n ∈ Finset.Ioc A B,
      (if n.Prime then Real.log (n : ℝ) else 0) * f n =
        f n + (thetaRem n - thetaRem (n - 1)) * f n := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; lia
    have hth := chebyshev_theta_nat_sub hn1
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    unfold thetaRem
    have hdiff : Chebyshev.theta (n : ℝ) - (n : ℝ) -
        (Chebyshev.theta ((n - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ)) =
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) - 1 := by
      rw [hcast]; ring
    rw [hdiff, hth]
    ring
  rw [hlhs, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, abel_sum_Ioc thetaRem f hAB]

private lemma rpow_neg_five_quarters_le_sub {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) ^ (-(5 / 4 : ℝ)) ≤
      4 * (a ^ (-(1 / 4 : ℝ)) - (a + 1) ^ (-(1 / 4 : ℝ))) := by
  let G : ℝ → ℝ := fun t => -4 * t ^ (-(1 / 4 : ℝ)) - (a + 1) ^ (-(5 / 4 : ℝ)) * (t - a)
  have hderiv : ∀ t ∈ Set.Icc a (a + 1),
      HasDerivAt G (t ^ (-(5 / 4 : ℝ)) - (a + 1) ^ (-(5 / 4 : ℝ))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht.1)
    have hd1 : HasDerivAt (fun u : ℝ => -4 * u ^ (-(1 / 4 : ℝ))) (t ^ (-(5 / 4 : ℝ))) t := by
      refine ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl ht_pos.ne')).const_mul
        (-4 : ℝ)).congr_deriv ?_
      rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring
    have hd2 : HasDerivAt (fun u : ℝ => (a + 1) ^ (-(5 / 4 : ℝ)) * (u - a))
        ((a + 1) ^ (-(5 / 4 : ℝ))) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ((a + 1) ^ (-(5 / 4 : ℝ)))
    exact hd1.fun_sub hd2
  have hmono : MonotoneOn G (Set.Icc a (a + 1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a + 1))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht'.1)
    have hle := Real.rpow_le_rpow_of_nonpos ht_pos ht'.2 (by norm_num : -(5 / 4 : ℝ) ≤ 0)
    linarith
  have hGa := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp [G] at hGa
  linarith

private lemma sum_Ico_rpow_neg_five_quarters_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hterm : ∀ n ∈ Finset.Ico A B,
      ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        4 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Ico.mp hn).1; lia)
    simpa [Nat.cast_add, Nat.cast_one] using rpow_neg_five_quarters_le_sub hn1
  calc ∑ n ∈ Finset.Ico A B, ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
      ≤ ∑ n ∈ Finset.Ico A B,
          4 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ n ∈ Finset.Ico A B,
          ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = 4 * ((A : ℝ) ^ (-(1 / 4 : ℝ)) - (B : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have htele := Finset.sum_range_sub'
          (fun j : ℕ => ((A + j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) (B - A)
        simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at htele ⊢
        rw [htele]
    _ ≤ 4 * (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hnn : 0 ≤ (B : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg B) _
        linarith

private lemma sum_Ico_rpow_neg_five_quarters_self_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      5 * (A : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp; positivity
  · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hshift : ∑ n ∈ Finset.Ico (A + 1) B, (n : ℝ) ^ (-(5 / 4 : ℝ)) =
        ∑ k ∈ Finset.Ico A (B - 1), ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
      · intro n₁ hn₁ n₂ hn₂ heq; have h1 := (Finset.mem_Ico.mp hn₁).1; have h2 := (Finset.mem_Ico.mp hn₂).1; lia
      · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
      · intro n hn; have h1 := (Finset.mem_Ico.mp hn).1; rw [Nat.sub_add_cancel (by lia)]
    rw [hshift]
    have htail := sum_Ico_rpow_neg_five_quarters_le hA (by lia : A ≤ B - 1)
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hhead : (A : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (A : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    linarith

/-! ### Part 4A: Prime-Bin Count Enclosure (`oddPrimeBinCount`) -/

/-- General two-sided prime-bin count enclosure from any Chebyshev `ϑ` error bound. -/
theorem oddPrimeBinCount_bounds_of_theta {lo hi E_lo E_hi : ℝ}
    (hlo : 1 ≤ lo) (hle : lo ≤ hi)
    (hb_lo : |Chebyshev.theta (Real.exp lo) - Real.exp lo| ≤ E_lo)
    (hb_hi : |Chebyshev.theta (Real.exp hi) - Real.exp hi| ≤ E_hi) :
    (Real.exp hi - Real.exp lo - E_hi - E_lo) / hi ≤ (oddPrimeBinCount lo hi : ℝ) ∧
      (oddPrimeBinCount lo hi : ℝ) ≤ (Real.exp hi - Real.exp lo + E_hi + E_lo) / lo := by
  have hlo_pos : 0 < lo := by linarith
  have hhi_pos : 0 < hi := by linarith
  have hth := chebyshevBinTheta_eq_sub hlo hle
  have hlo' := abs_le.mp hb_lo
  have hhi' := abs_le.mp hb_hi
  constructor
  · have h1 := theta_div_le_oddPrimeBinCount (lo := lo) hhi_pos
    rw [hth] at h1
    have hnum : Real.exp hi - Real.exp lo - E_hi - E_lo ≤
        Chebyshev.theta (Real.exp hi) - Chebyshev.theta (Real.exp lo) := by linarith
    exact (div_le_div_of_nonneg_right hnum hhi_pos.le).trans h1
  · have h2 := oddPrimeBinCount_le_theta_div (hi := hi) hlo_pos
    rw [hth] at h2
    have hnum : Chebyshev.theta (Real.exp hi) - Chebyshev.theta (Real.exp lo) ≤
        Real.exp hi - Real.exp lo + E_hi + E_lo := by linarith
    exact h2.trans (div_le_div_of_nonneg_right hnum hlo_pos.le)

/-- **GRH Prime-Bin Count Enclosure (`x ≥ 10^20`, i.e., `lo ≥ 47`)**. -/
theorem oddPrimeBinCount_bounds_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 47 ≤ lo) (hle : lo ≤ hi) :
    (Real.exp hi - Real.exp lo - 40 * Real.exp ((3 / 4 : ℝ) * hi) - 40 * Real.exp ((3 / 4 : ℝ) * lo)) / hi ≤
        (oddPrimeBinCount lo hi : ℝ) ∧
      (oddPrimeBinCount lo hi : ℝ) ≤
        (Real.exp hi - Real.exp lo + 40 * Real.exp ((3 / 4 : ℝ) * hi) + 40 * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have h47 : (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp 47 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (20 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (47 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (47 : ℕ) = Real.exp 47 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 47).trans_eq h2)
  have hlo20 : (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp lo := h47.trans (Real.exp_le_exp.mpr hlo)
  have hhi20 : (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp hi := hlo20.trans (Real.exp_le_exp.mpr hle)
  have hb_lo := abs_chebyshev_theta_sub_le_of_grh hGRH hlo20
  have hb_hi := abs_chebyshev_theta_sub_le_of_grh hGRH hhi20
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi

/-- **GRH Prime-Bin Count Enclosure (`x ≥ 10^12`, i.e., `lo ≥ 28`)**. -/
theorem oddPrimeBinCount_bounds_of_grh_mid
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 28 ≤ lo) (hle : lo ≤ hi) :
    (Real.exp hi - Real.exp lo - 45 * Real.exp ((3 / 4 : ℝ) * hi) - 45 * Real.exp ((3 / 4 : ℝ) * lo)) / hi ≤
        (oddPrimeBinCount lo hi : ℝ) ∧
      (oddPrimeBinCount lo hi : ℝ) ≤
        (Real.exp hi - Real.exp lo + 45 * Real.exp ((3 / 4 : ℝ) * hi) + 45 * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have h28 : (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp 28 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (12 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (28 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (28 : ℕ) = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 28).trans_eq h2)
  have hlo12 : (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp lo := h28.trans (Real.exp_le_exp.mpr hlo)
  have hhi12 : (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp hi := hlo12.trans (Real.exp_le_exp.mpr hle)
  have hb_lo := abs_chebyshev_theta_sub_le_of_grh_ten_pow_12 hGRH hlo12
  have hb_hi := abs_chebyshev_theta_sub_le_of_grh_ten_pow_12 hGRH hhi12
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi

/-! ### Part 4B: Reciprocal Prime Mass `H(u, v)` & Shifted Mass `∑ 1 / (p - 1)` Enclosures -/

private lemma sum_Ioc_inv_mul_log_bounds {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤
        ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ∧
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let F : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt Real.log ((Real.log t)⁻¹) (Real.log t) := Real.hasDerivAt_log hlt_pos.ne'
    refine (h2.comp t h1).congr_deriv ?_
    field_simp [ht0, hlt_pos.ne']
  have hmvt : ∀ k : ℕ, 2 ≤ k →
      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ∧
        F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) := by
    intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn F (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht =>
      (hderiv t (hkR.trans ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt F (1 / (t * Real.log t)) t :=
      fun t ht => hderiv t (hkR.trans ht.1.le)
    obtain ⟨c, ⟨hck, hck1⟩, hc⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * Real.log t)) hlt hcont hdiff
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith)
    have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hm1 : (k : ℝ) * Real.log (k : ℝ) ≤ c * Real.log c :=
      mul_le_mul hck.le (Real.log_le_log (by linarith) hck.le) hlogk.le (by linarith)
    have hm2 : c * Real.log c ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul hck1.le (Real.log_le_log (by linarith) hck1.le) hlogc.le (by linarith)
    rw [← hc]
    exact ⟨one_div_le_one_div_of_le (mul_pos (by linarith) hlogc) hm2,
      one_div_le_one_div_of_le (mul_pos (by linarith) hlogk) hm1⟩
  have htele : ∑ k ∈ Finset.Ico A B, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    rw [h1]
    dsimp [F]
    exact (Real.log_div hlogB_pos.ne' hlogA_pos.ne').symm
  have hshift_sum : ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) =
      ∑ k ∈ Finset.Ico A B, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq; have h1 := (Finset.mem_Ioc.mp hn₁).1; have h2 := (Finset.mem_Ioc.mp hn₂).1; lia
    · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro n hn; have hn1 := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by lia)]
  constructor
  · have hle1 : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        ∑ k ∈ Finset.Ico A B, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
      rw [← htele]
      exact Finset.sum_le_sum fun k hk => (hmvt k (by have := (Finset.mem_Ico.mp hk).1; lia)).2
    have hdiff_eq : (∑ k ∈ Finset.Ico A B, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) -
        (∑ k ∈ Finset.Ico A B, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) =
        1 / ((A : ℝ) * Real.log (A : ℝ)) - 1 / ((B : ℝ) * Real.log (B : ℝ)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range]
      have h1 := Finset.sum_range_sub'
        (fun j : ℕ => (1 : ℝ) / (((A + j : ℕ) : ℝ) * Real.log ((A + j : ℕ) : ℝ))) (B - A)
      simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
      exact h1
    rw [hshift_sum]
    have hb_nn : 0 ≤ 1 / ((B : ℝ) * Real.log (B : ℝ)) := div_nonneg zero_le_one (by positivity)
    linarith
  · rw [hshift_sum, ← htele]
    exact Finset.sum_le_sum fun k hk => (hmvt k (by have := (Finset.mem_Ico.mp hk).1; lia)).1

/-- **Parametric Abel-Summation Reciprocal Prime Mass Enclosure (`H(A, B) = ∑_{p ∈ (A, B]} 1 / p`)**:
    for any `3 ≤ A ≤ B` and `|ϑ(n) - n| ≤ C * n^(3/4)` on `[A, B]`. -/
theorem abs_sum_primesIoc_inv_sub_log_log_le {A B : ℕ} {C : ℝ}
    (hA : 3 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C)
    (hθ : ∀ n : ℕ, A ≤ n → n ≤ B → |thetaRem n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) :
    |∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤
      (12 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        1 / ((A : ℝ) * Real.log (A : ℝ)) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlogA_ge1 : 1 ≤ Real.log (A : ℝ) := by
    have : Real.exp 1 ≤ (A : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hA_pos).mpr this
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos hBR)
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hlhs : ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ primesIoc A B, Real.log (p : ℝ) * f p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpA : (3 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast (show 3 < p by lia)
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp [f]; field_simp [hlp]
  rw [hlhs, sum_primesIoc_log_mul_eq f (by lia) hAB]
  have hmain := sum_Ioc_inv_mul_log_bounds hA hAB
  have hmain_err : |∑ n ∈ Finset.Ioc A B, f n - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤
      1 / ((A : ℝ) * Real.log (A : ℝ)) := by
    rw [abs_le]; constructor <;> linarith [hmain.1, hmain.2]
  have hbA : |thetaRem A * f A| ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
    rw [abs_mul]
    have hfA : |f A| = 1 / ((A : ℝ) * Real.log (A : ℝ)) := abs_of_pos (by dsimp [f]; positivity)
    rw [hfA]
    have hr := hθ A le_rfl hAB
    have hpow : (A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ) = 1 / (A : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = (A : ℝ) := by
        rw [← Real.rpow_add hA_pos]; norm_num
      field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)).ne']
      linarith
    calc |thetaRem A| * (1 / ((A : ℝ) * Real.log (A : ℝ)))
        ≤ (C * (A : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((A : ℝ) * Real.log (A : ℝ))) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = C * ((A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) := by ring
      _ = C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by rw [hpow]; ring
  have hbB : |thetaRem B * f B| ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
    rw [abs_mul]
    have hfB : |f B| = 1 / ((B : ℝ) * Real.log (B : ℝ)) := abs_of_pos (by dsimp [f]; positivity)
    rw [hfB]
    have hr := hθ B hAB le_rfl
    have hpow : (B : ℝ) ^ (3 / 4 : ℝ) / (B : ℝ) = 1 / (B : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) := by
        rw [← Real.rpow_add hB_pos]; norm_num
      field_simp [hB_pos.ne', (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)).ne']
      linarith
    have hden : (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow hA_pos.le hBR (by norm_num))
        (Real.log_le_log hA_pos hBR) hlogA_pos.le (Real.rpow_nonneg hB_pos.le _)
    calc |thetaRem B| * (1 / ((B : ℝ) * Real.log (B : ℝ)))
        ≤ (C * (B : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((B : ℝ) * Real.log (B : ℝ))) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = C * ((B : ℝ) ^ (3 / 4 : ℝ) / (B : ℝ)) / Real.log (B : ℝ) := by ring
      _ = C / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) := by rw [hpow]; ring
      _ ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) :=
          div_le_div_of_nonneg_left hC (mul_pos (Real.rpow_pos_of_pos hA_pos _) hlogA_pos) hden
  have hsum_err : |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))| ≤
      (10 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
    have hstep : ∀ n ∈ Finset.Ico A B,
        |thetaRem n * (f n - f (n + 1))| ≤
          (2 * C / Real.log (A : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hnA, hnB⟩
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by lia)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hln_ge : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast hnA)
      have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogA_pos hln_ge
      have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by push_cast; linarith)
      have hln1_ge1 : 1 ≤ Real.log ((n + 1 : ℕ) : ℝ) := hlogA_ge1.trans (hln_ge.trans hln1_ge)
      have hln_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
        have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']; ring
        linarith
      have hf_nn : 0 ≤ f n - f (n + 1) := by
        dsimp [f]
        have hm : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul (by push_cast; linarith) hln1_ge hln_pos.le hn1_pos.le
        linarith [one_div_le_one_div_of_le (mul_pos hn_pos hln_pos) hm]
      have hf_le : f n - f (n + 1) ≤ 2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ)) := by
        dsimp [f]
        have hnum_eq : 1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
            (Real.log ((n + 1 : ℕ) : ℝ) + (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) /
              ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          have hln1_ne : Real.log ((n : ℝ) + 1) ≠ 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add]; linarith
          field_simp [hn_pos.ne', hln_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith), hln1_ne]
          ring
        rw [hnum_eq]
        have htop : Real.log ((n + 1 : ℕ) : ℝ) +
            (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
            2 * Real.log ((n + 1 : ℕ) : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hln_diff hn_pos.le
          rw [mul_one_div_cancel hn_pos.ne'] at hm
          linarith
        have h1 : (Real.log ((n + 1 : ℕ) : ℝ) +
            (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
            (2 * Real.log ((n + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right htop (by positivity)
        have hcancel : (2 * Real.log ((n + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
            2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
          field_simp [(show Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 by linarith)]
        have h2 : 2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
            2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hln_ge (by positivity))
        exact (h1.trans_eq hcancel).trans h2
      have hpow_le : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have h1 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by push_cast; linarith) hn_pos.le
        have h2 : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
            (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (mul_pos hn_pos hn_pos) h1
        have h3 : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * (n : ℝ)) = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
          rw [← Real.rpow_sub hn_pos]
          congr 1; norm_num
        exact h2.trans_eq h3
      rw [abs_mul, abs_of_nonneg hf_nn]
      have hrt := hθ n hnA hnB.le
      calc |thetaRem n| * (f n - f (n + 1))
          ≤ (C * (n : ℝ) ^ (3 / 4 : ℝ)) * (2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ))) :=
            mul_le_mul hrt hf_le hf_nn (by positivity)
        _ = (2 * C / Real.log (A : ℝ)) * ((n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (2 * C / Real.log (A : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Ico A B, |thetaRem n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico A B,
            (2 * C / Real.log (A : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (2 * C / Real.log (A : ℝ)) * ∑ n ∈ Finset.Ico A B, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * C / Real.log (A : ℝ)) * (5 * (A : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_five_quarters_self_le (by lia) hAB) (by positivity)
      _ = (10 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
          rw [Real.rpow_neg hA_pos.le]; ring
  have hrearr :
      (∑ n ∈ Finset.Ioc A B, f n) +
        (thetaRem B * f B - thetaRem A * f A +
          ∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))) -
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) =
      (∑ n ∈ Finset.Ioc A B, f n - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))) +
        thetaRem B * f B + (-(thetaRem A * f A)) +
        ∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1)) := by ring
  rw [hrearr]
  have t1 := abs_add_le
    ((∑ n ∈ Finset.Ioc A B, f n - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))) +
      thetaRem B * f B + (-(thetaRem A * f A)))
    (∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1)))
  have t2 := abs_add_le
    ((∑ n ∈ Finset.Ioc A B, f n - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))) +
      thetaRem B * f B)
    (-(thetaRem A * f A))
  have t3 := abs_add_le
    (∑ n ∈ Finset.Ioc A B, f n - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)))
    (thetaRem B * f B)
  rw [abs_neg] at t2
  have hsum_c : C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
      C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
      (10 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) =
      (12 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by ring
  linarith

private lemma abs_log_log_floor_exp_sub_le {u : ℝ} (hu : 10 ≤ u) :
    |Real.log (Real.log (Nat.floor (Real.exp u) : ℝ)) - Real.log u| ≤
      2 / (u * Real.exp u) := by
  have heu_ge : (10000 : ℝ) ≤ Real.exp u := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans (((pow_le_pow_left₀ (by norm_num) he 10).trans_eq h2).trans (Real.exp_le_exp.mpr hu))
  set A : ℕ := Nat.floor (Real.exp u)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA_half : Real.exp u / 2 ≤ (A : ℝ) := by linarith
  have hlogA_le : Real.log (A : ℝ) ≤ u := by
    simpa [Real.log_exp] using Real.log_le_log hA_pos hA_le
  have hlogA_ge : u - 2 / Real.exp u ≤ Real.log (A : ℝ) := by
    have h1 : Real.log (Real.exp u) - Real.log (A : ℝ) = Real.log (Real.exp u / (A : ℝ)) :=
      (Real.log_div (Real.exp_pos u).ne' hA_pos.ne').symm
    have h2 : Real.log (Real.exp u / (A : ℝ)) ≤ Real.exp u / (A : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
    have h3 : Real.exp u / (A : ℝ) - 1 ≤ 2 / Real.exp u := by
      have hsub : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by
        field_simp [hA_pos.ne']
      rw [hsub]
      calc (Real.exp u - (A : ℝ)) / (A : ℝ)
          ≤ 1 / (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hA_pos.le
        _ ≤ 1 / (Real.exp u / 2) := one_div_le_one_div_of_le (by positivity) hA_half
        _ = 2 / Real.exp u := by ring
    rw [Real.log_exp] at h1
    linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := by
    have : 2 / Real.exp u ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; linarith
    linarith
  have hlogA_half : u / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / Real.exp u ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; linarith
    linarith
  have hll_le : Real.log (Real.log (A : ℝ)) ≤ Real.log u := Real.log_le_log hlogA_pos hlogA_le
  have hll_diff : Real.log u - Real.log (Real.log (A : ℝ)) ≤ 2 / (u * Real.exp u) := by
    have h1 : Real.log u - Real.log (Real.log (A : ℝ)) = Real.log (u / Real.log (A : ℝ)) :=
      (Real.log_div (by linarith) hlogA_pos.ne').symm
    have h2 : Real.log (u / Real.log (A : ℝ)) ≤ u / Real.log (A : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hlogA_pos)
    have h3 : u / Real.log (A : ℝ) - 1 = (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
      field_simp [hlogA_pos.ne']
    -- Actually `(u - log A) / log A ≤ (2 / exp u) / (u / 2) = 4 / (u * exp u)` — wait: `u - 1/A`:
    -- Even better: `log A ≥ (9/10) * u` since `2 / exp u ≤ 2 / 10000 ≤ u / 10`, and `1 / A ≤ 10 / (9 * exp u)`!
    have hlogA_tight : u - (10 / 9 : ℝ) / Real.exp u ≤ Real.log (A : ℝ) := by
      have h1' : Real.log (Real.exp u) - Real.log (A : ℝ) = Real.log (Real.exp u / (A : ℝ)) :=
        (Real.log_div (Real.exp_pos u).ne' hA_pos.ne').symm
      have h2' := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
      have hsub' : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by
        field_simp [hA_pos.ne']
      have hA9 : (9 / 10 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
      have h3' : (Real.exp u - (A : ℝ)) / (A : ℝ) ≤ (10 / 9 : ℝ) / Real.exp u := by
        calc (Real.exp u - (A : ℝ)) / (A : ℝ)
            ≤ 1 / (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hA_pos.le
          _ ≤ 1 / ((9 / 10 : ℝ) * Real.exp u) := one_div_le_one_div_of_le (by positivity) hA9
          _ = (10 / 9 : ℝ) / Real.exp u := by ring
      rw [Real.log_exp] at h1'; linarith
    have hlogA_9 : (9 / 10 : ℝ) * u ≤ Real.log (A : ℝ) := by
      have : (10 / 9 : ℝ) / Real.exp u ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; linarith
      linarith
    calc Real.log u - Real.log (Real.log (A : ℝ))
        ≤ (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := by rw [h1, ← h3]; exact h2
      _ ≤ ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hlogA_9
      _ = (100 / 81 : ℝ) / (u * Real.exp u) := by ring
      _ ≤ 2 / (u * Real.exp u) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Log-Bin Parametric Harmonic & Shifted Reciprocal Mass Enclosure**:
    assuming `|ϑ(n) - n| ≤ C * n^(3/4)` for all `n ≥ ⌊e^u⌋` (`u ≥ 10`, `u ≤ v`). -/
theorem abs_oddPrimeBinMass_sub_log_div_of_theta {u v C : ℝ}
    (hu : 10 ≤ u) (huv : u ≤ v) (hC : 0 ≤ C)
    (hθ : ∀ n : ℕ, Nat.floor (Real.exp u) ≤ n → n ≤ Nat.floor (Real.exp v) →
      |thetaRem n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) :
    |oddPrimeBinInvMass u v - Real.log (v / u)| ≤
        (13 * C + 1) / (Real.exp (u / 4) * u) ∧
      |oddPrimeBinMass u v - Real.log (v / u)| ≤
        (13 * C + 2) / (Real.exp (u / 4) * u) := by
  have heu_ge : (10000 : ℝ) ≤ Real.exp u := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans (((pow_le_pow_left₀ (by norm_num) he 10).trans_eq h2).trans (Real.exp_le_exp.mpr hu))
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA3 : 3 ≤ A := by
    have : (3 : ℝ) ≤ (A : ℝ) := by linarith
    exact_mod_cast this
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hbase := abs_sum_primesIoc_inv_sub_log_log_le hA3 hAB hC hθ
  have hinv_eq : oddPrimeBinInvMass u v = ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) := by
    unfold oddPrimeBinInvMass
    rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]
    rfl
  rw [← hinv_eq] at hbase
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hA_pos (by exact_mod_cast hAB)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  have hA_99 : (99 / 100 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
  have hlogA_95 : (95 / 100 : ℝ) * u ≤ Real.log (A : ℝ) := by
    have h1 : Real.log ((99 / 100 : ℝ) * Real.exp u) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by positivity) hA_99
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at h1
    have h99 : -(1 / 2 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)
      have hneg : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hAq_ge : (99 / 100 : ℝ) * Real.exp (u / 4) ≤ (A : ℝ) ^ (1 / 4 : ℝ) := by
    have hr : ((99 / 100 : ℝ) * Real.exp u) ^ (1 / 4 : ℝ) ≤ (A : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hA_99 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul,
      show u * (1 / 4 : ℝ) = u / 4 by ring] at hr
    have hc : (99 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ (1 / 4 : ℝ) := by
      refine rpow_le_of_pow_le_pgrid (n := 4) (by positivity) (by norm_num) ?_
      rw [← Real.rpow_natCast ((99 / 100 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans hr
  have hden_ge : (12 / 13 : ℝ) * (Real.exp (u / 4) * u) ≤ (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) := by
    have hm := mul_le_mul hAq_ge hlogA_95 (by positivity) (Real.rpow_nonneg hA_pos.le _)
    have hcoeff : (12 / 13 : ℝ) ≤ (99 / 100 : ℝ) * (95 / 100 : ℝ) := by norm_num
    nlinarith [Real.exp_pos (u / 4)]
  have h12C : (12 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤
      (13 * C) / (Real.exp (u / 4) * u) := by
    calc (12 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ))
        ≤ (12 * C) / ((12 / 13 : ℝ) * (Real.exp (u / 4) * u)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (13 * C) / (Real.exp (u / 4) * u) := by ring
  have hexp_q : 10 * Real.exp (u / 4) ≤ Real.exp u := by
    have h34 : (10 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * u) := by
      have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : (10 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
      have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      exact h7.trans (((pow_le_pow_left₀ (by norm_num) he 3).trans_eq he3).trans
        (Real.exp_le_exp.mpr (by linarith)))
    have hmul : Real.exp ((3 / 4 : ℝ) * u) * Real.exp (u / 4) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (u / 4)]
  have hsmall_A : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ (1 / 5 : ℝ) / (Real.exp (u / 4) * u) := by
    have hdenA : 5 * (Real.exp (u / 4) * u) ≤ (A : ℝ) * Real.log (A : ℝ) := by
      have hm := mul_le_mul hA_99 hlogA_95 (by positivity) hA_pos.le
      nlinarith [Real.exp_pos (u / 4)]
    calc 1 / ((A : ℝ) * Real.log (A : ℝ))
        ≤ 1 / (5 * (Real.exp (u / 4) * u)) := one_div_le_one_div_of_le (by positivity) hdenA
      _ = (1 / 5 : ℝ) / (Real.exp (u / 4) * u) := by ring
  have hll_u := abs_log_log_floor_exp_sub_le hu
  have hll_v := abs_log_log_floor_exp_sub_le (hu.trans huv)
  have hll_diff : |Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - Real.log (v / u)| ≤
      (2 / 5 : ℝ) / (Real.exp (u / 4) * u) := by
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne', Real.log_div (by linarith) (by linarith)]
    have heq : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - (Real.log v - Real.log u) =
        (Real.log (Real.log (B : ℝ)) - Real.log v) - (Real.log (Real.log (A : ℝ)) - Real.log u) := by ring
    rw [heq]
    have htri := abs_sub (Real.log (Real.log (B : ℝ)) - Real.log v)
      (Real.log (Real.log (A : ℝ)) - Real.log u)
    have hvu : 2 / (v * Real.exp v) ≤ 2 / (u * Real.exp u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul huv (Real.exp_le_exp.mpr huv) (Real.exp_pos u).le (by linarith))
    have h4 : 4 / (u * Real.exp u) ≤ (2 / 5 : ℝ) / (Real.exp (u / 4) * u) := by
      have hden4 : 10 * (Real.exp (u / 4) * u) ≤ u * Real.exp u := by nlinarith
      calc 4 / (u * Real.exp u)
          ≤ 4 / (10 * (Real.exp (u / 4) * u)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden4
        _ = (2 / 5 : ℝ) / (Real.exp (u / 4) * u) := by ring
    change |Real.log (Real.log (A : ℝ)) - Real.log u| ≤ 2 / (u * Real.exp u) at hll_u
    change |Real.log (Real.log (B : ℝ)) - Real.log v| ≤ 2 / (v * Real.exp v) at hll_v
    have h22 : 2 / (u * Real.exp u) + 2 / (u * Real.exp u) = 4 / (u * Real.exp u) := by ring
    linarith
  have hinv_bd : |oddPrimeBinInvMass u v - Real.log (v / u)| ≤
      (13 * C + 1) / (Real.exp (u / 4) * u) := by
    have htri := abs_add_le
      (oddPrimeBinInvMass u v - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)))
      (Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - Real.log (v / u))
    rw [sub_add_sub_cancel] at htri
    have hadd : (13 * C) / (Real.exp (u / 4) * u) + (1 / 5 : ℝ) / (Real.exp (u / 4) * u) +
        (2 / 5 : ℝ) / (Real.exp (u / 4) * u) ≤ (13 * C + 1) / (Real.exp (u / 4) * u) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨hinv_bd, ?_⟩
  have hsq_le : oddPrimeBinSquareMass u v ≤ 1 / (Real.exp (u / 4) * u) := by
    have h1 := oddPrimeBinSquareMass_le_inv_floor (by linarith) huv
    have h2 : 1 / (A : ℝ) - 1 / (B : ℝ) ≤ 1 / (A : ℝ) := by
      have : 0 ≤ 1 / (B : ℝ) := by positivity
      linarith
    have h3 : Real.exp (u / 4) * u ≤ (A : ℝ) := by
      -- Since `u ≤ 4 * exp(u/4)` and `exp(u/4)^3 = exp(3u/4)` -> `u * exp(u/4) ≤ 4 * exp(u/2) ≤ 0.99 * exp(u)` for `u ≥ 10`!
      have hu_le : u ≤ 4 * Real.exp (u / 4) := by
        linarith [Real.add_one_le_exp (u / 4)]
      have heu2 : 5 * Real.exp (u / 2) ≤ (99 / 100 : ℝ) * Real.exp u := by
        have he5 : (10 : ℝ) ≤ Real.exp (u / 2) := by
          have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h5 : (10 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (5 : ℕ) := by norm_num
          have he5' : (Real.exp 1) ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
          exact h5.trans (((pow_le_pow_left₀ (by norm_num) he 5).trans_eq he5').trans
            (Real.exp_le_exp.mpr (by linarith)))
        have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (u / 2)]
      have hsq4 : Real.exp (u / 4) * Real.exp (u / 4) = Real.exp (u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (u / 4)]
    exact (h1.trans h2).trans (one_div_le_one_div_of_le (by positivity) h3)
  have hdiff : oddPrimeBinMass u v - Real.log (v / u) =
      (oddPrimeBinInvMass u v - Real.log (v / u)) + oddPrimeBinSquareMass u v := by
    linarith [oddPrimeBinMass_sub_invMass_eq_squareMass u v]
  rw [hdiff]
  have htri := abs_add_le (oddPrimeBinInvMass u v - Real.log (v / u)) (oddPrimeBinSquareMass u v)
  rw [abs_of_nonneg (oddPrimeBinSquareMass_nonneg u v)] at htri
  have hadd : (13 * C + 1) / (Real.exp (u / 4) * u) + 1 / (Real.exp (u / 4) * u) =
      (13 * C + 2) / (Real.exp (u / 4) * u) := by ring
  linarith

/-- **GRH Reciprocal Prime Mass Enclosure (`H(u, v)` & `∑ 1/(p-1)`) on `u ≥ 47` (`e^47 > 10^20`)**. -/
theorem abs_oddPrimeBinMass_sub_log_div_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    |oddPrimeBinInvMass u v - Real.log (v / u)| ≤ 521 / (Real.exp (u / 4) * u) ∧
      |oddPrimeBinMass u v - Real.log (v / u)| ≤ 522 / (Real.exp (u / 4) * u) := by
  have h47 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ Real.exp 47 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ (2718281 / 1000000 : ℝ) ^ (47 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (47 : ℕ) = Real.exp 47 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 47).trans_eq h2)
  have h := abs_oddPrimeBinMass_sub_log_div_of_theta (C := 40) (by linarith) huv (by norm_num)
    fun n hnA _ => by
      have hA_ge : (10 : ℝ) ^ (20 : ℕ) ≤ (Nat.floor (Real.exp u) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.exp u)
        have hexp := Real.exp_le_exp.mpr hu
        linarith
      have hn_ge : (10 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := hA_ge.trans (by exact_mod_cast hnA)
      exact abs_chebyshev_theta_sub_le_of_grh hGRH hn_ge
  norm_num at h
  exact h

/-- **GRH Reciprocal Prime Mass Enclosure (`H(u, v)` & `∑ 1/(p-1)`) on `u ≥ 28` (`e^28 > 10^12`)**. -/
theorem abs_oddPrimeBinMass_sub_log_div_of_grh_mid
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 28 ≤ u) (huv : u ≤ v) :
    |oddPrimeBinInvMass u v - Real.log (v / u)| ≤ 586 / (Real.exp (u / 4) * u) ∧
      |oddPrimeBinMass u v - Real.log (v / u)| ≤ 587 / (Real.exp (u / 4) * u) := by
  have h28 : (10 : ℝ) ^ (12 : ℕ) + 1 ≤ Real.exp 28 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (12 : ℕ) + 1 ≤ (2718281 / 1000000 : ℝ) ^ (28 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (28 : ℕ) = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 28).trans_eq h2)
  have h := abs_oddPrimeBinMass_sub_log_div_of_theta (C := 45) (by linarith) huv (by norm_num)
    fun n hnA _ => by
      have hA_ge : (10 : ℝ) ^ (12 : ℕ) ≤ (Nat.floor (Real.exp u) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.exp u)
        have hexp := Real.exp_le_exp.mpr hu
        linarith
      have hn_ge : (10 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := hA_ge.trans (by exact_mod_cast hnA)
      exact abs_chebyshev_theta_sub_le_of_grh_ten_pow_12 hGRH hn_ge
  norm_num at h
  exact h

/-! ### Part 4C: Inverse-Log Weighted Prime Sum (`invLogPrimeSum`) Enclosure -/

private lemma sum_Ioc_inv_mul_log_sq_bounds {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) - 1 / ((A : ℝ) * Real.log (A : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ 2) ∧
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ 2) ≤
        1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let F : ℝ → ℝ := fun t => -(1 / Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun u => (Real.log u)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t := h1.inv hlt_pos.ne'
    have h3 : HasDerivAt (fun u => -(Real.log u)⁻¹) (-(-(t⁻¹) / Real.log t ^ 2)) t := h2.neg
    have hFeq : F = fun u => -(Real.log u)⁻¹ := by ext u; simp [F, one_div]
    rw [hFeq]
    refine h3.congr_deriv ?_
    field_simp [ht0, hlt_pos.ne']
  have hmvt : ∀ k : ℕ, 2 ≤ k →
      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ 2) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ∧
        F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ≤ 1 / ((k : ℝ) * Real.log (k : ℝ) ^ 2) := by
    intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn F (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht =>
      (hderiv t (hkR.trans ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt F (1 / (t * Real.log t ^ 2)) t :=
      fun t ht => hderiv t (hkR.trans ht.1.le)
    obtain ⟨c, ⟨hck, hck1⟩, hc⟩ := exists_hasDerivAt_eq_slope F
      (fun t => 1 / (t * Real.log t ^ 2)) hlt hcont hdiff
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith)
    have hm1 : (k : ℝ) * Real.log (k : ℝ) ^ 2 ≤ c * Real.log c ^ 2 :=
      mul_le_mul hck.le (pow_le_pow_left₀ hlogk.le (Real.log_le_log (by linarith) hck.le) 2)
        (sq_nonneg _) (by linarith)
    have hm2 : c * Real.log c ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul hck1.le (pow_le_pow_left₀ hlogc.le (Real.log_le_log (by linarith) hck1.le) 2)
        (sq_nonneg _) (by linarith)
    rw [← hc]
    exact ⟨one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos hlogc)) hm2,
      one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos hlogk)) hm1⟩
  have htele : ∑ k ∈ Finset.Ico A B, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) =
      1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    rw [h1]; dsimp [F]; ring
  have hshift_sum : ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ 2) =
      ∑ k ∈ Finset.Ico A B, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq; have h1 := (Finset.mem_Ioc.mp hn₁).1; have h2 := (Finset.mem_Ioc.mp hn₂).1; lia
    · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro n hn; have hn1 := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by lia)]
  constructor
  · have hle1 : 1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) ≤
        ∑ k ∈ Finset.Ico A B, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) ^ 2) := by
      rw [← htele]
      exact Finset.sum_le_sum fun k hk => (hmvt k (by have := (Finset.mem_Ico.mp hk).1; lia)).2
    have hdiff_eq : (∑ k ∈ Finset.Ico A B, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) ^ 2)) -
        (∑ k ∈ Finset.Ico A B, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ 2)) =
        1 / ((A : ℝ) * Real.log (A : ℝ) ^ 2) - 1 / ((B : ℝ) * Real.log (B : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range]
      have h1 := Finset.sum_range_sub'
        (fun j : ℕ => (1 : ℝ) / (((A + j : ℕ) : ℝ) * Real.log ((A + j : ℕ) : ℝ) ^ 2)) (B - A)
      simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
      exact h1
    rw [hshift_sum]
    have hb_nn : 0 ≤ 1 / ((B : ℝ) * Real.log (B : ℝ) ^ 2) := by positivity
    linarith
  · rw [hshift_sum, ← htele]
    exact Finset.sum_le_sum fun k hk => (hmvt k (by have := (Finset.mem_Ico.mp hk).1; lia)).1

/-- **Parametric Inverse-Log Prime Sum Enclosure (`∑_{p ∈ (A, B]} 1 / (p * log p)`)** from `|Rθ n| ≤ C * n^(3/4)`. -/
theorem abs_sum_primesIoc_invLog_sub_le {A B : ℕ} {C : ℝ}
    (hA : 3 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C)
    (hθ : ∀ n : ℕ, A ≤ n → n ≤ B → |thetaRem n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) :
    |∑ p ∈ primesIoc A B, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) -
        (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))| ≤
      (17 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) +
        1 / ((A : ℝ) * Real.log (A : ℝ) ^ 2) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlogA_ge1 : 1 ≤ Real.log (A : ℝ) := by
    have : Real.exp 1 ≤ (A : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hA_pos).mpr this
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos hBR)
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2)
  have hlhs : ∑ p ∈ primesIoc A B, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ primesIoc A B, Real.log (p : ℝ) * f p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpA : (3 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast (show 3 < p by lia)
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp [f]; field_simp [hlp]
  rw [hlhs, sum_primesIoc_log_mul_eq f (by lia) hAB]
  have hmain := sum_Ioc_inv_mul_log_sq_bounds hA hAB
  have hmain_err : |∑ n ∈ Finset.Ioc A B, f n - (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))| ≤
      1 / ((A : ℝ) * Real.log (A : ℝ) ^ 2) := by
    rw [abs_le]; constructor <;> linarith [hmain.1, hmain.2]
  have hbA : |thetaRem A * f A| ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity : 0 < f A)]
    have hpow : (A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ) = 1 / (A : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = (A : ℝ) := by
        rw [← Real.rpow_add hA_pos]; norm_num
      field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)).ne']; linarith
    calc |thetaRem A| * f A
        ≤ (C * (A : ℝ) ^ (3 / 4 : ℝ)) * f A := mul_le_mul_of_nonneg_right (hθ A le_rfl hAB) (by dsimp [f]; positivity)
      _ = C * ((A : ℝ) ^ (3 / 4 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) ^ 2 := by dsimp [f]; ring
      _ = C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by rw [hpow]; ring
  have hbB : |thetaRem B * f B| ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity : 0 < f B)]
    have hpow : (B : ℝ) ^ (3 / 4 : ℝ) / (B : ℝ) = 1 / (B : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) := by
        rw [← Real.rpow_add hB_pos]; norm_num
      field_simp [hB_pos.ne', (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)).ne']; linarith
    have hden : (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2 ≤
        (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) ^ 2 :=
      mul_le_mul (Real.rpow_le_rpow hA_pos.le hBR (by norm_num))
        (pow_le_pow_left₀ hlogA_pos.le (Real.log_le_log hA_pos hBR) 2)
        (sq_nonneg _) (Real.rpow_nonneg hB_pos.le _)
    calc |thetaRem B| * f B
        ≤ (C * (B : ℝ) ^ (3 / 4 : ℝ)) * f B := mul_le_mul_of_nonneg_right (hθ B hAB le_rfl) (by dsimp [f]; positivity)
      _ = C * ((B : ℝ) ^ (3 / 4 : ℝ) / (B : ℝ)) / Real.log (B : ℝ) ^ 2 := by dsimp [f]; ring
      _ = C / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) ^ 2) := by rw [hpow]; ring
      _ ≤ C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hC (by positivity) hden
  have hsum_err : |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))| ≤
      (15 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by
    have hstep : ∀ n ∈ Finset.Ico A B,
        |thetaRem n * (f n - f (n + 1))| ≤
          (3 * C / Real.log (A : ℝ) ^ 2) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hnA, hnB⟩
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by lia)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hln_ge : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast hnA)
      have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogA_pos hln_ge
      have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by push_cast; linarith)
      have hln1_ge1 : 1 ≤ Real.log ((n + 1 : ℕ) : ℝ) := hlogA_ge1.trans (hln_ge.trans hln1_ge)
      have hln_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
        have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']; ring
        linarith
      have hf_nn : 0 ≤ f n - f (n + 1) := by
        dsimp [f]
        have hm : (n : ℝ) * Real.log (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul (by push_cast; linarith) (pow_le_pow_left₀ hln_pos.le hln1_ge 2)
            (sq_nonneg _) hn1_pos.le
        linarith [one_div_le_one_div_of_le (by positivity) hm]
      have hf_le : f n - f (n + 1) ≤ 3 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ) ^ 2) := by
        dsimp [f]
        have hnum_eq : 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) =
            (Real.log ((n + 1 : ℕ) : ℝ) ^ 2 +
              (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
                (Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n : ℝ))) /
              ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) := by
          push_cast
          have hln1_ne : Real.log ((n : ℝ) + 1) ≠ 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add]; linarith
          field_simp [hn_pos.ne', hln_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith), hln1_ne]
          ring
        rw [hnum_eq]
        have htop : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 +
            (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
              (Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n : ℝ)) ≤
            3 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hln_diff hn_pos.le
          rw [mul_one_div_cancel hn_pos.ne'] at hm
          have hsum_le : Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n : ℝ) ≤
              2 * Real.log ((n + 1 : ℕ) : ℝ) := by linarith
          have hsq1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) ^ 2 := by
            nlinarith
          nlinarith
        have h1 : (Real.log ((n + 1 : ℕ) : ℝ) ^ 2 +
            (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
              (Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n : ℝ))) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) ≤
            (3 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right htop (by positivity)
        have hcancel : (3 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) =
            3 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2) := by
          field_simp [(show Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 by linarith)]
        have h2 : 3 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 2) ≤
            3 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogA_pos.le hln_ge 2) (by positivity))
        exact (h1.trans_eq hcancel).trans h2
      have hpow_le : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have h1 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by push_cast; linarith) hn_pos.le
        have h2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le (3 / 4 : ℝ))
          (mul_pos hn_pos hn_pos) h1
        have h3 : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * (n : ℝ)) = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
          rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
        exact h2.trans_eq h3
      rw [abs_mul, abs_of_nonneg hf_nn]
      calc |thetaRem n| * (f n - f (n + 1))
          ≤ (C * (n : ℝ) ^ (3 / 4 : ℝ)) * (3 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (A : ℝ) ^ 2)) :=
            mul_le_mul (hθ n hnA hnB.le) hf_le hf_nn (by positivity)
        _ = (3 * C / Real.log (A : ℝ) ^ 2) * ((n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (3 * C / Real.log (A : ℝ) ^ 2) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Ico A B, |thetaRem n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico A B,
            (3 * C / Real.log (A : ℝ) ^ 2) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := Finset.sum_le_sum hstep
      _ = (3 * C / Real.log (A : ℝ) ^ 2) * ∑ n ∈ Finset.Ico A B, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * C / Real.log (A : ℝ) ^ 2) * (5 * (A : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_five_quarters_self_le (by lia) hAB) (by positivity)
      _ = (15 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by
          rw [Real.rpow_neg hA_pos.le]; ring
  have hrearr :
      (∑ n ∈ Finset.Ioc A B, f n) +
        (thetaRem B * f B - thetaRem A * f A +
          ∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))) -
        (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) =
      (∑ n ∈ Finset.Ioc A B, f n - (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))) +
        thetaRem B * f B + (-(thetaRem A * f A)) +
        ∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1)) := by ring
  rw [hrearr]
  have t1 := abs_add_le
    ((∑ n ∈ Finset.Ioc A B, f n - (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))) +
      thetaRem B * f B + (-(thetaRem A * f A)))
    (∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1)))
  have t2 := abs_add_le
    ((∑ n ∈ Finset.Ioc A B, f n - (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))) +
      thetaRem B * f B)
    (-(thetaRem A * f A))
  have t3 := abs_add_le
    (∑ n ∈ Finset.Ioc A B, f n - (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)))
    (thetaRem B * f B)
  rw [abs_neg] at t2
  have hsum_c : C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) +
      C / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) +
      (15 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) =
      (17 * C) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ^ 2) := by ring
  linarith

/-! ### Part 4D: Prime-Power Moments `∑ p^k` & `normalizedPrimePowerMoment` Enclosure -/

private lemma pow_div_log_mono {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x ^ k / Real.log x ≤ y ^ k / Real.log y := by
  have hx_pos : 0 < x := by linarith
  have hmono : MonotoneOn (fun t : ℝ => t ^ k / Real.log t) (Set.Icc x y) := by
    have hderiv : ∀ t ∈ Set.Icc x y,
        HasDerivAt (fun u : ℝ => u ^ k / Real.log u)
          (((k : ℝ) * t ^ (k - 1) * Real.log t - t ^ k * t⁻¹) / Real.log t ^ 2) t := by
      intro t ht
      have ht3 : 3 ≤ t := hx.trans ht.1
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      exact (hasDerivAt_pow k t).div (Real.hasDerivAt_log (by linarith)) hlt_pos.ne'
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht3 : 3 ≤ t := hx.trans (interior_subset ht).1
    have ht_pos : 0 < t := by linarith
    have hlog_ge1 : 1 ≤ Real.log t :=
      (Real.le_log_iff_exp_le ht_pos).mpr (by linarith [Real.exp_one_lt_d9])
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have htk : t ^ k * t⁻¹ = t ^ (k - 1) := by
      have h1 : t ^ k = t ^ (k - 1) * t := by
        conv_lhs => rw [show k = (k - 1) + 1 by lia, pow_succ]
      rw [h1]; field_simp [ht_pos.ne']
    rw [htk]
    refine div_nonneg ?_ (sq_nonneg _)
    have hpow_nn : 0 ≤ t ^ (k - 1) := pow_nonneg ht_pos.le _
    have hkl : 1 ≤ (k : ℝ) * Real.log t := by nlinarith
    nlinarith
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- **Parametric Abel-Summation Prime-Power Moment Enclosure (`∑_{p ∈ (A, B]} p^k`)**:
    for `k ≥ 1`, `3 ≤ A ≤ B`, and `|ϑ(n) - n| ≤ C * n^(3/4)` on `[A, B]`. -/
theorem abs_sum_primesIoc_pow_sub_le {k A B : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hA : 3 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C)
    (hθ : ∀ n : ℕ, A ≤ n → n ≤ B → |thetaRem n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) :
    |∑ p ∈ primesIoc A B, (p : ℝ) ^ k -
        ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ)| ≤
      2 * C * (B : ℝ) ^ (3 / 4 : ℝ) * ((B : ℝ) ^ k / Real.log (B : ℝ)) +
        C * (A : ℝ) ^ (3 / 4 : ℝ) * ((A : ℝ) ^ k / Real.log (A : ℝ)) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ k / Real.log (n : ℝ)
  have hlhs : ∑ p ∈ primesIoc A B, (p : ℝ) ^ k =
      ∑ p ∈ primesIoc A B, Real.log (p : ℝ) * f p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpA : (3 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast (show 3 < p by lia)
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp [f]; field_simp [hlp]
  rw [hlhs, sum_primesIoc_log_mul_eq f (by lia) hAB, add_sub_cancel_left]
  have hf_inc : ∀ n ∈ Finset.Ico A B, f n ≤ f (n + 1) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by have := (Finset.mem_Ico.mp hn).1; lia)
    exact pow_div_log_mono hk hn3 (by push_cast; linarith)
  have hsum_bd : |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))| ≤
      C * (B : ℝ) ^ (3 / 4 : ℝ) * (f B - f A) := by
    calc |∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Ico A B, |thetaRem n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico A B, C * (B : ℝ) ^ (3 / 4 : ℝ) * (f (n + 1) - f n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rcases Finset.mem_Ico.mp hn with ⟨hnA, hnB⟩
          have hfn : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hf_inc n hn)
          rw [abs_mul, show |f n - f (n + 1)| = f (n + 1) - f n by rw [abs_sub_comm, abs_of_nonneg hfn]]
          have hr : |thetaRem n| ≤ C * (B : ℝ) ^ (3 / 4 : ℝ) :=
            (hθ n hnA hnB.le).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnB.le) (by norm_num)) hC)
          exact mul_le_mul_of_nonneg_right hr hfn
      _ = C * (B : ℝ) ^ (3 / 4 : ℝ) * ∑ n ∈ Finset.Ico A B, (f (n + 1) - f n) := by
          rw [← Finset.mul_sum]
      _ = C * (B : ℝ) ^ (3 / 4 : ℝ) * (f B - f A) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have h1 := Finset.sum_range_sub (fun j : ℕ => f (A + j)) (B - A)
          simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
          rw [h1]
  have hfA_nn : 0 ≤ f A := by dsimp [f]; positivity
  have hfB_nn : 0 ≤ f B := by dsimp [f]; positivity
  have hbA : |thetaRem A * f A| ≤ C * (A : ℝ) ^ (3 / 4 : ℝ) * f A := by
    rw [abs_mul, abs_of_nonneg hfA_nn]
    exact mul_le_mul_of_nonneg_right (hθ A le_rfl hAB) hfA_nn
  have hbB : |thetaRem B * f B| ≤ C * (B : ℝ) ^ (3 / 4 : ℝ) * f B := by
    rw [abs_mul, abs_of_nonneg hfB_nn]
    exact mul_le_mul_of_nonneg_right (hθ B hAB le_rfl) hfB_nn
  have hf_sub_le : f B - f A ≤ f B := by linarith
  have htri1 := abs_add_le (thetaRem B * f B - thetaRem A * f A)
    (∑ n ∈ Finset.Ico A B, thetaRem n * (f n - f (n + 1)))
  have htri2 := abs_sub (thetaRem B * f B) (thetaRem A * f A)
  have hmul_le : C * (B : ℝ) ^ (3 / 4 : ℝ) * (f B - f A) ≤ C * (B : ℝ) ^ (3 / 4 : ℝ) * f B :=
    mul_le_mul_of_nonneg_left hf_sub_le (by positivity)
  linarith

/-- Explicit 3-term asymptotic antiderivative lower/upper comparison for `∑_{n ∈ (A, B]} n^k / log n`,
    matching `normalized_prime_power` in `verify_42p83_to_661.py` (`(1 + 1/d + 2/d^2 + {6,8}/d^3) / d`). -/
noncomputable def primePowerAsymp (k : ℕ) (c3 : ℝ) (t : ℝ) : ℝ :=
  let d := ((k : ℝ) + 1) * Real.log t
  t ^ (k + 1) * ((1 + 1 / d + 2 / d ^ 2 + c3 / d ^ 3) / d)

private lemma hasDerivAt_primePowerAsymp {k : ℕ} (c3 : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (primePowerAsymp k c3)
      ((t ^ k / Real.log t) *
        (1 + (c3 - 6) / (((k : ℝ) + 1) * Real.log t) ^ 3 -
          (4 * c3) / (((k : ℝ) + 1) * Real.log t) ^ 4)) t := by
  have ht_pos : 0 < t := by linarith
  have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set d : ℝ → ℝ := fun u => ((k : ℝ) + 1) * Real.log u
  have hd_pos : 0 < d t := mul_pos hk1_pos hlt_pos
  have hd_deriv : HasDerivAt d (((k : ℝ) + 1) / t) t := by
    have h1 := (Real.hasDerivAt_log ht_pos.ne').const_mul ((k : ℝ) + 1)
    simpa [d, div_eq_mul_inv] using h1
  have hterm_deriv : ∀ (m : ℕ), HasDerivAt (fun u : ℝ => u ^ (k + 1) / d u ^ m)
      ((((k : ℝ) + 1) * t ^ k * d t ^ m -
          t ^ (k + 1) * ((m : ℝ) * d t ^ (m - 1) * (((k : ℝ) + 1) / t))) / (d t ^ m) ^ 2) t := by
    intro m
    have hnum : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) t
    have hden : HasDerivAt (fun u : ℝ => d u ^ m)
        ((m : ℝ) * d t ^ (m - 1) * (((k : ℝ) + 1) / t)) t :=
      (hasDerivAt_pow m (d t)).comp t hd_deriv
    exact hnum.div hden (pow_ne_zero m hd_pos.ne')
  have hfun_eq : primePowerAsymp k c3 = fun u : ℝ =>
      u ^ (k + 1) / d u ^ 1 + u ^ (k + 1) / d u ^ 2 +
        2 * (u ^ (k + 1) / d u ^ 3) + c3 * (u ^ (k + 1) / d u ^ 4) := by
    ext u
    unfold primePowerAsymp
    dsimp [d]
    set x : ℝ := ((k : ℝ) + 1) * Real.log u
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hx]
  rw [hfun_eq]
  have hsum := (((hterm_deriv 1).add (hterm_deriv 2)).add
    ((hterm_deriv 3).const_mul 2)).add ((hterm_deriv 4).const_mul c3)
  refine hsum.congr_deriv ?_
  have hd_ne : d t ≠ 0 := hd_pos.ne'
  have hpow_succ : t ^ (k + 1) = t ^ k * t := pow_succ t k
  rw [hpow_succ]
  dsimp [d] at hd_ne ⊢
  field_simp [ht_pos.ne', hlt_pos.ne', hk1_pos.ne']
  ring

/-- Two-sided asymptotic bounds for `∑_{n ∈ (A, B]} n^k / log n` (`k ≥ 1`, `e^8 ≤ A ≤ B`). -/
theorem sum_Ioc_pow_div_log_bounds {k A B : ℕ} (hk : 1 ≤ k)
    (hA : Real.exp 8 ≤ (A : ℝ)) (hAB : A ≤ B) :
    (primePowerAsymp k 6 (B : ℝ) - primePowerAsymp k 6 (A : ℝ)) -
        ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ)) ≤
        ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) ∧
      ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) ≤
        (primePowerAsymp k 8 (B : ℝ) - primePowerAsymp k 8 (A : ℝ)) +
          ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ)) := by
  have he8 : (2000 : ℝ) ≤ Real.exp 8 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (2000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (8 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (8 : ℕ) = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 8).trans_eq h2)
  have hA3 : (3 : ℝ) ≤ (A : ℝ) := by linarith
  have hstep_lo : ∀ n : ℕ, A ≤ n →
      primePowerAsymp k 6 ((n + 1 : ℕ) : ℝ) - primePowerAsymp k 6 (n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ k / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hnR : (3 : ℝ) ≤ (n : ℝ) := hA3.trans (by exact_mod_cast hn)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (primePowerAsymp k 6) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun t ht => (hasDerivAt_primePowerAsymp 6 (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hcn, hcn1⟩, hc⟩ := exists_hasDerivAt_eq_slope (primePowerAsymp k 6) _ hlt hcont
      (fun t ht => hasDerivAt_primePowerAsymp 6 (by linarith [ht.1]))
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    rw [← hc]
    have hc3 : 3 ≤ c := by linarith
    have hlc_pos : 0 < Real.log c := Real.log_pos (by linarith)
    have hfac_le1 : 1 + (6 - 6) / (((k : ℝ) + 1) * Real.log c) ^ 3 -
        (4 * 6) / (((k : ℝ) + 1) * Real.log c) ^ 4 ≤ 1 := by
      have : 0 ≤ (4 * 6 : ℝ) / (((k : ℝ) + 1) * Real.log c) ^ 4 := by positivity
      rw [sub_self, zero_div, add_zero]
      linarith
    have h1 : (c ^ k / Real.log c) * (1 + (6 - 6) / (((k : ℝ) + 1) * Real.log c) ^ 3 -
        (4 * 6) / (((k : ℝ) + 1) * Real.log c) ^ 4) ≤ c ^ k / Real.log c := by
      simpa using mul_le_mul_of_nonneg_left hfac_le1
        (div_nonneg (pow_nonneg (by linarith) k) hlc_pos.le)
    exact h1.trans (pow_div_log_mono hk hc3 hcn1.le)
  have hstep_hi : ∀ n : ℕ, A ≤ n →
      (n : ℝ) ^ k / Real.log (n : ℝ) ≤
        primePowerAsymp k 8 ((n + 1 : ℕ) : ℝ) - primePowerAsymp k 8 (n : ℝ) := by
    intro n hn
    have hnA : Real.exp 8 ≤ (n : ℝ) := hA.trans (by exact_mod_cast hn)
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by linarith
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (primePowerAsymp k 8) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun t ht => (hasDerivAt_primePowerAsymp 8 (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hcn, hcn1⟩, hc⟩ := exists_hasDerivAt_eq_slope (primePowerAsymp k 8) _ hlt hcont
      (fun t ht => hasDerivAt_primePowerAsymp 8 (by linarith [ht.1]))
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    rw [← hc]
    have hc_ge : Real.exp 8 ≤ c := hnA.trans hcn.le
    have hlc_ge8 : 8 ≤ Real.log c := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 8) hc_ge
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by lia)
    set d : ℝ := ((k : ℝ) + 1) * Real.log c
    have hd16 : 16 ≤ d := by dsimp [d]; nlinarith
    have hfac_ge1 : 1 ≤ 1 + (8 - 6) / d ^ 3 - (4 * 8) / d ^ 4 := by
      have hdiff : (8 - 6 : ℝ) / d ^ 3 - (4 * 8 : ℝ) / d ^ 4 = (2 * d - 32) / d ^ 4 := by
        field_simp [(show d ≠ 0 by linarith)]; ring
      have hnn : 0 ≤ (2 * d - 32) / d ^ 4 := div_nonneg (by linarith) (by positivity)
      linarith
    have h1 : (n : ℝ) ^ k / Real.log (n : ℝ) ≤ c ^ k / Real.log c :=
      pow_div_log_mono hk hnR hcn.le
    have h2 : c ^ k / Real.log c ≤ (c ^ k / Real.log c) * (1 + (8 - 6) / d ^ 3 - (4 * 8) / d ^ 4) := by
      simpa using mul_le_mul_of_nonneg_left hfac_ge1
        (div_nonneg (pow_nonneg (by linarith) k) (by linarith))
    exact h1.trans h2
  have hshift_sum : ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) =
      ∑ j ∈ Finset.Ico A B, ((j + 1 : ℕ) : ℝ) ^ k / Real.log ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq; have h1 := (Finset.mem_Ioc.mp hn₁).1; have h2 := (Finset.mem_Ioc.mp hn₂).1; lia
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro n hn; have h1 := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by lia)]
  have htele_c : ∀ c3 : ℝ, ∑ j ∈ Finset.Ico A B,
      (primePowerAsymp k c3 ((j + 1 : ℕ) : ℝ) - primePowerAsymp k c3 (j : ℝ)) =
      primePowerAsymp k c3 (B : ℝ) - primePowerAsymp k c3 (A : ℝ) := by
    intro c3
    rw [Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun i : ℕ => primePowerAsymp k c3 ((A + i : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    exact h1
  have hdiff_f : (∑ j ∈ Finset.Ico A B, ((j + 1 : ℕ) : ℝ) ^ k / Real.log ((j + 1 : ℕ) : ℝ)) -
      (∑ j ∈ Finset.Ico A B, (j : ℝ) ^ k / Real.log (j : ℝ)) =
      (B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub
      (fun i : ℕ => ((A + i : ℕ) : ℝ) ^ k / Real.log ((A + i : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    exact h1
  constructor
  · rw [hshift_sum]
    have hle := Finset.sum_le_sum (s := Finset.Ico A B) fun j hj => hstep_lo j (Finset.mem_Ico.mp hj).1
    rw [htele_c 6] at hle
    have hsub_nn : 0 ≤ (B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ) :=
      sub_nonneg.mpr (pow_div_log_mono hk hA3 (by exact_mod_cast hAB))
    linarith
  · rw [hshift_sum]
    have hle := Finset.sum_le_sum (s := Finset.Ico A B) fun j hj => hstep_hi j (Finset.mem_Ico.mp hj).1
    rw [htele_c 8] at hle
    linarith

/-- **GRH Prime-Power Bin Moment Enclosure (`oddPrimeBinPowerMoment k u v`, `u ≥ 47`)**. -/
theorem oddPrimeBinPowerMoment_bounds_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {k : ℕ} (hk : 1 ≤ k)
    {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let A := Nat.floor (Real.exp u)
    let B := Nat.floor (Real.exp v)
    let err := 80 * (B : ℝ) ^ (3 / 4 : ℝ) * ((B : ℝ) ^ k / Real.log (B : ℝ)) +
      40 * (A : ℝ) ^ (3 / 4 : ℝ) * ((A : ℝ) ^ k / Real.log (A : ℝ)) +
      ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ))
    (primePowerAsymp k 6 (B : ℝ) - primePowerAsymp k 6 (A : ℝ)) - err ≤
        oddPrimeBinPowerMoment k u v ∧
      oddPrimeBinPowerMoment k u v ≤
        (primePowerAsymp k 8 (B : ℝ) - primePowerAsymp k 8 (A : ℝ)) + err := by
  intro A B err
  have h47 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ Real.exp 47 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ (2718281 / 1000000 : ℝ) ^ (47 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (47 : ℕ) = Real.exp 47 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 47).trans_eq h2)
  have hA_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp u)
    have hexp := Real.exp_le_exp.mpr hu
    linarith
  have hA3 : 3 ≤ A := by
    have : (3 : ℝ) ≤ (A : ℝ) := by linarith
    exact_mod_cast this
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hAe8 : Real.exp 8 ≤ (A : ℝ) := by
    have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 8 ≤ (27183 / 10000 : ℝ) ^ (8 : ℕ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he 8
    linarith [show ((27183 / 10000 : ℝ) ^ (8 : ℕ)) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num]
  have heq : oddPrimeBinPowerMoment k u v = ∑ p ∈ primesIoc A B, (p : ℝ) ^ k := by
    unfold oddPrimeBinPowerMoment
    rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]
    rfl
  rw [heq]
  have habel := abs_le.mp (abs_sum_primesIoc_pow_sub_le hk hA3 hAB (by norm_num : (0 : ℝ) ≤ 40)
    fun n hnA _ => abs_chebyshev_theta_sub_le_of_grh hGRH (hA_ge20.trans (by exact_mod_cast hnA)))
  have hasymp := sum_Ioc_pow_div_log_bounds hk hAe8 hAB
  dsimp [err]
  constructor <;> linarith [habel.1, habel.2, hasymp.1, hasymp.2]

/-! ### Part 4E: Survival Product `oddPrimeBinSurvival` & `survivalVN` GRH Enclosures -/

/-- **GRH Two-Sided Bin Survival Enclosure (`oddPrimeBinSurvival u v`, `u ≥ 47`)**:
    encloses `∏_{p ∈ (e^u, e^v]} (1 - 1 / (p - 1))` directly from `UpstreamGRHPremise`. -/
theorem oddPrimeBinSurvival_bounds_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let err := 522 / (Real.exp (u / 4) * u)
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + err) / (1 - m))) ≤ oddPrimeBinSurvival u v ∧
      oddPrimeBinSurvival u v ≤ Real.exp (-(Real.log (v / u) - err)) := by
  intro err m
  have hmass := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).2
  have hexp_u : (2 : ℝ) < Real.exp u :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]
    have : 1 / (Real.exp u - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  constructor
  · have hlo := oddPrimeBinSurvival_ge_of_exp_lo (hi := v) (by linarith : 1 ≤ u)
    have hdiv : oddPrimeBinMass u v / (1 - m) ≤ (Real.log (v / u) + err) / (1 - m) :=
      div_le_div_of_nonneg_right (by linarith [hmass.2]) h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans hlo
  · have hhi := oddPrimeBinSurvival_le_exp_neg_mass u v
    exact hhi.trans (Real.exp_le_exp.mpr (by linarith [hmass.1]))

/-- **GRH Ratio Lower Bound on `V_N(e^v) / V_N(e^u)` (`u ≥ 47`, any even `N`)**. -/
theorem survivalVN_ratio_lower_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (heven : Even N)
    {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let err := 522 / (Real.exp (u / 4) * u)
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + err) / (1 - m))) ≤
      survivalVN N (Real.exp v) / survivalVN N (Real.exp u) := by
  intro err m
  have hpos_u : 0 < survivalVN N (Real.exp u) := survivalVN_pos heven (Real.exp u)
  rw [le_div_iff₀ hpos_u]
  set Su := (Finset.Icc 1 (Nat.floor (Real.exp u))).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set Sv := (Finset.Icc 1 (Nat.floor (Real.exp v))).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set Sdiff := (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)
  have hdisj : Disjoint Su Sdiff := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion : Su ∪ Sdiff = Sv := by
    have hfl : Nat.floor (Real.exp u) ≤ Nat.floor (Real.exp v) :=
      Nat.floor_mono (Real.exp_le_exp.mpr huv)
    ext p
    simp only [Su, Sv, Sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨by lia, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ Nat.floor (Real.exp u)
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  have hprod_eq : survivalVN N (Real.exp v) =
      survivalVN N (Real.exp u) * ∏ p ∈ Sdiff, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold survivalVN
    change ∏ p ∈ Sv, _ = (∏ p ∈ Su, _) * ∏ p ∈ Sdiff, _
    rw [← hunion, Finset.prod_union hdisj]
  have hsub : Sdiff ⊆ oddPrimesInBin u v := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hnd⟩
    have hp_ne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
    have hp2 : 2 < p := by have := hpr.two_le; lia
    exact Finset.mem_filter.mpr ⟨hI, hpr, hp2⟩
  have hbin_le : oddPrimeBinSurvival u v ≤ ∏ p ∈ Sdiff, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold oddPrimeBinSurvival
    refine real_prod_le_prod_of_subset_le_one hsub (fun p hp => ?_) (fun p hp _ => ?_)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
      have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
      have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hsurv_lo := (oddPrimeBinSurvival_bounds_of_grh_large hGRH hu huv).1
  rw [hprod_eq, mul_comm (survivalVN N (Real.exp u))]
  exact mul_le_mul_of_nonneg_right (hsurv_lo.trans hbin_le) hpos_u.le

/-! ## Section 5: Outward `GridI` / `SciHi` Soundness Enclosures -/

/-- General outward `GridI` enclosure constructor from lower/upper real bounds. -/
theorem gridI_mem_of_bounds {x L U : ℝ} {I : GridI}
    (hlo : (I.lo : ℝ) / (SCALE : ℝ) ≤ L) (hhi : U ≤ (I.hi : ℝ) / (SCALE : ℝ))
    (hxL : L ≤ x) (hxU : x ≤ U) : GridI.Mem x I :=
  ⟨hlo.trans hxL, hxU.trans hhi⟩

/-- Outward `GridI` enclosure for `oddPrimeBinMass u v` on `u ≥ 47` directly from `hGRH`. -/
theorem oddPrimeBinMass_gridI_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {Ilog Ierr : GridI}
    (hlog : GridI.Mem (Real.log (v / u)) Ilog)
    (herr : 522 / (Real.exp (u / 4) * u) ≤ (Ierr.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinMass u v) ⟨Ilog.lo - Ierr.hi, Ilog.hi + Ierr.hi⟩ := by
  have hb := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).2
  unfold GridI.Mem
  push_cast
  rw [sub_div, add_div]
  exact ⟨by linarith [hlog.1, hb.1], by linarith [hlog.2, hb.2]⟩

/-- Outward `GridI` enclosure for `oddPrimeBinInvMass u v` (`H(u, v)`) on `u ≥ 47` from `hGRH`. -/
theorem oddPrimeBinInvMass_gridI_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {Ilog Ierr : GridI}
    (hlog : GridI.Mem (Real.log (v / u)) Ilog)
    (herr : 521 / (Real.exp (u / 4) * u) ≤ (Ierr.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinInvMass u v) ⟨Ilog.lo - Ierr.hi, Ilog.hi + Ierr.hi⟩ := by
  have hb := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).1
  unfold GridI.Mem
  push_cast
  rw [sub_div, add_div]
  exact ⟨by linarith [hlog.1, hb.1], by linarith [hlog.2, hb.2]⟩

/-- Outward `GridI` upper bound for `oddPrimeBinSquareMass u v` via `GridI.mul_mem`. -/
theorem oddPrimeBinSquareMass_gridI_of_mass
    {u v : ℝ} {Imass IexpNeg : GridI}
    (hm : GridI.Mem (oddPrimeBinMass u v) Imass)
    (he : GridI.Mem (Real.exp (-u)) IexpNeg) :
    oddPrimeBinSquareMass u v ≤ ((Imass.mul IexpNeg).hi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinSquareMass_le_mass_mul_exp_neg u v).trans (GridI.mul_mem hm he).2

/-- Outward `SciHi` enclosure for `oddPrimeBinCount u v` on `u ≥ 47` directly from `hGRH`. -/
theorem oddPrimeBinCount_sciHi_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {s : SciHi} (hs0 : 0 ≤ s.mant)
    (hbd : (Real.exp v - Real.exp u + 40 * Real.exp ((3 / 4 : ℝ) * v) +
        40 * Real.exp ((3 / 4 : ℝ) * u)) / u ≤ s.val) :
    SciHi.MemUpper (oddPrimeBinCount u v : ℝ) s :=
  ⟨hs0, (oddPrimeBinCount_bounds_of_grh_large hGRH hu huv).2.trans hbd⟩

/-- Outward `GridI` enclosure for `oddPrimeBinSurvival u v` from `GridI` mass & exp enclosures. -/
theorem oddPrimeBinSurvival_gridI_of_bounds
    {u v : ℝ} (hu : 1 ≤ u) {I : GridI}
    (hlo : (I.lo : ℝ) / (SCALE : ℝ) ≤
      Real.exp (-(oddPrimeBinMass u v / (1 - 1 / (Real.exp u - 1)))))
    (hhi : Real.exp (-oddPrimeBinMass u v) ≤ (I.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinSurvival u v) I :=
  ⟨hlo.trans (oddPrimeBinSurvival_ge_of_exp_lo hu),
    (oddPrimeBinSurvival_le_exp_neg_mass u v).trans hhi⟩

/-! ## Section 6: `PrimeBinValid`, `PrimeGridValid`, & Consumer Bridges -/

/-- Exact mathematical validity of a single certified prime-bin record `box : PrimeBinData`
    at grid resolution `1 / stepInv` and bin index `j` (`[lo, hi] = [(j - 1) / stepInv, j / stepInv]`). -/
structure PrimeBinValid (stepInv j : ℕ) (box : PrimeBinData) : Prop where
  count_valid       : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci
  mass_valid        : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ)
  squareMass_valid  : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤ (box.squareMassHi : ℝ) / (SCALE : ℝ)
  survivalLo_nonneg : 0 ≤ box.survivalLo
  survival_valid    : GridI.Mem (oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) ⟨box.survivalLo, box.survivalHi⟩

/-- Quadratic-weight auxiliary field validity (`qMom1`, `qPrim1`, `qMom2`, `qPrim2`) for `stepInv ∈ {16, 8}`. -/
structure PrimeBinQuadValid (stepInv j : ℕ) (box : PrimeBinData) : Prop where
  qMom1_valid  : betaZeroBoundReal (binHi stepInv j) (binLo stepInv j) ≤ (box.qMom1NoExtraHi : ℝ) / (SCALE : ℝ)
  qMom2_valid  : betaZeroBoundReal (2 * binHi stepInv j) (2 * binLo stepInv j) ≤ (box.qMom2NoExtraHi : ℝ) / (SCALE : ℝ)
  qPrim1_valid : 2 ≤ j → qPrimBaseReal 1 (binLo stepInv j) (binHi stepInv j) ≤ (box.qPrim1NoExtraHi : ℝ) / (SCALE : ℝ)
  qPrim2_valid : 2 ≤ j → qPrimBaseReal 2 (binLo stepInv j) (binHi stepInv j) ≤ (box.qPrim2NoExtraHi : ℝ) / (SCALE : ℝ)

/-- Validity of a `SharedPrimeGrid` across bin indices `loBin ≤ j ≤ hiBin`. -/
def PrimeGridValidOn (grid : SharedPrimeGrid) (loBin hiBin : ℕ) : Prop :=
  0 < grid.stepInv ∧
  ∀ j, loBin ≤ j → j ≤ hiBin →
    ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinValid grid.stepInv j box

/-- Validity of a `SharedPrimeGrid` across all bins `1 ≤ j ≤ maxBin`. -/
def PrimeGridValid (grid : SharedPrimeGrid) (maxBin : ℕ) : Prop :=
  PrimeGridValidOn grid 1 maxBin

namespace PrimeGridValid

/-- Extract `PrimeBinValid` for any concrete lookup `grid.bins.get j = some box`. -/
theorem get_valid {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    PrimeBinValid grid.stepInv j box := by
  obtain ⟨b', hb', hbv⟩ := hv.2 j hj1 hj2
  rw [hget] at hb'
  cases hb'
  exact hbv

theorem count_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    SciHi.MemUpper (oddPrimeBinCount (binLo grid.stepInv j) (binHi grid.stepInv j) : ℝ) box.countSci :=
  (hv.get_valid hj1 hj2 hget).count_valid

theorem mass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).mass_valid

theorem invMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinInvMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinInvMass_le_mass _ _).trans (hv.mass_le hj1 hj2 hget)

theorem squareMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinSquareMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).squareMass_valid

theorem invSqMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinInvSqMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinInvSqMass_le_squareMass _ _).trans (hv.squareMass_le hj1 hj2 hget)

theorem survival_lo_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
      oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) :=
  (hv.get_valid hj1 hj2 hget).survival_valid.1

theorem survival_le_hi {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.survivalHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).survival_valid.2

/-- **Cumulative Survival Lower Bound (`V_N(z)`)** consumable by `OrdinaryBudget.lean` and
    `SwitchedRemainder.lean`: the product of certified `survivalLo / SCALE` entries across
    bins `1..zBin` lower-bounds `survivalVN N (e^{zBin / stepInv})` for EVERY even `N`. -/
theorem survivalVN_ge_prod {grid : SharedPrimeGrid} {maxBin zBin N : ℕ}
    (hv : PrimeGridValid grid maxBin) (hz : zBin ≤ maxBin) (heven : Even N) :
    (∏ j ∈ Finset.Icc 1 zBin,
      match grid.bins.get j with
      | some box => (box.survivalLo : ℝ) / (SCALE : ℝ)
      | none => 0) ≤
      survivalVN N (Real.exp ((zBin : ℝ) / (grid.stepInv : ℝ))) := by
  have hprod : (∏ j ∈ Finset.Icc 1 zBin,
      match grid.bins.get j with
      | some box => (box.survivalLo : ℝ) / (SCALE : ℝ)
      | none => 0) ≤
      ∏ j ∈ Finset.Icc 1 zBin, oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    refine real_prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      obtain ⟨box, hget, hbv⟩ := hv.2 j hj1 (hj2.trans hz)
      rw [hget]
      exact div_nonneg (by exact_mod_cast hbv.survivalLo_nonneg) SCALE_real_pos.le
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      obtain ⟨box, hget, hbv⟩ := hv.2 j hj1 (hj2.trans hz)
      rw [hget]
      exact hbv.survival_valid.1
  rw [prod_oddPrimeBinSurvival_eq_survivalVN_two hv.1 zBin] at hprod
  exact hprod.trans (survivalVN_two_le_of_even heven _)

/-- **Cumulative Reciprocal Mass Upper Bound** over any contiguous bin slice `j₁..j₂`. -/
theorem mass_range_le {grid : SharedPrimeGrid} {maxBin j₁ j₂ : ℕ}
    (hv : PrimeGridValid grid maxBin) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ maxBin) :
    oddPrimeBinMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) ≤
      ∑ j ∈ Finset.Icc j₁ j₂,
        match grid.bins.get j with
        | some box => (box.massHi : ℝ) / (SCALE : ℝ)
        | none => 0 := by
  have hsplit : oddPrimeBinMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) =
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    induction j₂, h12 using Nat.le_induction with
    | base => simp
    | succ k h1k ih =>
      rw [Finset.sum_Icc_succ_top (by lia : j₁ ≤ k + 1), ← ih (by lia), binLo_succ]
      exact (oddPrimeBinMass_add
        (div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _))).symm
  rw [hsplit]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  exact hbv.mass_valid

/-- **Cumulative Square Mass Upper Bound** over any contiguous bin slice `j₁..j₂`. -/
theorem squareMass_range_le {grid : SharedPrimeGrid} {maxBin j₁ j₂ : ℕ}
    (hv : PrimeGridValid grid maxBin) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ maxBin) :
    oddPrimeBinSquareMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) ≤
      ∑ j ∈ Finset.Icc j₁ j₂,
        match grid.bins.get j with
        | some box => (box.squareMassHi : ℝ) / (SCALE : ℝ)
        | none => 0 := by
  have hsplit : oddPrimeBinSquareMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) =
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinSquareMass (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    induction j₂, h12 using Nat.le_induction with
    | base => simp
    | succ k h1k ih =>
      rw [Finset.sum_Icc_succ_top (by lia : j₁ ≤ k + 1), ← ih (by lia), binLo_succ]
      exact (oddPrimeBinSquareMass_add
        (div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _))).symm
  rw [hsplit]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  exact hbv.squareMass_valid

/-- Glue a small `decide`-verified head `1..cut` with an analytic tail `(cut + 1)..maxBin`. -/
theorem of_split {grid : SharedPrimeGrid} {cut maxBin : ℕ}
    (hhead : PrimeGridValidOn grid 1 cut)
    (htail : PrimeGridValidOn grid (cut + 1) maxBin) :
    PrimeGridValid grid maxBin := by
  refine ⟨hhead.1, fun j hj1 hj2 => ?_⟩
  by_cases hle : j ≤ cut
  · exact hhead.2 j hj1 hle
  · exact htail.2 j (by lia) hj2

end PrimeGridValid

/-! ### Exact `decide` Soundness Theorem for Small Bins & Certified `SharedData` Bridge -/

/-- Soundness of `checkSmallBinBox`: if `Nat.floor (exp lo) = A`, `Nat.floor (exp hi) = B`,
    `A ≤ B < 16,384`, and `checkSmallBinBox A B box = true`, then `PrimeBinValid stepInv j box`. -/
theorem primeBinValid_of_checkSmallBinBox {stepInv j A B : ℕ} {box : PrimeBinData}
    (hA : Nat.floor (Real.exp (binLo stepInv j)) = A)
    (hB : Nat.floor (Real.exp (binHi stepInv j)) = B)
    (hAB : A ≤ B) (hB_lt : B < 128 * 128)
    (hchk : checkSmallBinBox A B box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkSmallBinBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hcntWF, hboxWF⟩, hcntLe⟩, hmassLe⟩, hsqLe⟩, hs0⟩, hsLoLe⟩, hsHiLe⟩
  have hacc := computeSmallBin_valid hAB hB_lt
  rcases hacc with ⟨hcnt, _, hmH, _, _, hsqH, _, hsL, hsH⟩
  have hbin_eq : oddPrimesInBin (binLo stepInv j) (binHi stepInv j) = oddPrimesIoc A B := by
    unfold oddPrimesInBin; rw [hA, hB]
  have hP_eq : (PREC18 : ℝ) = (SCALE : ℝ) * (EXTRA8 : ℝ) := by exact_mod_cast PREC18_eq
  have hE_pos : (0 : ℝ) < (EXTRA8 : ℝ) := by exact_mod_cast EXTRA8_pos
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hbox_nn : 0 ≤ box.countSci.mant := by
    unfold SciHi.isWF at hboxWF
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
      decide_eq_true_eq] at hboxWF
    rcases hboxWF with ⟨h0, _⟩ | ⟨hge, _⟩
    · omega
    · exact SCALE_nonneg.trans hge
  refine ⟨?_, ?_, ?_, hs0, ?_⟩
  · -- countSci
    have hc1 := SciHi.ofNat_mem (computeSmallBin A B).cnt
    have hc2 := SciHi.leBool_val_le hcntWF hboxWF hcntLe
    refine ⟨hbox_nn, ?_⟩
    unfold oddPrimeBinCount
    rw [hbin_eq, ← hcnt]
    exact hc1.2.trans hc2
  · -- massHi
    unfold oddPrimeBinMass
    rw [hbin_eq]
    have hcd := le_ceilDiv_real (computeSmallBin A B).massHi18 EXTRA8_pos
    have h1 : ((computeSmallBin A B).massHi18 : ℝ) / (PREC18 : ℝ) ≤
        ((ceilDiv (computeSmallBin A B).massHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hmH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hmassLe) hS_pos.le)
  · -- squareMassHi
    unfold oddPrimeBinSquareMass
    rw [hbin_eq]
    have hcd := le_ceilDiv_real (computeSmallBin A B).sqMassHi18 EXTRA8_pos
    have h1 : ((computeSmallBin A B).sqMassHi18 : ℝ) / (PREC18 : ℝ) ≤
        ((ceilDiv (computeSmallBin A B).sqMassHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hsqH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hsqLe) hS_pos.le)
  · -- survivalLo & survivalHi
    unfold GridI.Mem oddPrimeBinSurvival
    rw [hbin_eq]
    constructor
    · have hed := ediv_real_le (computeSmallBin A B).survLo18 EXTRA8_pos
      have h1 : (((computeSmallBin A B).survLo18 / EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) ≤
          ((computeSmallBin A B).survLo18 : ℝ) / (PREC18 : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hed hS_pos.le
      exact ((div_le_div_of_nonneg_right (by exact_mod_cast hsLoLe) hS_pos.le).trans h1).trans hsL
    · have hcd := le_ceilDiv_real (computeSmallBin A B).survHi18 EXTRA8_pos
      have h1 : ((computeSmallBin A B).survHi18 : ℝ) / (PREC18 : ℝ) ≤
          ((ceilDiv (computeSmallBin A B).survHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hcd hS_pos.le
      exact (hsH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hsHiLe) hS_pos.le)

/-- Helper computing `Nat.floor (Real.exp n)` for small integers `n` directly from `Real.exp_one_{gt,lt}_d9`. -/
private lemma floor_exp_nat_eq {n k : ℕ}
    (hlo : (k : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ n)
    (hhi : (27182818286 / 10000000000 : ℝ) ^ n < ((k + 1 : ℕ) : ℝ)) :
    Nat.floor (Real.exp (n : ℝ)) = k := by
  have h1 : (k : ℝ) ≤ Real.exp (n : ℝ) := by
    have he : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    exact hlo.trans ((pow_le_pow_left₀ (by norm_num) he n).trans_eq hn)
  have h2 : Real.exp (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
    exact lt_of_le_of_lt (hn ▸ pow_le_pow_left₀ (Real.exp_pos 1).le he n) hhi
  exact Nat.floor_eq_iff (Real.exp_pos _).le |>.mpr ⟨h1, by simpa using h2⟩

private lemma floor_exp_1 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
  simpa using floor_exp_nat_eq (n := 1) (k := 2) (by norm_num) (by norm_num)
private lemma floor_exp_2 : Nat.floor (Real.exp (2 : ℝ)) = 7 := by
  simpa using floor_exp_nat_eq (n := 2) (k := 7) (by norm_num) (by norm_num)
private lemma floor_exp_3 : Nat.floor (Real.exp (3 : ℝ)) = 20 := by
  simpa using floor_exp_nat_eq (n := 3) (k := 20) (by norm_num) (by norm_num)
private lemma floor_exp_4 : Nat.floor (Real.exp (4 : ℝ)) = 54 := by
  simpa using floor_exp_nat_eq (n := 4) (k := 54) (by norm_num) (by norm_num)
private lemma floor_exp_5 : Nat.floor (Real.exp (5 : ℝ)) = 148 := by
  simpa using floor_exp_nat_eq (n := 5) (k := 148) (by norm_num) (by norm_num)
private lemma floor_exp_6 : Nat.floor (Real.exp (6 : ℝ)) = 403 := by
  simpa using floor_exp_nat_eq (n := 6) (k := 403) (by norm_num) (by norm_num)
private lemma floor_exp_7 : Nat.floor (Real.exp (7 : ℝ)) = 1096 := by
  simpa using floor_exp_nat_eq (n := 7) (k := 1096) (by norm_num) (by norm_num)
private lemma floor_exp_8 : Nat.floor (Real.exp (8 : ℝ)) = 2980 := by
  simpa using floor_exp_nat_eq (n := 8) (k := 2980) (by norm_num) (by norm_num)
private lemma floor_exp_9 : Nat.floor (Real.exp (9 : ℝ)) = 8103 := by
  simpa using floor_exp_nat_eq (n := 9) (k := 8103) (by norm_num) (by norm_num)

private theorem sharedGrid1_small_check :
    (match SharedDataInternal.sharedGrid1.bins.get 1 with | some b => checkSmallBinBox 1 2 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 2 with | some b => checkSmallBinBox 2 7 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 3 with | some b => checkSmallBinBox 7 20 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 4 with | some b => checkSmallBinBox 20 54 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 5 with | some b => checkSmallBinBox 54 148 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 6 with | some b => checkSmallBinBox 148 403 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 7 with | some b => checkSmallBinBox 403 1096 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 8 with | some b => checkSmallBinBox 1096 2980 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 9 with | some b => checkSmallBinBox 2980 8103 b | none => false) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Certified `SharedData` Small-Prime Grid Soundness (`sharedGrid1`, bins `1..9`, `p ≤ 8,103 < 13,367`)**:
    directly bridges `SharedDataInternal.sharedGrid1`'s `BinTab` entries into real `PrimeBinValid`
    inequalities using exact `decide` verification + `Real.exp_one_{gt,lt}_d9` (`0` axioms beyond standard 3!). -/
theorem sharedGrid1_small_valid :
    PrimeGridValid SharedDataInternal.sharedGrid1 9 := by
  rcases sharedGrid1_small_check with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨by decide, fun j hj1 hj9 => ?_⟩
  have hstep : SharedDataInternal.sharedGrid1.stepInv = 1 := rfl
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by lia
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 1 with
    | none => simp [hget] at h1
    | some b =>
      simp only [hget] at h1
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep])
        (by simp [binHi, hstep, floor_exp_1]) (by decide) (by decide) h1⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 2 with
    | none => simp [hget] at h2
    | some b =>
      simp only [hget] at h2
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_1])
        (by simp [binHi, hstep, floor_exp_2]) (by decide) (by decide) h2⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 3 with
    | none => simp [hget] at h3
    | some b =>
      simp only [hget] at h3
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_2])
        (by simp [binHi, hstep, floor_exp_3]) (by decide) (by decide) h3⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 4 with
    | none => simp [hget] at h4
    | some b =>
      simp only [hget] at h4
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_3])
        (by simp [binHi, hstep, floor_exp_4]) (by decide) (by decide) h4⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 5 with
    | none => simp [hget] at h5
    | some b =>
      simp only [hget] at h5
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_4])
        (by simp [binHi, hstep, floor_exp_5]) (by decide) (by decide) h5⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 6 with
    | none => simp [hget] at h6
    | some b =>
      simp only [hget] at h6
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_5])
        (by simp [binHi, hstep, floor_exp_6]) (by decide) (by decide) h6⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 7 with
    | none => simp [hget] at h7
    | some b =>
      simp only [hget] at h7
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_6])
        (by simp [binHi, hstep, floor_exp_7]) (by decide) (by decide) h7⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 8 with
    | none => simp [hget] at h8
    | some b =>
      simp only [hget] at h8
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_7])
        (by simp [binHi, hstep, floor_exp_8]) (by decide) (by decide) h8⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 9 with
    | none => simp [hget] at h9
    | some b =>
      simp only [hget] at h9
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_8])
        (by simp [binHi, hstep, floor_exp_9]) (by decide) (by decide) h9⟩

/-- **Analytic GRH `PrimeBinValid` Constructor (`u = binLo stepInv j ≥ 47`)**:
    directly constructs `PrimeBinValid stepInv j box` from `UpstreamGRHPremise` whenever `box`
    encloses the explicit `CesaroExplicitFormula` + Abel-summation prime-bin bounds. -/
theorem primeBinValid_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 47 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        40 * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        40 * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok := oddPrimeBinCount_sciHi_of_grh_large hGRH hlo hle hcnt0 hcnt
  have hm_abs := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hlo hle).2
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.massHi : ℝ) / (SCALE : ℝ) := by linarith
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hsurv_bds := oddPrimeBinSurvival_bounds_of_grh_large hGRH hlo hle
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv_bds.1, hsurv_bds.2.trans hsHi⟩⟩

/-- **Analytic GRH `PrimeBinValid` Constructor (`u = binLo stepInv j ≥ 28`, i.e., `e^28 > 10^12`)**. -/
theorem primeBinValid_of_grh_mid
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 28 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        45 * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        45 * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci :=
    ⟨hcnt0, (oddPrimeBinCount_bounds_of_grh_mid hGRH hlo hle).2.trans hcnt⟩
  have hm_abs := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_mid hGRH hlo hle).2
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.massHi : ℝ) / (SCALE : ℝ) := by linarith
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hexp_u : (2 : ℝ) < Real.exp (binLo stepInv j) :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - 1 / (Real.exp (binLo stepInv j) - 1) := by
    have : 1 / (Real.exp (binLo stepInv j) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hsurv_lo : Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
      587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
      (1 - 1 / (Real.exp (binLo stepInv j) - 1)))) ≤
      oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    have hdiv : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) ≤
        (Real.log (binHi stepInv j / binLo stepInv j) +
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) :=
      div_le_div_of_nonneg_right (by linarith [hm_abs.2]) h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans
      (oddPrimeBinSurvival_ge_of_exp_lo (by linarith))
  have hsurv_hi : oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤
      Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
        587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) :=
    (oddPrimeBinSurvival_le_exp_neg_mass _ _).trans (Real.exp_le_exp.mpr (by linarith [hm_abs.1]))
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv_lo, hsurv_hi.trans hsHi⟩⟩

end BuchstabSwitchingK2.FiniteSlabs
