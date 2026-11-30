import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Prime Windows, Prop Interfaces, Covering & Principal/Nonprincipal Split (`SwDecompCover.lean`)

Layer 2 of the switched analytic decomposition bridge:
1. Canonical prime sets (`swAllSharpPrimes`, `swSharpPrimes`, `swTrapPrimes`, `swRPrimes`, `swRWeight`,
   `famQSet`, `famRSet`, `famRWeight`, `famSSet`, `famSWeight`), kernel majorant `swKernelMaj`,
   and principal mass decompositions (`famCorePrincMass`, `famExtraPrincMass`).
2. Clean Prop-level interface contracts matching sibling modules without circular imports:
   - `EnvWindowValid` (`SwEnvSound`)
   - `PrimeL2Bounds` / `QrEntryValid` (`SwQrSound`)
   - `GroupMomValid` (`SwMomSound`)
   - `GroupSmoothedMassHyp` (`SwTripleMassSound`)
   - `checkGroupDecompExtra` (tiny pure-Init check for the 4 geometric guards outside `checkCellFull`).
3. Exact disjoint-permutation covering of `oneMedTriplesIn` (`fd = 4, 2`, both `trans = 0` and
   `trans > 0`) and `zeroMedTriples` (`fd = 6, 2`) by `pairsOfFW g.families`.
4. Exact principal + nonprincipal splitting of `famTotalSievedSum` via
   `mixed_tail_head_regrouping_natAbs` and `rosser_principal_sum_le`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter

noncomputable section

/-! ## Section 1: Canonical Prime Windows, Weights & Kernel Majorant -/

/-- All primes in `(exp lo, exp hi]`. -/
def swAllSharpPrimes (lo hi : ℝ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp lo)) (Nat.floor (Real.exp hi))).filter Nat.Prime

/-- Odd primes in `(exp lo, exp hi]` (definitionally identical to `SwQrSoundSpacing.qrOddPrimes`). -/
def swOddSharpPrimes (lo hi : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.floor (Real.exp hi))).filter
    (fun p => p.Prime ∧ Odd p ∧ Real.exp lo < (p : ℝ))

/-- Sharp prime window `(exp lo, exp hi]` coprime to `N`. -/
def swSharpPrimes (N : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (swAllSharpPrimes lo hi).filter (fun p => ¬ p ∣ N)

/-- Trapezoid prime window `(exp (a - wLo), exp (b + wHi)]` coprime to `N`. -/
def swTrapPrimes (N : ℕ) (a b wLo wHi : ℝ) : Finset ℕ :=
  swSharpPrimes N (a - wLo) (b + wHi)

/-- Tapered weight on `(exp lo, exp (hi + trans)]`: `rampDown hi trans (log p)` when `trans > 0`,
    else constant `1`. -/
def swTaperWeight (hi trans : ℝ) (p : ℕ) : ℝ :=
  if 0 < trans then rampDown hi trans (Real.log (p : ℝ)) else 1

/-- Exact identity matching `SwQrSoundSpacing.taperedWeight` when `0 < trans`. -/
theorem swTaperWeight_eq_tapered {hi trans : ℝ} (ht : 0 < trans) (p : ℕ) :
    swTaperWeight hi trans p =
      if Real.log (p : ℝ) ≤ hi then 1
      else max 0 ((hi + trans - Real.log (p : ℝ)) / trans) := by
  unfold swTaperWeight rampDown
  simp only [ht, ↓reduceIte]
  by_cases h1 : Real.log (p : ℝ) ≤ hi
  · simp only [h1, ↓reduceIte]
    have hge : 1 ≤ (hi + trans - Real.log (p : ℝ)) / trans := by
      rw [one_le_div ht]; linarith
    rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  · simp only [h1, ↓reduceIte]
    have hle : (hi + trans - Real.log (p : ℝ)) / trans ≤ 1 := by
      rw [div_le_one ht]; linarith
    rw [min_eq_right (max_le zero_le_one hle)]

/-- Effective transition width (`sp.trans.val` when `sp.trans.isPos`, else `0`). -/
def effTransVal (sp : QrCertSpec) : ℝ :=
  if sp.trans.isPos then sp.trans.val else 0

/-- All odd sharp/tapered `R`-primes for `sp` (independent of `N`). -/
def swOddRPrimes (sp : QrCertSpec) : Finset ℕ :=
  swOddSharpPrimes sp.rLo.val (if sp.trans.isPos then sp.rHi.val + sp.trans.val else sp.rHi.val)

/-- Sharp/tapered `R`-primes for `sp` coprime to `N`. -/
def swRPrimes (N : ℕ) (sp : QrCertSpec) : Finset ℕ :=
  swSharpPrimes N sp.rLo.val (sp.rHi.val + effTransVal sp)

/-- Sharp/tapered `R`-weight for `sp`. -/
def swRWeight (sp : QrCertSpec) (r : ℕ) : ℝ :=
  swTaperWeight sp.rHi.val (effTransVal sp) r

theorem swRWeight_nonneg (sp : QrCertSpec) (r : ℕ) : 0 ≤ swRWeight sp r := by
  unfold swRWeight swTaperWeight
  split_ifs
  · exact rampDown_nonneg _ _ _
  · exact zero_le_one

theorem swRWeight_le_one (sp : QrCertSpec) (r : ℕ) : swRWeight sp r ≤ 1 := by
  unfold swRWeight swTaperWeight
  split_ifs
  · exact rampDown_le_one _ _ _
  · exact le_rfl

theorem mem_swSharpPrimes_iff {N : ℕ} {lo hi : ℝ} {p : ℕ} :
    p ∈ swSharpPrimes N lo hi ↔
      p.Prime ∧ ¬ p ∣ N ∧ Real.exp lo < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp hi := by
  simp only [swSharpPrimes, swAllSharpPrimes, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnd⟩
    exact ⟨hpr, hnd, (Nat.floor_lt (Real.exp_pos lo).le).mp h1,
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (Real.exp_pos hi).le)⟩
  · rintro ⟨hpr, hnd, h1, h2⟩
    exact ⟨⟨⟨(Nat.floor_lt (Real.exp_pos lo).le).mpr h1, Nat.le_floor h2⟩, hpr⟩, hnd⟩

theorem swSharpPrimes_subset_swOddSharpPrimes {N : ℕ} (heven : Even N) (lo hi : ℝ) :
    swSharpPrimes N lo hi ⊆ swOddSharpPrimes lo hi := by
  intro p hp
  obtain ⟨hpr, hnd, h1, h2⟩ := mem_swSharpPrimes_iff.mp hp
  have hne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
  have hodd : Odd p := hpr.odd_of_ne_two hne2
  simp only [swOddSharpPrimes, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hpr.two_le, Nat.le_floor h2⟩, hpr, hodd, h1⟩

theorem mem_swSharpPrimes_log_iff {N : ℕ} {lo hi : ℝ} {p : ℕ} :
    p ∈ swSharpPrimes N lo hi ↔
      p.Prime ∧ ¬ p ∣ N ∧ lo < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ hi := by
  rw [mem_swSharpPrimes_iff]
  constructor
  · rintro ⟨hpr, hnd, h1, h2⟩
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    exact ⟨hpr, hnd, (Real.lt_log_iff_exp_lt hp).mpr h1, (Real.log_le_iff_le_exp hp).mpr h2⟩
  · rintro ⟨hpr, hnd, h1, h2⟩
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    exact ⟨hpr, hnd, (Real.lt_log_iff_exp_lt hp).mp h1, (Real.log_le_iff_le_exp hp).mp h2⟩

/-- Family `Q` prime set `(exp sp.qLo, exp sp.qHi]` coprime to `N`. -/
def famQSet (N : ℕ) (sp : QrCertSpec) : Finset ℕ :=
  swSharpPrimes N sp.qLo.val sp.qHi.val

/-- Family `R` prime set: trapezoid `wR` for `.double`, sharp/tapered `swRPrimes` for `.single`/`.hybrid`. -/
def famRSet (k N : ℕ) (sp : QrCertSpec) : FamilyWitness → Finset ℕ
  | .double _ _ rIdx _ _ =>
    match envLookupBMax k rIdx with
    | some (wR, _, _) => swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val
    | none => ∅
  | _ => swRPrimes N sp

/-- Family `R` prime weight: `trapezoidWindow wR` for `.double`, `swRWeight sp` for `.single`/`.hybrid`. -/
def famRWeight (k : ℕ) (sp : QrCertSpec) : FamilyWitness → ℕ → ℝ
  | .double _ _ rIdx _ _, r =>
    match envLookupBMax k rIdx with
    | some (wR, _, _) => trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))
    | none => 0
  | _, r => swRWeight sp r

/-- Family `S` prime set (trapezoid window `wS` at `fwSWinIdx f`). -/
def famSSet (k N : ℕ) (f : FamilyWitness) : Finset ℕ :=
  match envLookupBMax k (fwSWinIdx f) with
  | some (wS, _, _) => swTrapPrimes N wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val
  | none => ∅

/-- Family `S` prime weight (`trapezoidWindow wS (log s)`). -/
def famSWeight (k : ℕ) (f : FamilyWitness) (s : ℕ) : ℝ :=
  match envLookupBMax k (fwSWinIdx f) with
  | some (wS, _, _) => trapezoidWindow wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val (Real.log (s : ℝ))
  | none => 0

theorem famRWeight_nonneg (k : ℕ) (sp : QrCertSpec) (f : FamilyWitness) (r : ℕ) :
    0 ≤ famRWeight k sp f r := by
  cases f with
  | double _ _ rIdx _ _ =>
    dsimp only [famRWeight]
    cases envLookupBMax k rIdx with
    | none => exact le_rfl
    | some trip => exact trapezoidWindow_nonneg _ _ _ _ _
  | single _ _ _ => exact swRWeight_nonneg sp r
  | hybrid _ _ _ _ _ _ => exact swRWeight_nonneg sp r

theorem famSWeight_nonneg (k : ℕ) (f : FamilyWitness) (s : ℕ) :
    0 ≤ famSWeight k f s := by
  unfold famSWeight
  cases envLookupBMax k (fwSWinIdx f) with
  | none => exact le_rfl
  | some _ => exact trapezoidWindow_nonneg _ _ _ _ _

/-- Complex Mellin kernel evaluated at `m`, before multiplying by `Real.log N`:
    `quadMajorantKernelC J (log N) (m / N)` for `.quad`, and the dyadic staircase sum of
    `logSmoothLinearKernelC (1/1000)` for `.linear`. -/
def swKernelC (c : FiniteCellCert) (N m : ℕ) : ℂ :=
  match c.mode with
  | .quad => quadMajorantKernelC c.primeLogSteps (Real.log (N : ℝ)) ((m : ℝ) / (N : ℝ))
  | .linear =>
    ∑ i ∈ Finset.range (c.primeLogSteps + 1),
      ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
        logSmoothLinearKernelC (1 / 1000 : ℝ) ((m : ℝ) / (linearProfileScale i * (N : ℝ)))

/-- Real Mellin majorant `Real.log N * (swKernelC c N m).re` dominating `primeShiftWeight c.mode N (N - m)`. -/
def swKernelMaj (c : FiniteCellCert) (N m : ℕ) : ℝ :=
  Real.log (N : ℝ) * (swKernelC c N m).re

lemma quadMajorantKernelC_ofReal_re (J : ℕ) {L u : ℝ} (hu : 0 < u) :
    ((quadMajorantKernelC J L u).re : ℂ) = quadMajorantKernelC J L u := by
  unfold quadMajorantKernelC
  rw [quadKernelC_eq_of_pos hu]
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [hu1, ↓reduceIte, Set.indicator_of_mem hmem]
    have hsum : ∑ j ∈ Finset.Icc 1 J,
        (1 / (j : ℂ)) * ((u : ℂ) ^ ((j + 1 : ℕ) : ℂ) - (u : ℂ) ^ ((j + 2 : ℕ) : ℂ)) =
        ((∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * (u ^ (j + 1) - u ^ (j + 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.cpow_natCast, Complex.cpow_natCast]
      push_cast; rfl
    rw [hsum]
    set S : ℝ := ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * (u ^ (j + 1) - u ^ (j + 2))
    have hcast : (((u * (1 - u) : ℝ) : ℂ) - 1 / (L : ℂ) * (S : ℂ)) =
        (((u * (1 - u) - 1 / L * S : ℝ)) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
    simp [hu1, hnot]

lemma logSmoothLinearKernelC_ofReal_re (Δ u : ℝ) :
    ((logSmoothLinearKernelC Δ u).re : ℂ) = logSmoothLinearKernelC Δ u := by
  unfold logSmoothLinearKernelC
  split_ifs <;> simp

theorem swKernelC_ofReal_re (c : FiniteCellCert) {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    ((swKernelC c N m).re : ℂ) = swKernelC c N m := by
  unfold swKernelC
  cases c.mode with
  | quad => exact quadMajorantKernelC_ofReal_re c.primeLogSteps (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hN))
  | linear =>
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_mul, logSmoothLinearKernelC_ofReal_re]

theorem swKernelMaj_nonneg {c : FiniteCellCert} {N m : ℕ}
    (hN2 : 2 ≤ N) (hm : 0 < m)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    0 ≤ swKernelMaj c N m := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold swKernelMaj swKernelC
  cases c.mode with
  | quad =>
    set u : ℝ := (m : ℝ) / (N : ℝ)
    have hu_pos : 0 < u := div_pos hmR hNR
    by_cases hu1 : u ≤ 1
    · rw [← quadMajorant_eq_L_mul_re_kernel c.primeLogSteps hL hu_pos hu1]
      have hlb := quadMajorant_lower_bound c.primeLogSteps hL hu_pos.le hu1
      have hnn : 0 ≤ u * (1 - u) * (1 - harmonicSum c.primeLogSteps / Real.log (N : ℝ)) :=
        mul_nonneg (mul_nonneg hu_pos.le (by linarith)) (sub_nonneg.mpr ((div_le_one hL).mpr hH))
      have hdiv : 0 ≤ quadMajorant c.primeLogSteps (Real.log (N : ℝ)) u / Real.log (N : ℝ) := hnn.trans hlb
      exact (div_nonneg_iff.mp hdiv).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hL))
    · have h0 : quadMajorantKernelC c.primeLogSteps (Real.log (N : ℝ)) u = 0 := by
        unfold quadMajorantKernelC
        rw [quadKernelC_eq_of_pos hu_pos]
        have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
        simp [hu1, hnot]
      rw [h0]; simp
  | linear =>
    refine mul_nonneg hL.le ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg (mul_nonneg (linearProfileCoeff_nonneg hL hK i) (linearProfileScale_pos i).le) ?_
    set u : ℝ := (m : ℝ) / (linearProfileScale i * (N : ℝ))
    have hu_pos : 0 < u := div_pos hmR (mul_pos (linearProfileScale_pos i) hNR)
    unfold logSmoothLinearKernelC
    simp only [hu_pos, ↓reduceIte]
    split_ifs with h1 h2
    · exact hu_pos.le
    · have hlog : Real.log u ≤ 1 / 1000 := by
        have := Real.log_le_log hu_pos h2; rwa [Real.log_exp] at this
      have hdiv : Real.log u / (1 / 1000 : ℝ) ≤ 1 := (div_le_one (by norm_num)).mpr hlog
      simp only [Complex.ofReal_re]
      exact mul_nonneg hu_pos.le (by linarith)
    · simp

theorem primeShiftWeight_le_swKernelMaj {c : FiniteCellCert} {N m : ℕ}
    (hm_pos : 0 < m) (hmN : m < N) (hN2 : 2 ≤ N)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    primeShiftWeight c.mode N (N - m) ≤ swKernelMaj c N m := by
  unfold swKernelMaj swKernelC
  cases hmode : c.mode with
  | quad =>
    exact primeShiftWeight_le_quad_kernel c.primeLogSteps hm_pos hmN hN2
  | linear =>
    have hlin := primeShiftWeight_le_linear_kernel c.primeLogSteps hm_pos hmN hN2 (by norm_num : (0 : ℝ) < 1 / 1000) hK
    refine hlin.trans (le_of_eq ?_)
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Removal factor `(q - 1) / (q - 2)` when `q ≤ zs`, else `1`. -/
def qRemoval (zs : ℝ) (q : ℕ) : ℝ :=
  if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1

theorem qRemoval_nonneg (zs : ℝ) {q : ℕ} (hq3 : 3 ≤ q) : 0 ≤ qRemoval zs q := by
  unfold qRemoval
  split_ifs
  · have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one

/-- Normalized sharp/tapered core principal mass of one family `f` (before multiplying by
    `volRatio * (1 + gap) * (X * V_N(Z))`). -/
def famCorePrincMass (k : ℕ) (c : FiniteCellCert) (N : ℕ) (zs : ℝ)
    (sp : QrCertSpec) (f : FamilyWitness) : ℝ :=
  (1 / ((fwFacDen f : ℝ) * weightNormalizer c.mode (N : ℝ))) *
    ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N f,
      qRemoval zs q * swRWeight sp r * famSWeight k f s * swKernelMaj c N (q * r * s)

/-- Normalized `.double` middle-ramp extra principal mass of one family `f` (`0` for `.single`/`.hybrid`). -/
def famExtraPrincMass (k : ℕ) (c : FiniteCellCert) (N : ℕ) (zs : ℝ)
    (sp : QrCertSpec) (f : FamilyWitness) : ℝ :=
  match f with
  | .double fd _ rIdx _ _ =>
    match envLookupBMax k rIdx with
    | some (wR, _, _) =>
      (1 / ((fd : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp,
          ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
            ∑ s ∈ famSSet k N f,
              qRemoval zs q *
                (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
                  if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
                famSWeight k f s * swKernelMaj c N (q * r * s)
    | none => 0
  | _ => 0

/-- Total Rosser-sieved kernel-weighted sum of one family `f`. -/
def famTotalSievedSum (k : ℕ) (c : FiniteCellCert) (primesN : List (ℕ × ℕ))
    (cap N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) : ℝ :=
  (1 / (fwFacDen f : ℝ)) *
    ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
      famRWeight k sp f r * famSWeight k f s *
        swKernelMaj c N (q * r * s) * swRosserEval primesN cap N (q * r * s)

/-- Exact complex nonprincipal character sum of one family `f` (before multiplying by `Real.log N / facDen`). -/
def famNonPrincSum (k : ℕ) (c : FiniteCellCert) (T_N H_N : List (ℕ × ℕ))
    (cap N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) : ℂ :=
  let E_tN := (T_N.map Prod.fst).toFinset
  let E_hN := (H_N.map Prod.fst).toFinset
  let w : Finset ℕ → ℝ := fun D => rosserSubsetWeight false cap (T_N ++ H_N) D
  ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
    ((upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
        (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
        ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
          else Finset.univ),
          coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
            ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
              ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
                coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ))) *
                swKernelC c N (q * r * s)

/-! ## Section 2: Clean Prop-Level Interfaces & Pure-Init Extra Geometry Guard -/

/-- Exact prime-window exponential-sum envelope contract for chunk `k`, matching `SwEnvSound`. -/
def EnvWindowValid (k N : ℕ) : Prop :=
  ∀ (idx : ℕ) (w : EnvWin) (ci mode : ℕ),
    envLookupBMax k idx = some (w, ci, mode) →
    Real.log (N : ℝ) ≤ w.1.val →
    ∃ e : SciHi × SciHi × SciHi,
      (envTabOfChunk k).get idx = some e ∧
      ∃ cVal sVal fVal : ℝ,
        0 ≤ cVal ∧ 0 ≤ sVal ∧ 0 ≤ fVal ∧
        SciHi.MemUpper cVal e.1 ∧ SciHi.MemUpper sVal e.2.1 ∧ SciHi.MemUpper fVal e.2.2 ∧
        ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
          ψ.IsPrimitive → 1 < f →
          ∀ t : ℝ,
            ‖trapezoidPrimeSum w.2.1.val w.2.2.1.val w.2.2.2.1.val w.2.2.2.2.val N ψ t‖ ≤
              cVal + sVal * Real.log (f : ℝ) + fVal * Real.log (4 + |t|)

/-- Exact `L²` diagonal + `2g`-spacing off-diagonal root bounds `(dRoot, oRoot)` for a weighted prime set `(P, w)`
    (definitionally identical to `SwQrSoundSpacing.PrimeL2Bounds`, with non-colliding name). -/
def DecompPrimeL2Bounds (P : Finset ℕ) (w : ℕ → ℝ) (dRoot oRoot : ℝ) : Prop :=
  0 ≤ dRoot ∧ 0 ≤ oRoot ∧
  (∑ p ∈ P, (w p) ^ 2 / (p : ℝ) ≤ dRoot ^ 2) ∧
  (∀ g : ℕ, 0 < g → Odd g →
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
        w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
      oRoot ^ 2 / (g : ℝ))

theorem DecompPrimeL2Bounds.mono_subset {P₁ P₂ : Finset ℕ} {a b : ℕ → ℝ} {dRoot oRoot : ℝ}
    (hsub : P₁ ⊆ P₂) (ha0 : ∀ p ∈ P₁, 0 ≤ a p) (hab : ∀ p ∈ P₁, a p ≤ b p)
    (hb0 : ∀ p ∈ P₂, 0 ≤ b p) (hbd : DecompPrimeL2Bounds P₂ b dRoot oRoot) :
    DecompPrimeL2Bounds P₁ a dRoot oRoot := by
  refine ⟨hbd.1, hbd.2.1, ?_, ?_⟩
  · calc ∑ p ∈ P₁, (a p) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ P₁, (b p) ^ 2 / (p : ℝ) := Finset.sum_le_sum fun p hp =>
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (ha0 p hp) (hab p hp) 2) (Nat.cast_nonneg p)
      _ ≤ ∑ p ∈ P₂, (b p) ^ 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ dRoot ^ 2 := hbd.2.2.1
  · intro g hg hodd
    calc ∑ p ∈ P₁, ∑ q ∈ P₁.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))
        ≤ ∑ p ∈ P₁, ∑ q ∈ P₂.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            b p * b q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hfs : P₁.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) ⊆
              P₂.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) :=
            Finset.filter_subset_filter _ hsub
          calc ∑ q ∈ P₁.filter _, a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))
              ≤ ∑ q ∈ P₁.filter _, b p * b q / Real.sqrt ((p : ℝ) * (q : ℝ)) :=
                Finset.sum_le_sum fun q hq =>
                  div_le_div_of_nonneg_right
                    (mul_le_mul (hab p hp) (hab q (Finset.mem_filter.mp hq).1)
                      (ha0 q (Finset.mem_filter.mp hq).1) ((ha0 p hp).trans (hab p hp)))
                    (Real.sqrt_nonneg _)
            _ ≤ ∑ q ∈ P₂.filter _, b p * b q / Real.sqrt ((p : ℝ) * (q : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hfs fun q hq _ =>
                  div_nonneg (mul_nonneg (hb0 p (hsub hp)) (hb0 q (Finset.mem_filter.mp hq).1))
                    (Real.sqrt_nonneg _)
      _ ≤ ∑ p ∈ P₂, ∑ q ∈ P₂.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            b p * b q / Real.sqrt ((p : ℝ) * (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Finset.sum_nonneg fun q hq =>
              div_nonneg (mul_nonneg (hb0 p hp) (hb0 q (Finset.mem_filter.mp hq).1)) (Real.sqrt_nonneg _)
      _ ≤ oRoot ^ 2 / (g : ℝ) := hbd.2.2.2 g hg hodd

/-- Exact `QrTab` mean-square & strip root enclosure contract for chunk `k`,
    definitionally aligned with `SwQrSound.qrTreeOfChunk_valid`. -/
def QrEntryValid (k : ℕ) : Prop :=
  ∀ (idx : ℕ) (sp : QrCertSpec) (mp : ℕ),
    (qrTreeOfChunk k).get idx = some (sp, mp) →
    ∃ qr : QrRoots,
      (chunkQrTabOf k).get idx = some qr ∧
      (∃ q0 qh,
        DecompPrimeL2Bounds (swOddSharpPrimes sp.qLo.val sp.qHi.val)
          (if sp.trans.isPos && sp.qLo == sp.rLo then
            (fun p => if Real.log (p : ℝ) ≤ sp.rHi.val then 1
                      else max 0 ((sp.rHi.val + sp.trans.val - Real.log (p : ℝ)) / sp.trans.val))
          else fun _ => 1) q0 qh ∧
        SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh) ∧
      (∃ r0 rh,
        DecompPrimeL2Bounds (swOddRPrimes sp)
          (if sp.trans.isPos then
            (fun p => if Real.log (p : ℝ) ≤ sp.rHi.val then 1
                      else max 0 ((sp.rHi.val + sp.trans.val - Real.log (p : ℝ)) / sp.trans.val))
          else fun _ => 1) r0 rh ∧
        SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh) ∧
      (sp.checkStrips = true →
        if sp.trans.isPos then
          ∃ e0 e1,
            DecompPrimeL2Bounds (swOddSharpPrimes (sp.rLo.val - sp.midRamp.val) sp.rLo.val) (fun _ => 1) e0 e1 ∧
            SciHi.MemUpper e0 qr.e0 ∧ SciHi.MemUpper e1 qr.e1
        else
          ∃ d1 o1 d2 o2,
            DecompPrimeL2Bounds (swOddSharpPrimes (sp.rLo.val - sp.midRamp.val) sp.rLo.val) (fun _ => 1) d1 o1 ∧
            DecompPrimeL2Bounds (swOddSharpPrimes sp.rHi.val (sp.rHi.val + sp.midRamp.val)) (fun _ => 1) d2 o2 ∧
            SciHi.MemUpper (d1 + d2) qr.e0 ∧
            SciHi.MemUpper (o1 + o2) qr.e1)

/-- Canonical sorted tail prime list for bins `headBinsFor si fp + 1 .. cutoff`. -/
def swCanonicalTail (si fp cutoff : ℕ) : List (ℕ × ℕ) :=
  let h := headBinsFor si fp
  momTailR (fun j => (swBinPrimes si j).sort (· ≤ ·)) h (cutoff - h)

/-- Exact conductor-moment enclosure contract for group `g` in cell `c`, matching `SwMomSound`. -/
def GroupMomValid (c : FiniteCellCert) (g : SwitchGroupCert) : Prop :=
  let cutoff := (g.cap - 1) / 3
  let T := swCanonicalTail c.stepInv c.swFoldPrime cutoff
  let H := (headBlockFor c.stepInv c.swFoldPrime).reverse
  let E_h := ((headBlockFor c.stepInv c.swFoldPrime).map Prod.fst).toFinset
  let P_head := |upperConductorCoeff (headRosserCoeff c.stepInv c.swFoldPrime false g.cap) E_h ∅|
  ∀ sn : ℕ, sn ≤ 4 →
    let tgt : SciHi × SciHi :=
      match sn with
      | 0 => g.m0 | 1 => g.mQuarter | 2 => g.mHalf | 3 => g.mThreeQuarter | _ => g.m1
    !(tgt.1 == SciHi.zero && tgt.2 == SciHi.zero) = true →
    SciHi.MemUpper (momMassR c.swPrimMoments ((sn : ℝ) / 4) T H false g.cap - P_head) tgt.1 ∧
    SciHi.MemUpper (momDegR c.swPrimMoments ((sn : ℝ) / 4) T H false g.cap / (c.stepInv : ℝ)) tgt.2

/-- Exact principal smoothed-mass + `.double` middle-ramp extra contract, matching `SwTripleMassSound`. -/
structure GroupSmoothedMassHyp (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert)
    (N : ℕ) (volRatio sieveGap : ℝ) : Prop where
  core_le :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    (g.families.map fun f =>
      match (qrTreeOfChunk k).get (fwQrIdx f) with
      | some (sp, _) => famCorePrincMass k c N zs sp f
      | none => 0).sum ≤ (g.smoothedMassHi : ℝ) / (SCALE : ℝ)
  dbl_extra_le :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    ∀ f ∈ g.families, ∀ fd qi rIdx sIdx exHi,
      f = .double fd qi rIdx sIdx exHi →
      ∀ sp mp, (qrTreeOfChunk k).get qi = some (sp, mp) →
      famExtraPrincMass k c N zs sp f * (volRatio * (1 + sieveGap)) ≤
        (exHi : ℝ) / (SCALE : ℝ)

/-- Tiny pure-Init guard checking the geometric/target side-conditions not checked in `checkCellFull`
    (all verified `0` failures across all 1,885 cells / 2,565 groups / 12,184 families of `Chunk01..18`). -/
def checkEnvCutLo (k idx : ℕ) (cutQ : RatQ) : Bool :=
  match envLookupBMax k idx with
  | some (w, _, _) =>
    decide (0 < w.1.den) && decide (0 < w.2.1.den) && decide (0 < w.2.2.1.den) &&
    decide (0 < w.2.2.2.1.den) && decide (0 < w.2.2.2.2.den) &&
    RatQ.lt cutQ (w.2.1.sub w.2.2.2.1)
  | none => false

def swMomTargetNZ (tgt : SciHi × SciHi) : Bool :=
  !(tgt.1 == SciHi.zero && tgt.2 == SciHi.zero)

def checkFamDecompExtra (k : ℕ) (yQ cutQ : RatQ) (g : SwitchGroupCert) (f : FamilyWitness) : Bool :=
  match (qrTreeOfChunk k).get (fwQrIdx f) with
  | none => false
  | some (sp, _) =>
    let okSp := sp.qLo.isPos && sp.qHi.isPos && sp.rLo.isPos && sp.rHi.isPos &&
      sp.trans.isNonneg && sp.midRamp.isNonneg &&
      (!ratEq sp.qLo yQ || !sp.trans.isPos)
    match f with
    | .single _ _ sIdx =>
      okSp && checkEnvCutLo k sIdx cutQ &&
      swMomTargetNZ g.m0 && swMomTargetNZ g.mHalf && swMomTargetNZ g.m1
    | .double _ _ rIdx sIdx _ =>
      okSp && checkEnvCutLo k rIdx cutQ && checkEnvCutLo k sIdx cutQ &&
      swMomTargetNZ g.m0 && swMomTargetNZ g.mHalf
    | .hybrid _ sharp _ br0 br1 _ =>
      let checkBr (br : HybridBranch) : Bool :=
        let p := unpack7 br.idxPack
        checkEnvCutLo k p.1 cutQ && checkEnvCutLo k p.2.1 cutQ && checkEnvCutLo k p.2.2.1 cutQ &&
        checkEnvCutLo k p.2.2.2.1 cutQ && checkEnvCutLo k p.2.2.2.2.1 cutQ &&
        checkEnvCutLo k p.2.2.2.2.2.1 cutQ && checkEnvCutLo k p.2.2.2.2.2.2 cutQ
      okSp && sharp && sp.checkStrips && checkBr br0 && checkBr br1 &&
      swMomTargetNZ g.m0 && swMomTargetNZ g.mQuarter && swMomTargetNZ g.mHalf &&
      swMomTargetNZ g.mThreeQuarter && swMomTargetNZ g.m1

def checkGroupDecompExtra (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  let cut := (g.cap - 1) / 3
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let cutQ : RatQ := ⟨cut, c.stepInv⟩
  g.families.all (checkFamDecompExtra k yQ cutQ g)

def checkCellDecompExtra (k : ℕ) (c : FiniteCellCert) : Bool :=
  Nat.ble (headBinsFor c.stepInv c.swFoldPrime) c.zBin &&
  (c.swFoldPrime != 0 || !c.swPrimMoments) &&
  c.switchGroups.all (checkGroupDecompExtra k c)

/-! ## Section 3: Exact `RatQ` & Geometry Helpers -/

theorem ratEq_val {x y : RatQ} (hx : x.WF) (hy : y.WF) (h : ratEq x y = true) :
    x.val = y.val := by
  unfold ratEq at h
  have hZ : x.num * (y.den : ℤ) = y.num * (x.den : ℤ) := beq_iff_eq.mp h
  have hxR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr hy
  unfold RatQ.val
  rw [div_eq_div_iff hxR.ne' hyR.ne']
  exact_mod_cast hZ

theorem checkEnvCutLo_spec {k idx : ℕ} {cutQ : RatQ} {w : EnvWin} {ci md : ℕ}
    (hcut : cutQ.WF) (hget : envLookupBMax k idx = some (w, ci, md))
    (h : checkEnvCutLo k idx cutQ = true) :
    w.1.WF ∧ w.2.1.WF ∧ w.2.2.1.WF ∧ w.2.2.2.1.WF ∧ w.2.2.2.2.WF ∧
    cutQ.val < w.2.1.val - w.2.2.2.1.val := by
  unfold checkEnvCutLo at h
  simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hlt⟩ := h
  have hltR := (RatQ.lt_iff hcut (RatQ.sub_wf w.2.1 w.2.2.2.1)).mp hlt
  rw [RatQ.sub_val h2 h4] at hltR
  exact ⟨h1, h2, h3, h4, h5, hltR⟩

theorem checkFamDecompExtra_okSp {k : ℕ} {yQ cutQ : RatQ} {g : SwitchGroupCert} {f : FamilyWitness}
    {sp : QrCertSpec} {mp : ℕ}
    (hget : (qrTreeOfChunk k).get (fwQrIdx f) = some (sp, mp))
    (h : checkFamDecompExtra k yQ cutQ g f = true) :
    sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
    sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true ∧
    (ratEq sp.qLo yQ = true → sp.trans.isPos = false) := by
  unfold checkFamDecompExtra at h
  simp only [hget] at h
  have hok : (((((sp.qLo.isPos = true ∧ sp.qHi.isPos = true) ∧ sp.rLo.isPos = true) ∧ sp.rHi.isPos = true) ∧
      sp.trans.isNonneg = true) ∧ sp.midRamp.isNonneg = true) ∧
      (!ratEq sp.qLo yQ || !sp.trans.isPos) = true := by
    cases f with
    | single _ _ _ => simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
    | double _ _ _ _ _ => simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
    | hybrid _ _ _ _ _ _ => simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  refine ⟨h1, h2, h3, h4, h5, h6, fun hz => ?_⟩
  rcases h7 with ha | hb
  · rw [hz] at ha; cases ha
  · exact hb

theorem checkFamDecompExtra_sWin {k : ℕ} {yQ cutQ : RatQ} {g : SwitchGroupCert} {f : FamilyWitness}
    (h : checkFamDecompExtra k yQ cutQ g f = true) :
    checkEnvCutLo k (fwSWinIdx f) cutQ = true := by
  unfold checkFamDecompExtra at h
  cases hget : (qrTreeOfChunk k).get (fwQrIdx f) with
  | none => simp [hget] at h
  | some p =>
    rcases p with ⟨sp, mp⟩
    simp only [hget] at h
    cases f with
    | single _ _ sIdx => simp only [fwSWinIdx, Bool.and_eq_true] at h ⊢; exact h.1.1.1.2
    | double _ _ _ sIdx _ => simp only [fwSWinIdx, Bool.and_eq_true] at h ⊢; exact h.1.1.2
    | hybrid _ _ _ br0 _ _ =>
      simp only [fwSWinIdx, unpack7, Bool.and_eq_true] at h ⊢
      exact h.1.1.1.1.1.1.2.1.1.1.1.1.1

theorem checkWinPos_wf {w : EnvWin} (hb_wf : w.2.2.1.WF) (h : checkWinPos w = true) :
    w.2.1.WF ∧ w.2.2.1.WF ∧ w.2.2.2.1.WF ∧ w.2.2.2.2.WF ∧
    0 < w.2.2.2.1.val ∧ 0 < w.2.2.2.2.val ∧
    0 < w.2.1.val - w.2.2.2.1.val ∧ w.2.1.val ≤ w.2.2.1.val := by
  unfold checkWinPos at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsub, hab⟩, hw1⟩, hw2⟩ := h
  have hw1_wf : w.2.2.2.1.WF := (RatQ.isPos_iff.mp hw1).2
  have hw2_wf : w.2.2.2.2.WF := (RatQ.isPos_iff.mp hw2).2
  have hw1_pos : 0 < w.2.2.2.1.val := RatQ.isPos_val hw1
  have hw2_pos : 0 < w.2.2.2.2.val := RatQ.isPos_val hw2
  have ha_wf : w.2.1.WF := by
    by_contra h0
    have hz : w.2.1.den = 0 := by unfold RatQ.WF at h0; lia
    have hsub0 : w.2.1.sub w.2.2.2.1 = ⟨0, 1⟩ := by simp [RatQ.sub, RatQ.mkRed, hz]
    rw [hsub0] at hsub
    have hfl : (⟨0, 1⟩ : RatQ).lt ⟨0, 1⟩ = false := by decide
    rw [hfl] at hsub; cases hsub
  have hab_val : w.2.1.val ≤ w.2.2.1.val := (RatQ.le_iff ha_wf hb_wf).mp hab
  have hsub_val : 0 < w.2.1.val - w.2.2.2.1.val := by
    have h0wf : (⟨0, 1⟩ : RatQ).WF := by show 0 < 1; norm_num
    have hlt := (RatQ.lt_iff h0wf (RatQ.sub_wf w.2.1 w.2.2.2.1)).mp hsub
    rw [RatQ.sub_val ha_wf hw1_wf] at hlt
    simpa [RatQ.val] using hlt
  exact ⟨ha_wf, hb_wf, hw1_wf, hw2_wf, hw1_pos, hw2_pos, hsub_val, hab_val⟩

/-- `.double` trapezoid weight `famRWeight` majorizes `swRWeight` on `swRPrimes`, and `swRPrimes ⊆ famRSet`. -/
theorem famR_majorizes_swR {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {sp : QrCertSpec} {wS : EnvWin} {f : FamilyWitness}
    (hsi : 0 < c.stepInv)
    (hvar : checkFamVariant k c g sp wS f = true)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f = true)
    (hsp_rLo : sp.rLo.WF) (hsp_rHi : sp.rHi.WF)
    (hsp_tr : sp.trans.isNonneg = true) (hsp_mr : sp.midRamp.isNonneg = true) :
    swRPrimes N sp ⊆ famRSet k N sp f ∧
    ∀ r ∈ swRPrimes N sp, swRWeight sp r ≤ famRWeight k sp f r := by
  cases f with
  | single _ _ _ => exact ⟨Finset.Subset.refl _, fun _ _ => le_rfl⟩
  | hybrid _ _ _ _ _ _ => exact ⟨Finset.Subset.refl _, fun _ _ => le_rfl⟩
  | double fd qi rI sI exHi =>
    unfold checkFamVariant at hvar
    cases hget : envLookupBMax k rI with
    | none => simp [hget] at hvar
    | some trip =>
      rcases trip with ⟨wR, ci, md⟩
      simp only [hget, Bool.and_eq_true] at hvar
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hwPos⟩, ha_eq⟩, hb_eq⟩, hmr_eq⟩, htr_eq⟩, _⟩, _⟩ := hvar
      have hwRb_wf : wR.2.2.1.WF := by
        unfold checkFamDecompExtra at hextra
        cases hq : (qrTreeOfChunk k).get qi with
        | none => simp [fwQrIdx, hq] at hextra
        | some p =>
          simp only [fwQrIdx, hq, Bool.and_eq_true] at hextra
          exact (checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hget hextra.1.1.1.2).2.2.1
      obtain ⟨ha_wf, hb_wf, hw1_wf, hw2_wf, hw1_pos, hw2_pos, _, _⟩ := checkWinPos_wf hwRb_wf hwPos
      have htr_wf : sp.trans.WF := (RatQ.isNonneg_iff.mp hsp_tr).2
      have hmr_wf : sp.midRamp.WF := (RatQ.isNonneg_iff.mp hsp_mr).2
      have ha_val : wR.2.1.val = sp.rLo.val := ratEq_val ha_wf hsp_rLo ha_eq
      have hb_val : wR.2.2.1.val = sp.rHi.val := ratEq_val hb_wf hsp_rHi hb_eq
      have hmr_val : wR.2.2.2.1.val = sp.midRamp.val := ratEq_val hw1_wf hmr_wf hmr_eq
      have hsub : swRPrimes N sp ⊆ famRSet k N sp (.double fd qi rI sI exHi) := by
        intro r hr
        unfold famRSet swTrapPrimes; simp only [hget]
        unfold swRPrimes at hr
        rw [mem_swSharpPrimes_log_iff] at hr ⊢
        refine ⟨hr.1, hr.2.1, ?_, ?_⟩
        · rw [ha_val]; linarith [hr.2.2.1]
        · rw [hb_val]
          by_cases htp : sp.trans.isPos = true
          · simp only [htp, ↓reduceIte] at htr_eq
            have hw2_val : wR.2.2.2.2.val = sp.trans.val := ratEq_val hw2_wf htr_wf htr_eq
            have het : effTransVal sp = sp.trans.val := by simp [effTransVal, htp]
            rw [hw2_val]; rw [het] at hr; exact hr.2.2.2
          · have hfl : sp.trans.isPos = false := Bool.eq_false_iff.mpr htp
            have het : effTransVal sp = 0 := by simp [effTransVal, hfl]
            rw [het, add_zero] at hr
            linarith [hr.2.2.2]
      refine ⟨hsub, fun r hr => ?_⟩
      unfold famRWeight; simp only [hget]
      unfold swRPrimes at hr
      rw [mem_swSharpPrimes_log_iff] at hr
      unfold trapezoidWindow
      have hup : rampUp (wR.2.1.val - wR.2.2.2.1.val) wR.2.2.2.1.val (Real.log (r : ℝ)) = 1 := by
        unfold rampUp
        have hle : wR.2.1.val - wR.2.2.2.1.val + wR.2.2.2.1.val ≤ Real.log (r : ℝ) := by
          rw [sub_add_cancel, ha_val]; linarith [hr.2.2.1]
        rw [rampDown_eq_zero_of_ge hw1_pos hle, sub_zero]
      rw [hup, one_mul, hb_val]
      by_cases htp : sp.trans.isPos = true
      · simp only [htp, ↓reduceIte] at htr_eq
        have hw2_val : wR.2.2.2.2.val = sp.trans.val := ratEq_val hw2_wf htr_wf htr_eq
        have het : effTransVal sp = sp.trans.val := by simp [effTransVal, htp]
        have htp_pos : 0 < sp.trans.val := RatQ.isPos_val htp
        unfold swRWeight swTaperWeight
        simp only [het, hw2_val, htp_pos, ↓reduceIte]; exact le_rfl
      · have hfl : sp.trans.isPos = false := Bool.eq_false_iff.mpr htp
        have het : effTransVal sp = 0 := by simp [effTransVal, hfl]
        rw [het, add_zero] at hr
        unfold swRWeight swTaperWeight
        simp only [het, lt_irrefl, ↓reduceIte, rampDown_eq_one_of_le hr.2.2.2]; exact le_rfl

/-! ## Section 4: Exact Disjoint-Permutation Covering of `oneMed` and `zeroMed` -/

/-- Helper: if `S` maps injectively into `T` with `g x ≤ f (φ x)` and `f ≥ 0`, then `∑_S g ≤ ∑_T f`. -/
private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (φ : α → β) (g : α → ℝ) (f : β → ℝ)
    (hmap : ∀ x ∈ S, φ x ∈ T) (hinj : Set.InjOn φ S)
    (hle : ∀ x ∈ S, g x ≤ f (φ x)) (hf0 : ∀ y ∈ T, 0 ≤ f y) :
    ∑ x ∈ S, g x ≤ ∑ y ∈ T, f y := by
  calc ∑ x ∈ S, g x
      ≤ ∑ x ∈ S, f (φ x) := Finset.sum_le_sum hle
    _ = ∑ y ∈ S.image φ, f y := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ y ∈ T, f y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmap) fun y hy _ => hf0 y hy

/-- Helper: two disjoint injections `φ₁, φ₂ : S → T` give `∑_S (g₁ + g₂) ≤ ∑_T f`. -/
private lemma sum_add_le_sum_of_disj_inj {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (φ₁ φ₂ : α → β) (g₁ g₂ : α → ℝ) (f : β → ℝ)
    (hm1 : ∀ x ∈ S, φ₁ x ∈ T) (hm2 : ∀ x ∈ S, φ₂ x ∈ T)
    (hi1 : Set.InjOn φ₁ S) (hi2 : Set.InjOn φ₂ S)
    (hdisj : Disjoint (S.image φ₁) (S.image φ₂))
    (hle1 : ∀ x ∈ S, g₁ x ≤ f (φ₁ x)) (hle2 : ∀ x ∈ S, g₂ x ≤ f (φ₂ x))
    (hf0 : ∀ y ∈ T, 0 ≤ f y) :
    ∑ x ∈ S, (g₁ x + g₂ x) ≤ ∑ y ∈ T, f y := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x ∈ S, g₁ x ≤ ∑ y ∈ S.image φ₁, f y :=
    (Finset.sum_le_sum hle1).trans (le_of_eq (Finset.sum_image (fun a ha b hb h => hi1 ha hb h)).symm)
  have h2 : ∑ x ∈ S, g₂ x ≤ ∑ y ∈ S.image φ₂, f y :=
    (Finset.sum_le_sum hle2).trans (le_of_eq (Finset.sum_image (fun a ha b hb h => hi2 ha hb h)).symm)
  calc (∑ x ∈ S, g₁ x) + (∑ x ∈ S, g₂ x)
      ≤ (∑ y ∈ S.image φ₁, f y) + (∑ y ∈ S.image φ₂, f y) := add_le_add h1 h2
    _ = ∑ y ∈ S.image φ₁ ∪ S.image φ₂, f y := (Finset.sum_union hdisj).symm
    _ ≤ ∑ y ∈ T, f y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset (Finset.image_subset_iff.mpr hm1) (Finset.image_subset_iff.mpr hm2))
        fun y hy _ => hf0 y hy

/-- Exact `oneMed` covering for one verified pair `(f0, f1)` (`fd0 = 4, fd1 = 2`, both `trans = 0`
    and `trans > 0`, and any mix of `.single`/`.double`/`.hybrid`)! -/
theorem famPair_cover_oneMed {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {f0 f1 : FamilyWitness} {sp : QrCertSpec} {mp : ℕ}
    {F : ℕ → ℝ} (hF0 : ∀ m, 0 ≤ F m)
    (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hqr0 : (qrTreeOfChunk k).get (fwQrIdx f0) = some (sp, mp))
    (hpair : checkFamPair k c g f0 f1 = true)
    (he0 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f0 = true)
    (he1 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f1 = true)
    (hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true)
    (hnotZ : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = false)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ t ∈ S, t ∈ oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) ∧
        sp.qLo.val < Real.log (t.1 : ℝ) ∧ Real.log (t.1 : ℝ) ≤ sp.qHi.val) :
    (1 / 2 : ℝ) * ∑ t ∈ S, F (t.1 * t.2.1 * t.2.2) ≤
      (1 / (fwFacDen f0 : ℝ)) *
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f0, ∑ s ∈ famSSet k N f0,
          famRWeight k sp f0 r * famSWeight k f0 s * F (q * r * s)) +
      (1 / (fwFacDen f1 : ℝ)) *
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f1, ∑ s ∈ famSSet k N f1,
          famRWeight k sp f1 r * famSWeight k f1 s * F (q * r * s)) := by
  -- Unpack `checkFamPair`
  unfold checkFamPair at hpair
  cases hqr1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
  | none => simp [hqr0, hqr1] at hpair
  | some p1 =>
    rcases p1 with ⟨sp1, mp1⟩
    simp only [hqr0, hqr1] at hpair
    by_cases hsp_eq : spEq sp sp1 = false
    · simp [hsp_eq] at hpair
    · have hsp_eq_t : spEq sp sp1 = true := Bool.eq_true_of_not_eq_false hsp_eq
      simp only [hsp_eq_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotZ] at hpair
      by_cases hfd_bad : (fwFacDen f0 != 4 || fwFacDen f1 != 2) = true
      · simp [hfd_bad] at hpair
      · have hfd0 : fwFacDen f0 = 4 := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hfd_bad; exact hfd_bad.1
        have hfd1 : fwFacDen f1 = 2 := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hfd_bad; exact hfd_bad.2
        simp only [hfd_bad, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hw0 : envLookupBMax k (fwSWinIdx f0) with
        | none => simp [hw0] at hpair
        | some t0 =>
          cases hw1 : envLookupBMax k (fwSWinIdx f1) with
          | none => simp [hw0, hw1] at hpair
          | some t1 =>
            rcases t0 with ⟨w0, ci0, m0⟩; rcases t1 with ⟨w1, ci1, m1⟩
            simp only [hw0, hw1, Bool.and_eq_true] at hpair
            obtain ⟨⟨⟨⟨⟨⟨⟨_, ok0⟩, okT⟩, ok1a⟩, ok1b⟩, okPos⟩, hvar0⟩, hvar1⟩ := hpair
            obtain ⟨hw0_pos, hw1_pos⟩ := okPos
            have hcut_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
            have hw0b_wf : w0.2.2.1.WF := (checkEnvCutLo_spec hcut_wf hw0 (checkFamDecompExtra_sWin he0)).2.2.1
            have hw1b_wf : w1.2.2.1.WF := (checkEnvCutLo_spec hcut_wf hw1 (checkFamDecompExtra_sWin he1)).2.2.1
            obtain ⟨w0a_wf, w0b_wf, w0l_wf, w0r_wf, w0l_pos, w0r_pos, _, _⟩ := checkWinPos_wf hw0b_wf hw0_pos
            obtain ⟨w1a_wf, w1b_wf, w1l_wf, w1r_wf, w1l_pos, w1r_pos, _, _⟩ := checkWinPos_wf hw1b_wf hw1_pos
            have hqLo_wf := (RatQ.isPos_iff.mp hsp_pos.1).2
            have hqHi_wf := (RatQ.isPos_iff.mp hsp_pos.2.1).2
            have hrLo_wf := (RatQ.isPos_iff.mp hsp_pos.2.2.1).2
            have hrHi_wf := (RatQ.isPos_iff.mp hsp_pos.2.2.2.1).2
            have htr_wf := (RatQ.isNonneg_iff.mp hsp_pos.2.2.2.2.1).2
            have hmr_wf := (RatQ.isNonneg_iff.mp hsp_pos.2.2.2.2.2).2
            have hyQ_wf : (⟨c.yBin, c.stepInv⟩ : RatQ).WF := hsi
            have hbQ_wf : (⟨c.bNum, c.bDen⟩ : RatQ).WF := hbDen
            set expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
            have hexp_wf : expansion.WF := by dsimp [expansion]; cases c.mode <;> norm_num [RatQ.WF]
            have hexp_nn : 0 ≤ expansion.val := by dsimp [expansion]; cases c.mode <;> norm_num [RatQ.val]
            set top : RatQ := (⟨c.bNum, c.bDen⟩ : RatQ).add expansion
            have htop_val : top.val = (c.bNum : ℝ) / (c.bDen : ℝ) + expansion.val := by
              dsimp [top]; rw [RatQ.add_val hbQ_wf hexp_wf]; simp [RatQ.val]
            -- Extract numeric equalities/inequalities from `ok0`, `okT`, `ok1a`, `ok1b`
            have hw0a : w0.2.1.val = sp.rLo.val := ratEq_val w0a_wf hrLo_wf ok0.1.1.1
            have hw0b : w0.2.2.1.val = sp.rHi.val := ratEq_val w0b_wf hrHi_wf ok0.1.1.2
            have hrLo_y : sp.rLo.val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by
              have := ratEq_val hrLo_wf hyQ_wf okT.1.1; simpa [RatQ.val] using this
            have htCut_le : (top.val - sp.qLo.val) / 2 ≤ sp.rHi.val := by
              have hle := (RatQ.le_iff (RatQ.div_wf _ _) hrHi_wf).mp okT.1.2
              rw [RatQ.div_val (RatQ.sub_wf _ _) (RatQ.ofNat_wf 2) (by decide),
                RatQ.sub_val (RatQ.add_wf _ _) hqLo_wf, RatQ.ofNat_val, Nat.cast_ofNat] at hle
              exact hle
            have hw1b : top.val - sp.qLo.val - sp.rLo.val ≤ w1.2.2.1.val := by
              have hle := (RatQ.le_iff (RatQ.sub_wf _ _) w1b_wf).mp ok1b
              rw [RatQ.sub_val (RatQ.sub_wf _ _) hrLo_wf, RatQ.sub_val (RatQ.add_wf _ _) hqLo_wf] at hle
              exact hle
            -- Majorization of `swRPrimes`/`swRWeight` by `famRSet`/`famRWeight` for `f0` and `f1`
            have hmaj0 := famR_majorizes_swR (N := N) hsi hvar0 he0 hrLo_wf hrHi_wf hsp_pos.2.2.2.2.1 hsp_pos.2.2.2.2.2
            have hmaj1 := famR_majorizes_swR (N := N) hsi hvar1 he1 hrLo_wf hrHi_wf hsp_pos.2.2.2.2.1 hsp_pos.2.2.2.2.2
            -- Helper: for any `t = (q, r, s) ∈ S`, extract `log q, log r, log s` inequalities
            have htriple_log : ∀ t ∈ S,
                t.1 ∈ famQSet N sp ∧ t.2.1 ∈ swRPrimes N sp ∧ swRWeight sp t.2.1 = 1 ∧
                t.2.1 ∈ famSSet k N f0 ∧ famSWeight k f0 t.2.1 = 1 ∧
                sp.rLo.val < Real.log (t.2.1 : ℝ) ∧ Real.log (t.2.1 : ℝ) < sp.rHi.val ∧
                Real.log (t.2.1 : ℝ) < Real.log (t.2.2 : ℝ) ∧
                Real.log (t.2.2 : ℝ) < w1.2.2.1.val := by
              intro t ht
              obtain ⟨hmem, hqlo, hqhi⟩ := hS t ht
              rcases mem_oneMedTriples_iff.mp hmem with
                ⟨hq, hr, hs, hqnd, hrnd, hsnd, _, _, hYr, hrs, hprod, _, _⟩
              have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
              have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
              have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
              have hq_mem : t.1 ∈ famQSet N sp :=
                mem_swSharpPrimes_log_iff.mpr ⟨hq, hqnd, hqlo, hqhi⟩
              have hlog_r_gt : sp.rLo.val < Real.log (t.2.1 : ℝ) := by
                rw [hrLo_y]; exact (Real.lt_log_iff_exp_lt hr_pos).mpr hYr
              have hlog_rs : Real.log (t.2.1 : ℝ) < Real.log (t.2.2 : ℝ) :=
                Real.log_lt_log hr_pos (by exact_mod_cast hrs)
              have hsum_lt : Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) < top.val := by
                have hprodR : ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hprod
                have hlp := Real.log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos)) hprodR
                rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hq_pos.ne' hr_pos.ne') hs_pos.ne',
                  Real.log_mul hq_pos.ne' hr_pos.ne'] at hlp
                linarith [hhi, htop_val, hexp_nn]
              have hlog_r_lt : Real.log (t.2.1 : ℝ) < sp.rHi.val := by linarith [htCut_le]
              have hlog_s_lt : Real.log (t.2.2 : ℝ) < w1.2.2.1.val := by linarith [hw1b]
              have hr_mem : t.2.1 ∈ swRPrimes N sp := by
                rw [swRPrimes, mem_swSharpPrimes_log_iff]
                have het_nn : 0 ≤ effTransVal sp := by
                  unfold effTransVal; split_ifs with hp
                  · exact (RatQ.isPos_val hp).le
                  · exact le_rfl
                exact ⟨hr, hrnd, hlog_r_gt, by linarith⟩
              have hr_w1 : swRWeight sp t.2.1 = 1 := by
                unfold swRWeight swTaperWeight
                split_ifs
                · exact rampDown_eq_one_of_le hlog_r_lt.le
                · rfl
              have hr_S0 : t.2.1 ∈ famSSet k N f0 := by
                unfold famSSet; simp only [hw0, swTrapPrimes, mem_swSharpPrimes_log_iff]
                rw [hw0a, hw0b]; exact ⟨hr, hrnd, by linarith, by linarith⟩
              have hr_wS0 : famSWeight k f0 t.2.1 = 1 := by
                unfold famSWeight; simp only [hw0]; unfold trapezoidWindow
                rw [hw0a, hw0b]
                have hu1 : rampUp (sp.rLo.val - w0.2.2.2.1.val) w0.2.2.2.1.val (Real.log (t.2.1 : ℝ)) = 1 := by
                  unfold rampUp
                  rw [rampDown_eq_zero_of_ge w0l_pos (by linarith), sub_zero]
                rw [hu1, one_mul, rampDown_eq_one_of_le hlog_r_lt.le]
              exact ⟨hq_mem, hr_mem, hr_w1, hr_S0, hr_wS0, hlog_r_gt, hlog_r_lt, hlog_rs, hlog_s_lt⟩
            -- Define effective `rampDown` weight `α(t)` for `f0` and `1 - α(t)` for `f1`:
            -- when `trans > 0`, `α(t) = rampDown sp.rHi sp.trans (log s)`;
            -- when `trans = 0`, `α(t) = if log s ≤ sp.rHi then 1 else 0`!
            let α : (ℕ × ℕ × ℕ) → ℝ := fun t => rampDown sp.rHi.val (effTransVal sp) (Real.log (t.2.2 : ℝ))
            have hpart : (1 / 2 : ℝ) * ∑ t ∈ S, F (t.1 * t.2.1 * t.2.2) =
                (1 / 4 : ℝ) * ∑ t ∈ S, (α t * F (t.1 * t.2.1 * t.2.2) + α t * F (t.1 * t.2.1 * t.2.2)) +
                (1 / 2 : ℝ) * ∑ t ∈ S, (1 - α t) * F (t.1 * t.2.1 * t.2.2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
            rw [hpart, hfd0, hfd1]
            have hT0_eq :
                ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f0, ∑ s ∈ famSSet k N f0,
                  famRWeight k sp f0 r * famSWeight k f0 s * F (q * r * s) =
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0,
                  famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              rw [Finset.sum_product, Finset.sum_product]
            have hT1_eq :
                ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f1, ∑ s ∈ famSSet k N f1,
                  famRWeight k sp f1 r * famSWeight k f1 s * F (q * r * s) =
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1,
                  famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              rw [Finset.sum_product, Finset.sum_product]
            rw [hT0_eq, hT1_eq]
            -- Bound Part 1 (`f0`, factor `1/4`) using filter `S_act0 = {t ∈ S | α t > 0}` and 2 disjoint maps!
            have hpart0 :
                ∑ t ∈ S, (α t * F (t.1 * t.2.1 * t.2.2) + α t * F (t.1 * t.2.1 * t.2.2)) ≤
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0,
                  famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              set S_act := S.filter (fun t => 0 < α t)
              have hsub_eq : ∑ t ∈ S, (α t * F (t.1 * t.2.1 * t.2.2) + α t * F (t.1 * t.2.1 * t.2.2)) =
                  ∑ t ∈ S_act, (α t * F (t.1 * t.2.1 * t.2.2) + α t * F (t.1 * t.2.1 * t.2.2)) := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
                have hle0 : α t ≤ 0 := not_lt.mp fun hpos => hnot (Finset.mem_filter.mpr ⟨ht, hpos⟩)
                have h0 : α t = 0 := le_antisymm hle0 (rampDown_nonneg _ _ _)
                simp [h0]
              rw [hsub_eq]
              have hact_s : ∀ t ∈ S_act, t.2.2 ∈ swRPrimes N sp ∧ swRWeight sp t.2.2 = α t ∧
                  t.2.2 ∈ famSSet k N f0 ∧ α t ≤ famSWeight k f0 t.2.2 := by
                intro t ht
                obtain ⟨htS, hpos⟩ := Finset.mem_filter.mp ht
                obtain ⟨hmem, _, _⟩ := hS t htS
                rcases mem_oneMedTriples_iff.mp hmem with ⟨_, _, hs, _, _, hsnd, _, _, _, _, _, _, _⟩
                obtain ⟨_, _, _, _, _, hlr_gt, _, hlr_lt_s, _⟩ := htriple_log t htS
                have hlog_s_gt : sp.rLo.val < Real.log (t.2.2 : ℝ) := hlr_gt.trans hlr_lt_s
                by_cases htp : sp.trans.isPos = true
                · have het : effTransVal sp = sp.trans.val := by simp [effTransVal, htp]
                  have htp_pos : 0 < sp.trans.val := RatQ.isPos_val htp
                  have hs_lt_top : Real.log (t.2.2 : ℝ) < sp.rHi.val + sp.trans.val := by
                    by_contra hge; push Not at hge
                    have h0 : α t = 0 := by dsimp [α]; rw [het]; exact rampDown_eq_zero_of_ge htp_pos hge
                    linarith
                  have hs_R : t.2.2 ∈ swRPrimes N sp := by
                    rw [swRPrimes, mem_swSharpPrimes_log_iff, het]
                    exact ⟨hs, hsnd, hlog_s_gt, hs_lt_top.le⟩
                  have hs_wR : swRWeight sp t.2.2 = α t := by
                    unfold swRWeight swTaperWeight; dsimp [α]; simp only [het, htp_pos, ↓reduceIte]
                  simp only [htp, ↓reduceIte] at ok0
                  have hw0r : w0.2.2.2.2.val = sp.trans.val := ratEq_val w0r_wf htr_wf ok0.2
                  have hs_S0 : t.2.2 ∈ famSSet k N f0 := by
                    unfold famSSet; simp only [hw0, swTrapPrimes, mem_swSharpPrimes_log_iff]
                    rw [hw0a, hw0b, hw0r]; exact ⟨hs, hsnd, by linarith, hs_lt_top.le⟩
                  have hs_wS0 : α t ≤ famSWeight k f0 t.2.2 := by
                    unfold famSWeight; simp only [hw0]; unfold trapezoidWindow
                    rw [hw0a, hw0b, hw0r]
                    have hu1 : rampUp (sp.rLo.val - w0.2.2.2.1.val) w0.2.2.2.1.val (Real.log (t.2.2 : ℝ)) = 1 := by
                      unfold rampUp; rw [rampDown_eq_zero_of_ge w0l_pos (by linarith), sub_zero]
                    rw [hu1, one_mul]; dsimp [α]; rw [het]
                  exact ⟨hs_R, hs_wR, hs_S0, hs_wS0⟩
                · have hfl : sp.trans.isPos = false := Bool.eq_false_iff.mpr htp
                  have het : effTransVal sp = 0 := by simp [effTransVal, hfl]
                  have hs_le : Real.log (t.2.2 : ℝ) ≤ sp.rHi.val := by
                    by_contra hgt; push Not at hgt
                    have h0 : α t = 0 := by
                      dsimp [α]; rw [het]; unfold rampDown; simp [not_le.mpr hgt]
                    linarith
                  have hα1 : α t = 1 := by dsimp [α]; rw [het]; exact rampDown_eq_one_of_le hs_le
                  have hs_R : t.2.2 ∈ swRPrimes N sp := by
                    rw [swRPrimes, mem_swSharpPrimes_log_iff, het, add_zero]
                    exact ⟨hs, hsnd, hlog_s_gt, hs_le⟩
                  have hs_wR : swRWeight sp t.2.2 = α t := by
                    unfold swRWeight swTaperWeight; simp [het, hα1]
                  have hs_S0 : t.2.2 ∈ famSSet k N f0 := by
                    unfold famSSet; simp only [hw0, swTrapPrimes, mem_swSharpPrimes_log_iff]
                    rw [hw0a, hw0b]; exact ⟨hs, hsnd, by linarith, by linarith⟩
                  have hs_wS0 : α t ≤ famSWeight k f0 t.2.2 := by
                    unfold famSWeight; simp only [hw0]; unfold trapezoidWindow
                    rw [hw0a, hw0b]
                    have hu1 : rampUp (sp.rLo.val - w0.2.2.2.1.val) w0.2.2.2.1.val (Real.log (t.2.2 : ℝ)) = 1 := by
                      unfold rampUp; rw [rampDown_eq_zero_of_ge w0l_pos (by linarith), sub_zero]
                    rw [hu1, one_mul, rampDown_eq_one_of_le hs_le, hα1]
                  exact ⟨hs_R, hs_wR, hs_S0, hs_wS0⟩
              refine sum_add_le_sum_of_disj_inj S_act
                ((famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0)
                (fun t => ((t.1, t.2.1), t.2.2)) (fun t => ((t.1, t.2.2), t.2.1))
                (fun t => α t * F (t.1 * t.2.1 * t.2.2)) (fun t => α t * F (t.1 * t.2.1 * t.2.2))
                (fun x => famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2))
                ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro t ht
                have htS := (Finset.mem_filter.mp ht).1
                obtain ⟨hqm, hrm, _, _, _, _, _, _, _⟩ := htriple_log t htS
                obtain ⟨_, _, hsS, _⟩ := hact_s t ht
                exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hqm, hmaj0.1 hrm⟩, hsS⟩
              · intro t ht
                have htS := (Finset.mem_filter.mp ht).1
                obtain ⟨hqm, _, _, hrS, _, _, _, _, _⟩ := htriple_log t htS
                obtain ⟨hsR, _, _, _⟩ := hact_s t ht
                exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hqm, hmaj0.1 hsR⟩, hrS⟩
              · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
              · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
              · rw [Finset.disjoint_left]
                intro y hy1 hy2
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
                obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hy2
                simp only [Prod.mk.injEq] at heq
                have ha_lt : a.2.1 < a.2.2 := (mem_oneMedTriples_iff.mp (hS a (Finset.mem_filter.mp ha).1).1).2.2.2.2.2.2.2.2.2.1
                have hb_lt : b.2.1 < b.2.2 := (mem_oneMedTriples_iff.mp (hS b (Finset.mem_filter.mp hb).1).1).2.2.2.2.2.2.2.2.2.1
                lia
              · intro t ht
                have htS := (Finset.mem_filter.mp ht).1
                obtain ⟨_, hrm, hrw1, _, _, _, _, _, _⟩ := htriple_log t htS
                obtain ⟨_, _, _, hsw⟩ := hact_s t ht
                have h1 : 1 ≤ famRWeight k sp f0 t.2.1 := hrw1 ▸ hmaj0.2 t.2.1 hrm
                have hα0 : 0 ≤ α t := rampDown_nonneg _ _ _
                have hmul : α t ≤ famRWeight k sp f0 t.2.1 * famSWeight k f0 t.2.2 := by
                  nlinarith only [h1, hsw, hα0]
                exact mul_le_mul_of_nonneg_right hmul (hF0 _)
              · intro t ht
                have htS := (Finset.mem_filter.mp ht).1
                obtain ⟨_, _, _, _, hrwS, _, _, _, _⟩ := htriple_log t htS
                obtain ⟨hsR, hswR, _, _⟩ := hact_s t ht
                have h1 : α t ≤ famRWeight k sp f0 t.2.2 := hswR ▸ hmaj0.2 t.2.2 hsR
                have hcomm : t.1 * t.2.2 * t.2.1 = t.1 * t.2.1 * t.2.2 := by ring
                rw [hcomm, hrwS, mul_one]
                exact mul_le_mul_of_nonneg_right h1 (hF0 _)
              · intro y _
                exact mul_nonneg (mul_nonneg (famRWeight_nonneg k sp f0 _) (famSWeight_nonneg k f0 _)) (hF0 _)
            -- Bound Part 2 (`f1`, factor `1/2`) using filter `S_act1 = {t ∈ S | 0 < 1 - α t}`!
            have hpart1 :
                ∑ t ∈ S, (1 - α t) * F (t.1 * t.2.1 * t.2.2) ≤
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1,
                  famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              set S_act := S.filter (fun t => 0 < 1 - α t)
              have hsub_eq : ∑ t ∈ S, (1 - α t) * F (t.1 * t.2.1 * t.2.2) =
                  ∑ t ∈ S_act, (1 - α t) * F (t.1 * t.2.1 * t.2.2) := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
                have hle0 : 1 - α t ≤ 0 := not_lt.mp fun hpos => hnot (Finset.mem_filter.mpr ⟨ht, hpos⟩)
                have hnn : 0 ≤ 1 - α t := by linarith [rampDown_le_one sp.rHi.val (effTransVal sp) (Real.log (t.2.2 : ℝ))]
                have h0 : 1 - α t = 0 := le_antisymm hle0 hnn
                simp [h0]
              rw [hsub_eq]
              refine sum_le_sum_of_injOn S_act
                ((famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1)
                (fun t => ((t.1, t.2.1), t.2.2))
                (fun t => (1 - α t) * F (t.1 * t.2.1 * t.2.2))
                (fun x => famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2))
                ?_ ?_ ?_ ?_
              · intro t ht
                obtain ⟨htS, hpos⟩ := Finset.mem_filter.mp ht
                obtain ⟨hmem, _, _⟩ := hS t htS
                rcases mem_oneMedTriples_iff.mp hmem with ⟨_, _, hs, _, _, hsnd, _, _, _, _, _, _, _⟩
                obtain ⟨hqm, hrm, _, _, _, _, _, _, hls_lt⟩ := htriple_log t htS
                have hs_gt : sp.rHi.val < Real.log (t.2.2 : ℝ) := by
                  by_contra hle; push Not at hle
                  have h1 : α t = 1 := rampDown_eq_one_of_le hle
                  linarith
                have hs_S1 : t.2.2 ∈ famSSet k N f1 := by
                  unfold famSSet; simp only [hw1, swTrapPrimes, mem_swSharpPrimes_log_iff]
                  refine ⟨hs, hsnd, ?_, by linarith⟩
                  by_cases htp : sp.trans.isPos = true
                  · simp only [htp, ↓reduceIte, Bool.and_eq_true] at ok1a
                    have hsub := ratEq_val (RatQ.sub_wf _ _) hrHi_wf ok1a.1
                    rw [RatQ.sub_val w1a_wf w1l_wf] at hsub
                    linarith
                  · have hfl : sp.trans.isPos = false := Bool.eq_false_iff.mpr htp
                    simp only [hfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ok1a
                    have ha1 := ratEq_val w1a_wf hrHi_wf ok1a.1
                    linarith
                exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hqm, hmaj1.1 hrm⟩, hs_S1⟩
              · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
              · intro t ht
                obtain ⟨htS, hpos⟩ := Finset.mem_filter.mp ht
                obtain ⟨_, hrm, hrw1, _, _, _, _, _, hls_lt⟩ := htriple_log t htS
                have hs_gt : sp.rHi.val < Real.log (t.2.2 : ℝ) := by
                  by_contra hle; push Not at hle
                  have h1 : α t = 1 := rampDown_eq_one_of_le hle
                  linarith
                have h1 : 1 ≤ famRWeight k sp f1 t.2.1 := hrw1 ▸ hmaj1.2 t.2.1 hrm
                have hwS1 : 1 - α t ≤ famSWeight k f1 t.2.2 := by
                  unfold famSWeight; simp only [hw1]; unfold trapezoidWindow
                  rw [rampDown_eq_one_of_le hls_lt.le, mul_one]
                  by_cases htp : sp.trans.isPos = true
                  · simp only [htp, ↓reduceIte, Bool.and_eq_true] at ok1a
                    have hsub := ratEq_val (RatQ.sub_wf _ _) hrHi_wf ok1a.1
                    rw [RatQ.sub_val w1a_wf w1l_wf] at hsub
                    have hwl := ratEq_val w1l_wf htr_wf ok1a.2
                    have het : effTransVal sp = sp.trans.val := by simp [effTransVal, htp]
                    rw [hsub, hwl]; unfold rampUp; dsimp [α]; rw [het]
                  · have hfl : sp.trans.isPos = false := Bool.eq_false_iff.mpr htp
                    simp only [hfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ok1a
                    have ha1 := ratEq_val w1a_wf hrHi_wf ok1a.1
                    have hu1 : rampUp (w1.2.1.val - w1.2.2.2.1.val) w1.2.2.2.1.val (Real.log (t.2.2 : ℝ)) = 1 := by
                      unfold rampUp
                      rw [rampDown_eq_zero_of_ge w1l_pos (by linarith), sub_zero]
                    rw [hu1]
                    linarith [rampDown_nonneg sp.rHi.val (effTransVal sp) (Real.log (t.2.2 : ℝ))]
                have hmul : 1 - α t ≤ famRWeight k sp f1 t.2.1 * famSWeight k f1 t.2.2 := by
                  nlinarith only [h1, hwS1, hpos]
                exact mul_le_mul_of_nonneg_right hmul (hF0 _)
              · intro y _
                exact mul_nonneg (mul_nonneg (famRWeight_nonneg k sp f1 _) (famSWeight_nonneg k f1 _)) (hF0 _)
            have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
            have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [h4, h2]
            exact add_le_add (mul_le_mul_of_nonneg_left hpart0 (by norm_num))
              (mul_le_mul_of_nonneg_left hpart1 (by norm_num))

/-- Exact `zeroMed` covering for one verified zero-medium pair `(f0, f1)` (`fd0 = 6, fd1 = 2`,
    `sp.trans.isPos = false`, using 6 disjoint permutations on `s ≤ exp sp.rHi` and 2 on `s > exp sp.rHi`)! -/
private lemma six_perms_disjoint (S : Finset (ℕ × ℕ × ℕ))
    (hord : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    let perms : Fin 6 → (ℕ × ℕ × ℕ) → (ℕ × ℕ) × ℕ
      | 0 => fun t => ((t.1, t.2.1), t.2.2)
      | 1 => fun t => ((t.1, t.2.2), t.2.1)
      | 2 => fun t => ((t.2.1, t.1), t.2.2)
      | 3 => fun t => ((t.2.1, t.2.2), t.1)
      | 4 => fun t => ((t.2.2, t.1), t.2.1)
      | 5 => fun t => ((t.2.2, t.2.1), t.1)
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun i => S.image (perms i)) := by
  intro perms i _ j _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hy2
  obtain ⟨ha1, ha2⟩ := hord a ha
  obtain ⟨hb1, hb2⟩ := hord b hb
  fin_cases i <;> fin_cases j <;>
    simp only [perms, Prod.mk.injEq] at heq hne <;>
    first | exact hne rfl | (rcases heq with ⟨⟨e1, e2⟩, e3⟩; lia)

theorem famPair_cover_zeroMed {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {f0 f1 : FamilyWitness} {sp : QrCertSpec} {mp : ℕ}
    {F : ℕ → ℝ} (hF0 : ∀ m, 0 ≤ F m)
    (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hqr0 : (qrTreeOfChunk k).get (fwQrIdx f0) = some (sp, mp))
    (hpair : checkFamPair k c g f0 f1 = true)
    (he0 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f0 = true)
    (he1 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f1 = true)
    (hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true)
    (hisZ : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = true)
    (hnoTr : sp.trans.isPos = false) :
    ∑ t ∈ zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))), F (t.1 * t.2.1 * t.2.2) ≤
      (1 / (fwFacDen f0 : ℝ)) *
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f0, ∑ s ∈ famSSet k N f0,
          famRWeight k sp f0 r * famSWeight k f0 s * F (q * r * s)) +
      (1 / (fwFacDen f1 : ℝ)) *
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f1, ∑ s ∈ famSSet k N f1,
          famRWeight k sp f1 r * famSWeight k f1 s * F (q * r * s)) := by
  unfold checkFamPair at hpair
  cases hqr1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
  | none => simp [hqr0, hqr1] at hpair
  | some p1 =>
    rcases p1 with ⟨sp1, mp1⟩
    simp only [hqr0, hqr1] at hpair
    by_cases hsp_eq : spEq sp sp1 = false
    · simp [hsp_eq] at hpair
    · have hsp_eq_t : spEq sp sp1 = true := Bool.eq_true_of_not_eq_false hsp_eq
      simp only [hsp_eq_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hisZ] at hpair
      by_cases hfd_bad : (fwFacDen f0 != 6 || fwFacDen f1 != 2) = true
      · simp [hfd_bad] at hpair
      · have hfd0 : fwFacDen f0 = 6 := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hfd_bad; exact hfd_bad.1
        have hfd1 : fwFacDen f1 = 2 := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hfd_bad; exact hfd_bad.2
        simp only [hfd_bad, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hw0 : envLookupBMax k (fwSWinIdx f0) with
        | none => simp [hw0] at hpair
        | some t0 =>
          cases hw1 : envLookupBMax k (fwSWinIdx f1) with
          | none => simp [hw0, hw1] at hpair
          | some t1 =>
            rcases t0 with ⟨w0, ci0, m0⟩; rcases t1 with ⟨w1, ci1, m1⟩
            simp only [hw0, hw1, Bool.and_eq_true] at hpair
            obtain ⟨⟨⟨⟨⟨⟨⟨_, ok0⟩, okT⟩, ok1a⟩, ok1b⟩, okPos⟩, hvar0⟩, hvar1⟩ := hpair
            obtain ⟨hw0_pos, hw1_pos⟩ := okPos
            have hcut_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
            have hw0b_wf : w0.2.2.1.WF := (checkEnvCutLo_spec hcut_wf hw0 (checkFamDecompExtra_sWin he0)).2.2.1
            have hw1b_wf : w1.2.2.1.WF := (checkEnvCutLo_spec hcut_wf hw1 (checkFamDecompExtra_sWin he1)).2.2.1
            obtain ⟨w0a_wf, w0b_wf, w0l_wf, w0r_wf, w0l_pos, w0r_pos, _, _⟩ := checkWinPos_wf hw0b_wf hw0_pos
            obtain ⟨w1a_wf, w1b_wf, w1l_wf, w1r_wf, w1l_pos, w1r_pos, _, _⟩ := checkWinPos_wf hw1b_wf hw1_pos
            have hqLo_wf := (RatQ.isPos_iff.mp hsp_pos.1).2
            have hqHi_wf := (RatQ.isPos_iff.mp hsp_pos.2.1).2
            have hrLo_wf := (RatQ.isPos_iff.mp hsp_pos.2.2.1).2
            have hrHi_wf := (RatQ.isPos_iff.mp hsp_pos.2.2.2.1).2
            have hyQ_wf : (⟨c.yBin, c.stepInv⟩ : RatQ).WF := hsi
            have hbQ_wf : (⟨c.bNum, c.bDen⟩ : RatQ).WF := hbDen
            set expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
            have hexp_wf : expansion.WF := by dsimp [expansion]; cases c.mode <;> norm_num [RatQ.WF]
            have hexp_nn : 0 ≤ expansion.val := by dsimp [expansion]; cases c.mode <;> norm_num [RatQ.val]
            set top : RatQ := (⟨c.bNum, c.bDen⟩ : RatQ).add expansion
            have htop_val : top.val = (c.bNum : ℝ) / (c.bDen : ℝ) + expansion.val := by
              dsimp [top]; rw [RatQ.add_val hbQ_wf hexp_wf]; simp [RatQ.val]
            simp only [Bool.and_eq_true, hnoTr, Bool.false_eq_true, ↓reduceIte] at ok0 okT ok1a
            have hw0a : w0.2.1.val = sp.rLo.val := ratEq_val w0a_wf hrLo_wf ok0.1.1.1
            have hw0b : w0.2.2.1.val = sp.rHi.val := ratEq_val w0b_wf hrHi_wf ok0.1.1.2
            have hw1a : w1.2.1.val = sp.rHi.val := ratEq_val w1a_wf hrHi_wf ok1a.1
            have hqLo_y : sp.qLo.val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by
              have := ratEq_val hqLo_wf hyQ_wf hisZ; simpa [RatQ.val] using this
            have hrLo_y : sp.rLo.val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by
              have := ratEq_val hrLo_wf hyQ_wf okT.1.1; simpa [RatQ.val] using this
            have hqHi_rHi : sp.qHi.val = sp.rHi.val := ratEq_val hqHi_wf hrHi_wf okT.2.2
            have htCut_le : (top.val - sp.qLo.val) / 2 ≤ sp.rHi.val := by
              have hle := (RatQ.le_iff (RatQ.div_wf _ _) hrHi_wf).mp okT.1.2
              rw [RatQ.div_val (RatQ.sub_wf _ _) (RatQ.ofNat_wf 2) (by decide),
                RatQ.sub_val (RatQ.add_wf _ _) hqLo_wf, RatQ.ofNat_val, Nat.cast_ofNat] at hle
              exact hle
            have hw1b : top.val - sp.qLo.val - sp.rLo.val ≤ w1.2.2.1.val := by
              have hle := (RatQ.le_iff (RatQ.sub_wf _ _) w1b_wf).mp ok1b
              rw [RatQ.sub_val (RatQ.sub_wf _ _) hrLo_wf, RatQ.sub_val (RatQ.add_wf _ _) hqLo_wf] at hle
              exact hle
            have hmaj0 := famR_majorizes_swR (N := N) hsi hvar0 he0 hrLo_wf hrHi_wf hsp_pos.2.2.2.2.1 hsp_pos.2.2.2.2.2
            have hmaj1 := famR_majorizes_swR (N := N) hsi hvar1 he1 hrLo_wf hrHi_wf hsp_pos.2.2.2.2.1 hsp_pos.2.2.2.2.2
            have het0 : effTransVal sp = 0 := by simp [effTransVal, hnoTr]
            -- For any prime `p` with `sp.rLo.val < log p ≤ sp.rHi.val`, `p ∈ Q`, `p ∈ R0`, `p ∈ R1`, `p ∈ S0` with weights `≥ 1`!
            have hshort_p : ∀ p : ℕ, p.Prime → ¬ p ∣ N → sp.rLo.val < Real.log (p : ℝ) → Real.log (p : ℝ) ≤ sp.rHi.val →
                p ∈ famQSet N sp ∧ p ∈ famRSet k N sp f0 ∧ 1 ≤ famRWeight k sp f0 p ∧
                p ∈ famRSet k N sp f1 ∧ 1 ≤ famRWeight k sp f1 p ∧
                p ∈ famSSet k N f0 ∧ famSWeight k f0 p = 1 := by
              intro p hp hpnd hlo hle
              have hpQ : p ∈ famQSet N sp := by
                rw [famQSet, mem_swSharpPrimes_log_iff, hqLo_y, ← hrLo_y, hqHi_rHi]
                exact ⟨hp, hpnd, hlo, hle⟩
              have hpR : p ∈ swRPrimes N sp := by
                rw [swRPrimes, mem_swSharpPrimes_log_iff, het0, add_zero]
                exact ⟨hp, hpnd, hlo, hle⟩
              have hpw : swRWeight sp p = 1 := by
                unfold swRWeight swTaperWeight; simp [het0]
              have hpS0 : p ∈ famSSet k N f0 := by
                unfold famSSet; simp only [hw0, swTrapPrimes, mem_swSharpPrimes_log_iff, hw0a, hw0b]
                exact ⟨hp, hpnd, by linarith, by linarith⟩
              have hpwS0 : famSWeight k f0 p = 1 := by
                unfold famSWeight; simp only [hw0]; unfold trapezoidWindow; rw [hw0a, hw0b]
                have hu1 : rampUp (sp.rLo.val - w0.2.2.2.1.val) w0.2.2.2.1.val (Real.log (p : ℝ)) = 1 := by
                  unfold rampUp; rw [rampDown_eq_zero_of_ge w0l_pos (by linarith), sub_zero]
                rw [hu1, one_mul, rampDown_eq_one_of_le hle]
              exact ⟨hpQ, hmaj0.1 hpR, hpw ▸ hmaj0.2 p hpR, hmaj1.1 hpR, hpw ▸ hmaj1.2 p hpR, hpS0, hpwS0⟩
            -- Split `zeroMedTriples` into `S_sh` (`log s ≤ sp.rHi`) and `S_lg` (`sp.rHi < log s`)
            set ZT := zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))
            set S_sh := ZT.filter (fun t => Real.log (t.2.2 : ℝ) ≤ sp.rHi.val)
            set S_lg := ZT.filter (fun t => sp.rHi.val < Real.log (t.2.2 : ℝ))
            have hsplit : ∑ t ∈ ZT, F (t.1 * t.2.1 * t.2.2) =
                (∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2)) + (∑ t ∈ S_lg, F (t.1 * t.2.1 * t.2.2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not ZT (fun t => Real.log (t.2.2 : ℝ) ≤ sp.rHi.val)]
              congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext t; simp [S_lg, not_le]
            -- For any `t = (q, r, s) ∈ ZT`, `sp.rLo < log q < log r < sp.rHi` and `log s < w1.b`!
            have hzt_log : ∀ t ∈ ZT,
                sp.rLo.val < Real.log (t.1 : ℝ) ∧ Real.log (t.1 : ℝ) < Real.log (t.2.1 : ℝ) ∧
                Real.log (t.2.1 : ℝ) < sp.rHi.val ∧ Real.log (t.2.1 : ℝ) < Real.log (t.2.2 : ℝ) ∧
                Real.log (t.2.2 : ℝ) < w1.2.2.1.val := by
              intro t ht
              rcases mem_zeroMedTriples_iff.mp ht with ⟨hq, hr, hs, _, _, _, hYq, hqr, hrs, hprod, _, _⟩
              have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
              have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
              have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
              have hq_gt : sp.rLo.val < Real.log (t.1 : ℝ) := by
                rw [hrLo_y]; exact (Real.lt_log_iff_exp_lt hq_pos).mpr hYq
              have hqr_l : Real.log (t.1 : ℝ) < Real.log (t.2.1 : ℝ) := Real.log_lt_log hq_pos (by exact_mod_cast hqr)
              have hrs_l : Real.log (t.2.1 : ℝ) < Real.log (t.2.2 : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
              have hsum_lt : Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) < top.val := by
                have hprodR : ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hprod
                have hlp := Real.log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos)) hprodR
                rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hq_pos.ne' hr_pos.ne') hs_pos.ne',
                  Real.log_mul hq_pos.ne' hr_pos.ne'] at hlp
                linarith [hhi, htop_val, hexp_nn]
              exact ⟨hq_gt, hqr_l, by linarith [htCut_le, hqLo_y, hrLo_y], hrs_l, by linarith [hw1b, hqLo_y, hrLo_y]⟩
            rw [hsplit, hfd0, hfd1]
            have hT0_eq :
                ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f0, ∑ s ∈ famSSet k N f0,
                  famRWeight k sp f0 r * famSWeight k f0 s * F (q * r * s) =
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0,
                  famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              rw [Finset.sum_product, Finset.sum_product]
            have hT1_eq :
                ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f1, ∑ s ∈ famSSet k N f1,
                  famRWeight k sp f1 r * famSWeight k f1 s * F (q * r * s) =
                ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1,
                  famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              rw [Finset.sum_product, Finset.sum_product]
            rw [hT0_eq, hT1_eq]
            -- Part 1 (`S_sh` via 6 disjoint permutations into `Q × R0 × S0`)!
            have hsh_bd : ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2) ≤
                (1 / ((6 : ℕ) : ℝ)) * ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0,
                  famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              set T0 := (famQSet N sp ×ˢ famRSet k N sp f0) ×ˢ famSSet k N f0
              let gT : (ℕ × ℕ) × ℕ → ℝ := fun x => famRWeight k sp f0 x.1.2 * famSWeight k f0 x.2 * F (x.1.1 * x.1.2 * x.2)
              have hgT0 : ∀ x ∈ T0, 0 ≤ gT x := fun x _ =>
                mul_nonneg (mul_nonneg (famRWeight_nonneg k sp f0 _) (famSWeight_nonneg k f0 _)) (hF0 _)
              let p1 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.1, t.2.1), t.2.2)
              let p2 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.1, t.2.2), t.2.1)
              let p3 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.2.1, t.1), t.2.2)
              let p4 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.2.1, t.2.2), t.1)
              let p5 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.2.2, t.1), t.2.1)
              let p6 : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.2.2, t.2.1), t.1)
              have hall_ok : ∀ t ∈ S_sh,
                  (p1 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p1 t)) ∧
                  (p2 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p2 t)) ∧
                  (p3 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p3 t)) ∧
                  (p4 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p4 t)) ∧
                  (p5 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p5 t)) ∧
                  (p6 t ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT (p6 t)) := by
                intro t ht
                obtain ⟨htZ, hs_le⟩ := Finset.mem_filter.mp ht
                rcases mem_zeroMedTriples_iff.mp htZ with ⟨hq, hr, hs, hqnd, hrnd, hsnd, _, _, _, _, _, _⟩
                obtain ⟨hlq, hlqr, hlr, hlrs, _⟩ := hzt_log t htZ
                have hQ := hshort_p t.1 hq hqnd hlq (hlqr.trans hlr).le
                have hR := hshort_p t.2.1 hr hrnd (hlq.trans hlqr) hlr.le
                have hS := hshort_p t.2.2 hs hsnd ((hlq.trans hlqr).trans hlrs) hs_le
                have hmk : ∀ a b d, a ∈ famQSet N sp → b ∈ famRSet k N sp f0 → 1 ≤ famRWeight k sp f0 b →
                    d ∈ famSSet k N f0 → famSWeight k f0 d = 1 → a * b * d = t.1 * t.2.1 * t.2.2 →
                    ((a, b), d) ∈ T0 ∧ F (t.1 * t.2.1 * t.2.2) ≤ gT ((a, b), d) := by
                  intro a b d ha hb hwb hd hwd heq
                  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hd⟩, ?_⟩
                  dsimp [gT]; rw [heq, hwd, mul_one]
                  have := mul_le_mul_of_nonneg_right hwb (hF0 (t.1 * t.2.1 * t.2.2))
                  rwa [one_mul] at this
                exact ⟨hmk _ _ _ hQ.1 hR.2.1 hR.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2 rfl,
                  hmk _ _ _ hQ.1 hS.2.1 hS.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2 (by ring),
                  hmk _ _ _ hR.1 hQ.2.1 hQ.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2 (by ring),
                  hmk _ _ _ hR.1 hS.2.1 hS.2.2.1 hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (by ring),
                  hmk _ _ _ hS.1 hQ.2.1 hQ.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2 (by ring),
                  hmk _ _ _ hS.1 hR.2.1 hR.2.2.1 hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (by ring)⟩
              have hord : ∀ t ∈ S_sh, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht => by
                have := mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht).1
                exact ⟨this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1⟩
              -- Pack 6 images as `Finset.biUnion` over `Fin 6` so pairwise disjointness is 1 clean proof!
              let perms : Fin 6 → (ℕ × ℕ × ℕ) → (ℕ × ℕ) × ℕ
                | 0 => p1 | 1 => p2 | 2 => p3 | 3 => p4 | 4 => p5 | 5 => p6
              have hdisj6 : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun i => S_sh.image (perms i)) :=
                six_perms_disjoint S_sh hord
              have hsum6 : 6 * ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2) ≤ ∑ x ∈ T0, gT x := by
                have h6 : 6 * ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2) =
                    ∑ _i : Fin 6, ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
                rw [h6]
                have hstep : ∀ i : Fin 6, ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2) ≤ ∑ x ∈ S_sh.image (perms i), gT x := by
                  intro i
                  have hinj : Set.InjOn (perms i) S_sh := by
                    intro a _ b _ h
                    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
                    fin_cases i <;>
                      (simp only [perms, p1, p2, p3, p4, p5, p6, Prod.mk.injEq] at h;
                       rcases h with ⟨⟨e1, e2⟩, e3⟩; subst e1; subst e2; subst e3; rfl)
                  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
                  refine Finset.sum_le_sum fun t ht => ?_
                  have ha := hall_ok t ht
                  fin_cases i
                  · exact ha.1.2
                  · exact ha.2.1.2
                  · exact ha.2.2.1.2
                  · exact ha.2.2.2.1.2
                  · exact ha.2.2.2.2.1.2
                  · exact ha.2.2.2.2.2.2
                calc ∑ i : Fin 6, ∑ t ∈ S_sh, F (t.1 * t.2.1 * t.2.2)
                    ≤ ∑ i : Fin 6, ∑ x ∈ S_sh.image (perms i), gT x := Finset.sum_le_sum fun i _ => hstep i
                  _ = ∑ x ∈ Finset.univ.biUnion (fun i : Fin 6 => S_sh.image (perms i)), gT x :=
                      (Finset.sum_biUnion hdisj6).symm
                  _ ≤ ∑ x ∈ T0, gT x := Finset.sum_le_sum_of_subset_of_nonneg (by
                      intro x hx
                      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
                      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxi
                      have ha := hall_ok t ht
                      fin_cases i
                      · exact ha.1.1
                      · exact ha.2.1.1
                      · exact ha.2.2.1.1
                      · exact ha.2.2.2.1.1
                      · exact ha.2.2.2.2.1.1
                      · exact ha.2.2.2.2.2.1) fun x hx _ => hgT0 x hx
              have : ((6 : ℕ) : ℝ) = 6 := by norm_num
              rw [this]; linarith
            -- Part 2 (`S_lg` via 2 disjoint permutations `(q, r, s)` and `(r, q, s)` into `Q × R1 × S1`)!
            have hlg_bd : ∑ t ∈ S_lg, F (t.1 * t.2.1 * t.2.2) ≤
                (1 / ((2 : ℕ) : ℝ)) * ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1,
                  famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2) := by
              have h2 : 2 * ∑ t ∈ S_lg, F (t.1 * t.2.1 * t.2.2) =
                  ∑ t ∈ S_lg, (F (t.1 * t.2.1 * t.2.2) + F (t.1 * t.2.1 * t.2.2)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              have hsum2 : ∑ t ∈ S_lg, (F (t.1 * t.2.1 * t.2.2) + F (t.1 * t.2.1 * t.2.2)) ≤
                  ∑ x ∈ (famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1,
                    famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2) := by
                refine sum_add_le_sum_of_disj_inj S_lg
                  ((famQSet N sp ×ˢ famRSet k N sp f1) ×ˢ famSSet k N f1)
                  (fun t => ((t.1, t.2.1), t.2.2)) (fun t => ((t.2.1, t.1), t.2.2))
                  (fun t => F (t.1 * t.2.1 * t.2.2)) (fun t => F (t.1 * t.2.1 * t.2.2))
                  (fun x => famRWeight k sp f1 x.1.2 * famSWeight k f1 x.2 * F (x.1.1 * x.1.2 * x.2))
                  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro t ht
                  obtain ⟨htZ, hs_gt⟩ := Finset.mem_filter.mp ht
                  rcases mem_zeroMedTriples_iff.mp htZ with ⟨hq, hr, hs, hqnd, hrnd, hsnd, _, _, _, _, _, _⟩
                  obtain ⟨hlq, hlqr, hlr, _, hls_lt⟩ := hzt_log t htZ
                  have hQ := hshort_p t.1 hq hqnd hlq (hlqr.trans hlr).le
                  have hR := hshort_p t.2.1 hr hrnd (hlq.trans hlqr) hlr.le
                  have hsS1 : t.2.2 ∈ famSSet k N f1 := by
                    unfold famSSet; simp only [hw1, swTrapPrimes, mem_swSharpPrimes_log_iff, hw1a]
                    exact ⟨hs, hsnd, by linarith, by linarith⟩
                  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hQ.1, hR.2.2.2.1⟩, hsS1⟩
                · intro t ht
                  obtain ⟨htZ, hs_gt⟩ := Finset.mem_filter.mp ht
                  rcases mem_zeroMedTriples_iff.mp htZ with ⟨hq, hr, hs, hqnd, hrnd, hsnd, _, _, _, _, _, _⟩
                  obtain ⟨hlq, hlqr, hlr, _, hls_lt⟩ := hzt_log t htZ
                  have hQ := hshort_p t.1 hq hqnd hlq (hlqr.trans hlr).le
                  have hR := hshort_p t.2.1 hr hrnd (hlq.trans hlqr) hlr.le
                  have hsS1 : t.2.2 ∈ famSSet k N f1 := by
                    unfold famSSet; simp only [hw1, swTrapPrimes, mem_swSharpPrimes_log_iff, hw1a]
                    exact ⟨hs, hsnd, by linarith, by linarith⟩
                  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hR.1, hQ.2.2.2.1⟩, hsS1⟩
                · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
                · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 (Prod.ext h.1.1 h.2)
                · rw [Finset.disjoint_left]
                  intro y hy1 hy2
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
                  obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hy2
                  simp only [Prod.mk.injEq] at heq
                  have ha_lt := (mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ha).1).2.2.2.2.2.2.2.1
                  have hb_lt := (mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp hb).1).2.2.2.2.2.2.2.1
                  lia
                · intro t ht
                  obtain ⟨htZ, hs_gt⟩ := Finset.mem_filter.mp ht
                  rcases mem_zeroMedTriples_iff.mp htZ with ⟨_, hr, _, _, hrnd, _, _, _, _, _, _, _⟩
                  obtain ⟨hlq, hlqr, hlr, _, hls_lt⟩ := hzt_log t htZ
                  have hR := hshort_p t.2.1 hr hrnd (hlq.trans hlqr) hlr.le
                  have hwS1 : famSWeight k f1 t.2.2 = 1 := by
                    unfold famSWeight; simp only [hw1]; unfold trapezoidWindow; rw [hw1a]
                    have hu1 : rampUp (sp.rHi.val - w1.2.2.2.1.val) w1.2.2.2.1.val (Real.log (t.2.2 : ℝ)) = 1 := by
                      unfold rampUp; rw [rampDown_eq_zero_of_ge w1l_pos (by linarith), sub_zero]
                    rw [hu1, one_mul, rampDown_eq_one_of_le hls_lt.le]
                  rw [hwS1, mul_one]
                  have := mul_le_mul_of_nonneg_right hR.2.2.2.2.1 (hF0 (t.1 * t.2.1 * t.2.2))
                  rwa [one_mul] at this
                · intro t ht
                  obtain ⟨htZ, hs_gt⟩ := Finset.mem_filter.mp ht
                  rcases mem_zeroMedTriples_iff.mp htZ with ⟨hq, _, _, hqnd, _, _, _, _, _, _, _, _⟩
                  obtain ⟨hlq, hlqr, hlr, _, hls_lt⟩ := hzt_log t htZ
                  have hQ := hshort_p t.1 hq hqnd hlq (hlqr.trans hlr).le
                  have hwS1 : famSWeight k f1 t.2.2 = 1 := by
                    unfold famSWeight; simp only [hw1]; unfold trapezoidWindow; rw [hw1a]
                    have hu1 : rampUp (sp.rHi.val - w1.2.2.2.1.val) w1.2.2.2.1.val (Real.log (t.2.2 : ℝ)) = 1 := by
                      unfold rampUp; rw [rampDown_eq_zero_of_ge w1l_pos (by linarith), sub_zero]
                    rw [hu1, one_mul, rampDown_eq_one_of_le hls_lt.le]
                  have hcomm : t.2.1 * t.1 * t.2.2 = t.1 * t.2.1 * t.2.2 := by ring
                  rw [hcomm, hwS1, mul_one]
                  have := mul_le_mul_of_nonneg_right hQ.2.2.2.2.1 (hF0 (t.1 * t.2.1 * t.2.2))
                  rwa [one_mul] at this
                · intro y _
                  exact mul_nonneg (mul_nonneg (famRWeight_nonneg k sp f1 _) (famSWeight_nonneg k f1 _)) (hF0 _)
              have : ((2 : ℕ) : ℝ) = 2 := by norm_num
              rw [this]; linarith
            exact add_le_add hsh_bd hlg_bd

/-! ## Section 5: `groupQSpan` Soundness, Group Covering & Principal+Nonprincipal Split -/

theorem pairsOfFW_sum {α : Type*} [AddCommMonoid α] (f : FamilyWitness → α) :
    ∀ l : List FamilyWitness, l.length % 2 = 0 →
      (l.map f).sum = ((pairsOfFW l).map (fun pr => f pr.1 + f pr.2)).sum
  | [], _ => by simp [pairsOfFW]
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [List.map_cons, List.sum_cons, pairsOfFW]
    have hrest : rest.length % 2 = 0 := by simp at h; lia
    rw [pairsOfFW_sum f rest hrest, add_assoc]

theorem mem_of_mem_pairsOfFW : ∀ {f0 f1 : FamilyWitness} {l : List FamilyWitness},
    (f0, f1) ∈ pairsOfFW l → f0 ∈ l ∧ f1 ∈ l
  | _, _, [], h => by simp [pairsOfFW] at h
  | _, _, [_], h => by simp [pairsOfFW] at h
  | f0, f1, a :: b :: tl, h => by
    simp only [pairsOfFW, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact ⟨by simp, by simp⟩
    · have ih := mem_of_mem_pairsOfFW htl
      exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b ih.1),
        List.mem_cons_of_mem a (List.mem_cons_of_mem b ih.2)⟩

/-- Induction lemma extracting pair coverage from `groupQSpan.go`. -/
theorem groupQSpan_go_sound (k : ℕ) (yQ : RatQ) (_hyQ : yQ.WF) :
    ∀ (ps : List (FamilyWitness × FamilyWitness)) (hasOne : Bool) (lo hi : RatQ) (incZ ok : Bool),
      (hasOne = true → lo.WF ∧ hi.WF) →
      (∀ pr ∈ ps, ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧ sp.qLo.WF ∧ sp.qHi.WF) →
      let res := groupQSpan.go k yQ ps hasOne lo hi incZ ok
      res.2.2.2.2 = true →
      (res.1 = true → res.2.1.WF ∧ res.2.2.1.WF) ∧
      (res.1 = true → ∀ u : ℝ, res.2.1.val < u → u ≤ res.2.2.1.val →
        (hasOne = true ∧ lo.val < u ∧ u ≤ hi.val) ∨
        ∃ pr ∈ ps, ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
          ratEq sp.qLo yQ = false ∧ sp.qLo.val < u ∧ u ≤ sp.qHi.val) ∧
      (res.2.2.2.1 = true → incZ = true ∨
        ∃ pr ∈ ps, ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
          ratEq sp.qLo yQ = true) := by
  intro ps
  induction ps with
  | nil =>
    intro hasOne lo hi incZ ok hwf _
    dsimp only
    intro hok
    rw [groupQSpan.go.eq_def] at hok ⊢
    dsimp only at hok ⊢
    exact ⟨hwf, fun h u h1 h2 => Or.inl ⟨h, h1, h2⟩, fun h => Or.inl h⟩
  | cons pr rest ih =>
    intro hasOne lo hi incZ ok hwf hall
    dsimp only
    intro hok
    obtain ⟨sp, mp, hget, hqLo_wf, hqHi_wf⟩ := hall pr (by simp)
    have hrest := fun p hp => hall p (List.mem_cons_of_mem pr hp)
    rcases pr with ⟨f0, f1⟩
    rw [groupQSpan.go.eq_def] at hok ⊢
    dsimp only at hok ⊢
    simp only [hget] at hok ⊢
    by_cases hZ : ratEq sp.qLo yQ = true
    · simp only [hZ, ↓reduceIte] at hok ⊢
      obtain ⟨h1, h2, h3⟩ := ih hasOne lo hi true ok hwf hrest hok
      refine ⟨h1, fun hr u hu1 hu2 => ?_, fun _ => Or.inr ⟨(f0, f1), by simp, sp, mp, hget, hZ⟩⟩
      rcases h2 hr u hu1 hu2 with hbase | ⟨p, hp, sp', mp', hg', hnz, h1', h2'⟩
      · exact Or.inl hbase
      · exact Or.inr ⟨p, List.mem_cons_of_mem (f0, f1) hp, sp', mp', hg', hnz, h1', h2'⟩
    · have hZf : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hZ
      simp only [hZf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hasOne with
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hok ⊢
        obtain ⟨h1, h2, h3⟩ := ih true sp.qLo sp.qHi incZ ok (fun _ => ⟨hqLo_wf, hqHi_wf⟩) hrest hok
        refine ⟨h1, fun hr u hu1 hu2 => ?_, fun hiz => ?_⟩
        · rcases h2 hr u hu1 hu2 with ⟨_, h1', h2'⟩ | ⟨p, hp, sp', mp', hg', hnz, h1', h2'⟩
          · exact Or.inr ⟨(f0, f1), by simp, sp, mp, hget, hZf, h1', h2'⟩
          · exact Or.inr ⟨p, List.mem_cons_of_mem (f0, f1) hp, sp', mp', hg', hnz, h1', h2'⟩
        · rcases h3 hiz with hz | ⟨p, hp, sp', mp', hg', hz'⟩
          · exact Or.inl hz
          · exact Or.inr ⟨p, List.mem_cons_of_mem (f0, f1) hp, sp', mp', hg', hz'⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        obtain ⟨hlo_wf, hhi_wf⟩ := hwf rfl
        set hi' := if RatQ.le hi sp.qHi then sp.qHi else hi
        have hhi'_wf : hi'.WF := by dsimp [hi']; split_ifs <;> assumption
        have hok_step : (ok && RatQ.le sp.qLo hi) = true := by
          have hmono : ∀ (l : List (FamilyWitness × FamilyWitness)) (hO : Bool) (a b : RatQ) (iZ : Bool),
              (groupQSpan.go k yQ l hO a b iZ false).2.2.2.2 = false := by
            intro l; induction l with
            | nil => intros; rw [groupQSpan.go.eq_def]
            | cons x xs ihx =>
              rcases x with ⟨x0, x1⟩
              intro hO a b iZ
              rw [groupQSpan.go.eq_def]; dsimp only
              cases (qrTreeOfChunk k).get (fwQrIdx x0) with
              | none => rfl
              | some q =>
                rcases q with ⟨sp', mp'⟩
                dsimp only
                split_ifs
                · exact ihx ..
                · exact ihx ..
                · simp only [Bool.false_and]; exact ihx ..
                · simp only [Bool.false_and]; exact ihx ..
          cases hcur : (ok && RatQ.le sp.qLo hi)
          · rw [hcur] at hok; rw [hmono] at hok; exact absurd hok Bool.false_ne_true
          · rfl
        have hqLo_le_hi : sp.qLo.val ≤ hi.val :=
          (RatQ.le_iff hqLo_wf hhi_wf).mp (Bool.and_eq_true_iff.mp hok_step).2
        obtain ⟨h1, h2, h3⟩ := ih true lo hi' incZ (ok && RatQ.le sp.qLo hi) (fun _ => ⟨hlo_wf, hhi'_wf⟩) hrest hok
        refine ⟨h1, fun hr u hu1 hu2 => ?_, fun hiz => ?_⟩
        · rcases h2 hr u hu1 hu2 with ⟨_, h1', h2'⟩ | ⟨p, hp, sp', mp', hg', hnz, h1', h2'⟩
          · by_cases hu_hi : u ≤ hi.val
            · exact Or.inl ⟨trivial, h1', hu_hi⟩
            · have hu_gt : hi.val < u := not_le.mp hu_hi
              have hle_sp : u ≤ sp.qHi.val := by
                dsimp [hi'] at h2'; split_ifs at h2' with hcmp
                · exact h2'
                · linarith
              exact Or.inr ⟨(f0, f1), by simp, sp, mp, hget, hZf, lt_of_le_of_lt hqLo_le_hi hu_gt, hle_sp⟩
          · exact Or.inr ⟨p, List.mem_cons_of_mem (f0, f1) hp, sp', mp', hg', hnz, h1', h2'⟩
        · rcases h3 hiz with hz | ⟨p, hp, sp', mp', hg', hz'⟩
          · exact Or.inl hz
          · exact Or.inr ⟨p, List.mem_cons_of_mem (f0, f1) hp, sp', mp', hg', hz'⟩

/-- **Exact Group Covering Theorem**: bounds `groupSievedSum` by the sum of `famTotalSievedSum`
    across `g.families`! -/
theorem groupSievedSum_le_sum_famTotal {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {primesN : List (ℕ × ℕ)}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hsorted : SortedCosts primesN) (hprN : ∀ q ∈ primesN, q.1.Prime)
    (hndN : (primesN.map Prod.fst).Nodup)
    (hle_zs : ∀ q ∈ primesN, (q.1 : ℝ) ≤ Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
    (hlen : g.families.length % 2 = 0)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    (hspanOk : (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.2 = true) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    let Qlo := if spg.1 then Real.exp spg.2.1.val else 0
    let Qhi := if spg.1 then Real.exp spg.2.2.1.val else 0
    groupSievedSum c.mode N Z Y Qlo Qhi zs spg.2.2.2.1 ≤
      (g.families.map fun f =>
        match (qrTreeOfChunk k).get (fwQrIdx f) with
        | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp f
        | none => 0).sum := by
  intro Z Y zs spg Qlo Qhi
  set F : ℕ → ℝ := fun m => swKernelMaj c N m * swRosserEval primesN g.cap N m
  have hF0 : ∀ m, 0 ≤ F m := fun m => by
    dsimp [F]
    by_cases hm0 : m = 0
    · subst hm0
      have hk0 : swKernelMaj c N 0 = 0 := by
        unfold swKernelMaj swKernelC
        cases c.mode with
        | quad => simp [quadMajorantKernelC, quadKernelC]
        | linear => simp [logSmoothLinearKernelC]
      rw [hk0, zero_mul]
    · exact mul_nonneg (swKernelMaj_nonneg hN2 (Nat.pos_of_ne_zero hm0) hH hK)
        (swRosserEval_nonneg hsorted hprN hndN)
  have hps_all : ∀ pr ∈ pairsOfFW g.families,
      ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
        sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
        sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true ∧
        (ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = true → sp.trans.isPos = false) := by
    intro pr hpr
    have hf0_mem := (mem_of_mem_pairsOfFW hpr).1
    have he := List.all_eq_true.mp hextra pr.1 hf0_mem
    cases hget : (qrTreeOfChunk k).get (fwQrIdx pr.1) with
    | none => unfold checkFamDecompExtra at he; simp [hget] at he
    | some p =>
      rcases p with ⟨sp, mp⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checkFamDecompExtra_okSp hget he
      exact ⟨sp, mp, rfl, h1, h2, h3, h4, h5, h6, h7⟩
  -- Step 1: Bound `primeShiftWeight` by `F` on `groupSievedSum`
  set S1 := (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ))
  set S0 := (zeroMedTriples N Y).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ))
  have hgs_le_F : groupSievedSum c.mode N Z Y Qlo Qhi zs spg.2.2.2.1 ≤
      (1 / 2 : ℝ) * ∑ t ∈ S1, F (t.1 * t.2.1 * t.2.2) +
      (if spg.2.2.2.1 then ∑ t ∈ S0, F (t.1 * t.2.1 * t.2.2) else 0) := by
    unfold groupSievedSum
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by norm_num)) ?_
    · obtain ⟨htIn, hgt⟩ := Finset.mem_filter.mp ht
      have ht1 := (Finset.mem_filter.mp htIn).1
      rcases mem_oneMedTriples_iff.mp ht1 with ⟨hq, hr, hs, _, _, _, _, _, _, _, hprod, hp, _⟩
      have hm_pos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
      have hk := primeShiftWeight_le_swKernelMaj hm_pos hprod hN2 hK
      have hr1 := swRosserEval_ge_one (cap := g.cap) hprod hp hgt hsorted hprN hndN hle_zs
      have hk_nn := swKernelMaj_nonneg hN2 hm_pos hH hK
      calc primeShiftWeight c.mode N (N - t.1 * t.2.1 * t.2.2)
          ≤ swKernelMaj c N (t.1 * t.2.1 * t.2.2) := hk
        _ = swKernelMaj c N (t.1 * t.2.1 * t.2.2) * 1 := (mul_one _).symm
        _ ≤ F (t.1 * t.2.1 * t.2.2) := mul_le_mul_of_nonneg_left hr1 hk_nn
    · split_ifs
      · refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨ht0, hgt⟩ := Finset.mem_filter.mp ht
        rcases mem_zeroMedTriples_iff.mp ht0 with ⟨hq, hr, hs, _, _, _, _, _, _, hprod, hp, _⟩
        have hm_pos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
        have hk := primeShiftWeight_le_swKernelMaj hm_pos hprod hN2 hK
        have hr1 := swRosserEval_ge_one (cap := g.cap) hprod hp hgt hsorted hprN hndN hle_zs
        have hk_nn := swKernelMaj_nonneg hN2 hm_pos hH hK
        calc primeShiftWeight c.mode N (N - t.1 * t.2.1 * t.2.2)
            ≤ swKernelMaj c N (t.1 * t.2.1 * t.2.2) := hk
          _ = swKernelMaj c N (t.1 * t.2.1 * t.2.2) * 1 := (mul_one _).symm
          _ ≤ F (t.1 * t.2.1 * t.2.2) := mul_le_mul_of_nonneg_left hr1 hk_nn
      · exact le_rfl
  refine hgs_le_F.trans ?_
  -- Step 2: Rewrite RHS as sum over `pairsOfFW g.families` and verify `sp1 = sp` on each pair!
  rw [pairsOfFW_sum _ g.families hlen]
  set ps := pairsOfFW g.families
  have hqsp := groupQSpan_go_sound k ⟨c.yBin, c.stepInv⟩ hsi ps false ⟨0, 1⟩ ⟨0, 1⟩ false true
    (fun h => nomatch h)
    (fun pr hpr => by
      obtain ⟨sp, mp, hg, h1, h2, _⟩ := hps_all pr hpr
      exact ⟨sp, mp, hg, (RatQ.isPos_iff.mp h1).2, (RatQ.isPos_iff.mp h2).2⟩) hspanOk
  -- Helper: pair contribution `pairRHS pr` is always `≥ 0`, and agrees on `f0` and `f1` with the same `sp`
  let pairRHS : FamilyWitness × FamilyWitness → ℝ := fun pr =>
    (match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
     | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp pr.1
     | none => 0) +
    (match (qrTreeOfChunk k).get (fwQrIdx pr.2) with
     | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp pr.2
     | none => 0)
  have hpair_nn : ∀ pr ∈ ps, 0 ≤ pairRHS pr := fun pr _ => by
    dsimp [pairRHS]
    have hnn1 : ∀ f : FamilyWitness, 0 ≤ match (qrTreeOfChunk k).get (fwQrIdx f) with
        | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp f | none => 0 := fun f => by
      cases (qrTreeOfChunk k).get (fwQrIdx f) with
      | none => exact le_rfl
      | some p =>
        unfold famTotalSievedSum
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
          Finset.sum_nonneg fun s _ => by
            rw [mul_assoc (famRWeight k p.1 f r * famSWeight k f s)]
            exact mul_nonneg (mul_nonneg (famRWeight_nonneg _ _ _ _)
              (famSWeight_nonneg _ _ _)) (hF0 (q * r * s)))
    exact add_nonneg (hnn1 pr.1) (hnn1 pr.2)
  -- For any `pr ∈ ps`, `sp1` has identical real endpoints to `sp`, so `famTotalSievedSum ... sp1 pr.2 = famTotalSievedSum ... sp pr.2`!
  have hpair_sp_eq : ∀ pr ∈ ps, ∀ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) →
      pairRHS pr = famTotalSievedSum k c primesN g.cap N sp pr.1 + famTotalSievedSum k c primesN g.cap N sp pr.2 := by
    intro pr hpr sp mp hget0
    dsimp [pairRHS]; rw [hget0]
    have hchk := List.all_eq_true.mp hpairs pr hpr
    have he1 := List.all_eq_true.mp hextra pr.2 (mem_of_mem_pairsOfFW hpr).2
    unfold checkFamPair at hchk
    cases hget1 : (qrTreeOfChunk k).get (fwQrIdx pr.2) with
    | none => simp [hget0, hget1] at hchk
    | some p1 =>
      rcases p1 with ⟨sp1, mp1⟩
      simp only [hget0, hget1] at hchk
      by_cases hseq : spEq sp sp1 = false
      · simp [hseq] at hchk
      · have hseq_t : spEq sp sp1 = true := Bool.eq_true_of_not_eq_false hseq
        obtain ⟨hq1_0, hq1_1, hr1_0, hr1_1, ht1_0, hm1_0, _⟩ := checkFamDecompExtra_okSp hget1 he1
        obtain ⟨_, _, hget0', hq0, hq1, hr0, hr1, ht0, hm0, _⟩ := hps_all pr hpr
        rw [hget0] at hget0'; injection hget0' with hpeq; injection hpeq with hspeq _; subst hspeq
        unfold spEq at hseq_t; simp only [Bool.and_eq_true] at hseq_t
        obtain ⟨⟨⟨⟨⟨he_qLo, he_qHi⟩, he_rLo⟩, he_rHi⟩, _⟩, he_tr⟩ := hseq_t
        have hqLo_e := ratEq_val (RatQ.isPos_iff.mp hq0).2 (RatQ.isPos_iff.mp hq1_0).2 he_qLo
        have hqHi_e := ratEq_val (RatQ.isPos_iff.mp hq1).2 (RatQ.isPos_iff.mp hq1_1).2 he_qHi
        have hrLo_e := ratEq_val (RatQ.isPos_iff.mp hr0).2 (RatQ.isPos_iff.mp hr1_0).2 he_rLo
        have hrHi_e := ratEq_val (RatQ.isPos_iff.mp hr1).2 (RatQ.isPos_iff.mp hr1_1).2 he_rHi
        have htr_e := ratEq_val (RatQ.isNonneg_iff.mp ht0).2 (RatQ.isNonneg_iff.mp ht1_0).2 he_tr
        have htr_pos_iff : sp.trans.isPos = sp1.trans.isPos := by
          cases h1 : sp.trans.isPos <;> cases h2 : sp1.trans.isPos
          · rfl
          · exfalso
            have hv1 : sp.trans.val ≤ 0 := by
              have hnn := (RatQ.isNonneg_iff.mp ht0).1
              have hnp : ¬ 0 < sp.trans.num := fun hp => by
                have : sp.trans.isPos = true := RatQ.isPos_iff.mpr ⟨hp, (RatQ.isNonneg_iff.mp ht0).2⟩
                rw [h1] at this; exact Bool.false_ne_true this
              have h0 : sp.trans.num = 0 := by lia
              simp [RatQ.val, h0]
            have hv2 : 0 < sp1.trans.val := RatQ.isPos_val h2
            linarith
          · exfalso
            have hv2 : sp1.trans.val ≤ 0 := by
              have hnn := (RatQ.isNonneg_iff.mp ht1_0).1
              have hnp : ¬ 0 < sp1.trans.num := fun hp => by
                have : sp1.trans.isPos = true := RatQ.isPos_iff.mpr ⟨hp, (RatQ.isNonneg_iff.mp ht1_0).2⟩
                rw [h2] at this; exact Bool.false_ne_true this
              have h0 : sp1.trans.num = 0 := by lia
              simp [RatQ.val, h0]
            have hv1 : 0 < sp.trans.val := RatQ.isPos_val h1
            linarith
          · rfl
        have het_e : effTransVal sp = effTransVal sp1 := by
          unfold effTransVal; rw [htr_pos_iff, htr_e]
        refine congrArg (famTotalSievedSum k c primesN g.cap N sp pr.1 + ·) ?_
        unfold famTotalSievedSum famQSet famRSet famRWeight swRPrimes swRWeight
        rw [hqLo_e, hqHi_e, hrLo_e, hrHi_e, het_e]
  -- Step 3: Partition `S1` across indices `i : Fin ps.length` of non-zeroMed pairs + `S0` at one zeroMed index!
  have hS1_cov : ∀ t ∈ S1, ∃ i : Fin ps.length,
      ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx (ps.get i).1) = some (sp, mp) ∧
        ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = false ∧
        sp.qLo.val < Real.log (t.1 : ℝ) ∧ Real.log (t.1 : ℝ) ≤ sp.qHi.val := by
    intro t ht
    have htIn := (Finset.mem_filter.mp ht).1
    obtain ⟨ht1, hqlo, hqhi⟩ := Finset.mem_filter.mp htIn
    have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr (mem_oneMedTriples_iff.mp ht1).1.pos
    have hhas : spg.1 = true := by
      by_contra hfl
      have hfl' : spg.1 = false := Bool.eq_false_iff.mpr hfl
      dsimp [Qlo, Qhi] at hqlo hqhi; rw [hfl'] at hqlo hqhi; simp at hqlo hqhi; linarith
    dsimp [Qlo, Qhi] at hqlo hqhi; simp only [hhas, ↓reduceIte] at hqlo hqhi
    have hu1 : spg.2.1.val < Real.log (t.1 : ℝ) := (Real.lt_log_iff_exp_lt hq_pos).mpr hqlo
    have hu2 : Real.log (t.1 : ℝ) ≤ spg.2.2.1.val := (Real.log_le_iff_le_exp hq_pos).mpr hqhi
    rcases hqsp.2.1 hhas (Real.log (t.1 : ℝ)) hu1 hu2 with ⟨hbad, _⟩ | ⟨pr, hpr, sp, mp, hget, hnz, h1, h2⟩
    · exact absurd hbad Bool.false_ne_true
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpr
      exact ⟨i, sp, mp, hget, hnz, h1, h2⟩
  -- Define canonical index assignment `idx1 : ℕ × ℕ × ℕ → ℕ` (first matching `i < ps.length`)
  let pred1 : ℕ × ℕ × ℕ → Fin ps.length → Prop := fun t i =>
    ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx (ps.get i).1) = some (sp, mp) ∧
      ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = false ∧
      sp.qLo.val < Real.log (t.1 : ℝ) ∧ Real.log (t.1 : ℝ) ≤ sp.qHi.val
  let idx1 : ℕ × ℕ × ℕ → Option (Fin ps.length) := fun t =>
    if h : ∃ i : Fin ps.length, pred1 t i then some (Classical.choose h) else none
  let idx0 : Option (Fin ps.length) :=
    if h : spg.2.2.2.1 = true then
      have hex : ∃ i : Fin ps.length, ∃ sp mp,
          (qrTreeOfChunk k).get (fwQrIdx (ps.get i).1) = some (sp, mp) ∧
          ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = true := by
        rcases hqsp.2.2 h with hf | ⟨pr, hpr, sp, mp, hget, hz⟩
        · exact absurd hf Bool.false_ne_true
        · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpr
          exact ⟨i, sp, mp, hget, hz⟩
      some (Classical.choose hex)
    else none
  -- Notice `idx1 t ≠ idx0` for every `t ∈ S1` (one has `ratEq = false`, the other `ratEq = true`)!
  have hsum_fin : (ps.map pairRHS).sum = ∑ i : Fin ps.length, pairRHS (ps.get i) := by
    have hlist : ∀ (l : List (FamilyWitness × FamilyWitness)),
        (l.map pairRHS).sum = ∑ i : Fin l.length, pairRHS (l.get i) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
          List.get_eq_getElem]
        exact congrArg (pairRHS a + ·) ih
    exact hlist ps
  rw [hsum_fin]
  have hS1_part : ∑ t ∈ S1, F (t.1 * t.2.1 * t.2.2) =
      ∑ i : Fin ps.length, ∑ t ∈ S1.filter (fun t => idx1 t = some i), F (t.1 * t.2.1 * t.2.2) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro ht
        have hex := hS1_cov t ht
        exact ⟨Classical.choose hex, ht, by dsimp only [idx1, pred1]; simp only [hex, ↓reduceDIte]⟩
      · rintro ⟨_, ht, _⟩; exact ht
    · intro i _ j _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; injection e2 with hij; exact hne hij
  have hS0_part : (if spg.2.2.2.1 then ∑ t ∈ S0, F (t.1 * t.2.1 * t.2.2) else 0) =
      ∑ i : Fin ps.length, if idx0 = some i then ∑ t ∈ S0, F (t.1 * t.2.1 * t.2.2) else 0 := by
    by_cases hz : spg.2.2.2.1 = true
    · simp only [hz, ↓reduceIte]
      have hi0 : ∃ j : Fin ps.length, idx0 = some j := by
        dsimp only [idx0]; simp only [hz, ↓reduceDIte]; exact ⟨_, rfl⟩
      obtain ⟨j, hj⟩ := hi0
      simp only [hj, Option.some.injEq]
      rw [Finset.sum_ite_eq Finset.univ j]; simp
    · have hzf : spg.2.2.2.1 = false := Bool.eq_false_iff.mpr hz
      have hi0 : idx0 = none := by simp [idx0, hz]
      simp [hzf, hi0]
  rw [hS1_part, Finset.mul_sum, hS0_part, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set pr := ps.get i
  have hpr_mem : pr ∈ ps := List.get_mem ps i
  obtain ⟨sp, mp, hget, hq0, hq1, hr0, hr1, ht0, hm0, hnoTr⟩ := hps_all pr hpr_mem
  have hpr_chk := List.all_eq_true.mp hpairs pr hpr_mem
  rw [hpair_sp_eq pr hpr_mem sp mp hget]
  by_cases hZ : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = true
  · -- Zero-medium pair: `S1.filter (idx1 = some i) = ∅`!
    have hempty : S1.filter (fun t => idx1 t = some i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have heq := (Finset.mem_filter.mp ht).2
      dsimp [idx1] at heq
      split_ifs at heq with hex
      · injection heq with hi_eq
        have hpr1 := Classical.choose_spec hex
        rw [hi_eq] at hpr1
        obtain ⟨sp', mp', hg', hnz', _, _⟩ := hpr1
        rw [hget] at hg'; injection hg' with hp; injection hp with hspe _; subst hspe
        rw [hZ] at hnz'; cases hnz'
    have hfam_eq : ∀ f : FamilyWitness,
        famTotalSievedSum k c primesN g.cap N sp f =
          (1 / (fwFacDen f : ℝ)) * ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
            famRWeight k sp f r * famSWeight k f s * F (q * r * s) := fun f => by
      unfold famTotalSievedSum; congr 1
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => by dsimp only [F]; ring
    rw [hfam_eq pr.1, hfam_eq pr.2, hempty, Finset.sum_empty, mul_zero, zero_add]
    have he0 := List.all_eq_true.mp hextra pr.1 (mem_of_mem_pairsOfFW hpr_mem).1
    have he1 := List.all_eq_true.mp hextra pr.2 (mem_of_mem_pairsOfFW hpr_mem).2
    split_ifs
    · have hsub0 : ∑ t ∈ S0, F (t.1 * t.2.1 * t.2.2) ≤
          ∑ t ∈ zeroMedTriples N Y, F (t.1 * t.2.1 * t.2.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hF0 _
      exact hsub0.trans (famPair_cover_zeroMed (F := F) hF0 hsi hbDen hhi hget hpr_chk he0 he1
        ⟨hq0, hq1, hr0, hr1, ht0, hm0⟩ hZ (hnoTr hZ))
    · exact add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
          Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg (famRWeight_nonneg _ _ _ _)
            (famSWeight_nonneg _ _ _)) (hF0 _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
          Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg (famRWeight_nonneg _ _ _ _)
            (famSWeight_nonneg _ _ _)) (hF0 _)))
  · -- One-medium pair: `idx0 ≠ some i`!
    have hZf : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = false := Bool.eq_false_iff.mpr hZ
    have hne0 : idx0 ≠ some i := by
      intro heq
      dsimp [idx0] at heq
      split_ifs at heq with hz
      · injection heq with hi_eq
        have hspec := Classical.choose_spec (show ∃ j : Fin ps.length, ∃ sp' mp',
          (qrTreeOfChunk k).get (fwQrIdx (ps.get j).1) = some (sp', mp') ∧
          ratEq sp'.qLo ⟨c.yBin, c.stepInv⟩ = true by
            rcases hqsp.2.2 hz with hf | ⟨pr', hpr', sp', mp', hg', hz'⟩
            · exact absurd hf Bool.false_ne_true
            · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hpr'
              exact ⟨j, sp', mp', hg', hz'⟩)
        rw [hi_eq] at hspec
        obtain ⟨sp', mp', hg', hz'⟩ := hspec
        rw [hget] at hg'; injection hg' with hp; injection hp with hspe _; subst hspe
        exact hZ hz'
    have hfam_eq : ∀ f : FamilyWitness,
        famTotalSievedSum k c primesN g.cap N sp f =
          (1 / (fwFacDen f : ℝ)) * ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
            famRWeight k sp f r * famSWeight k f s * F (q * r * s) := fun f => by
      unfold famTotalSievedSum; congr 1
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => by dsimp only [F]; ring
    have he0 := List.all_eq_true.mp hextra pr.1 (mem_of_mem_pairsOfFW hpr_mem).1
    have he1 := List.all_eq_true.mp hextra pr.2 (mem_of_mem_pairsOfFW hpr_mem).2
    rw [hfam_eq pr.1, hfam_eq pr.2]; simp only [hne0, ↓reduceIte, add_zero]
    refine famPair_cover_oneMed (F := F) hF0 hsi hbDen hhi hget hpr_chk he0 he1 ⟨hq0, hq1, hr0, hr1, ht0, hm0⟩ hZf _ ?_
    intro t ht
    obtain ⟨htS1, heq⟩ := Finset.mem_filter.mp ht
    have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp htS1).1).1
    dsimp [idx1] at heq
    split_ifs at heq with hex
    · injection heq with hi_eq
      have hpr1 := Classical.choose_spec hex
      rw [hi_eq] at hpr1
      obtain ⟨sp', mp', hg', _, h1, h2⟩ := hpr1
      rw [hget] at hg'; injection hg' with hp; injection hp with hspe _; subst hspe
      exact ⟨ht1, h1, h2⟩

/-! ## Section 6: Exact Principal + Nonprincipal Split of One Family -/

/-- Exact split of `famTotalSievedSum` into core principal mass + `.double` middle-ramp extra
    principal mass (bounded via `rosser_principal_sum_le`) + complex nonprincipal sum `famNonPrincSum`! -/
theorem famTotalSievedSum_le_princ_add_nonprinc
    {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert} {f : FamilyWitness}
    {sp : QrCertSpec} {mp : ℕ} {wS : EnvWin} {ciS mdS : ℕ}
    {T H allPrimes : List (ℕ × ℕ)}
    (heven : Even N) (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hqr : (qrTreeOfChunk k).get (fwQrIdx f) = some (sp, mp))
    (hwS : envLookupBMax k (fwSWinIdx f) = some (wS, ciS, mdS))
    (hvar : checkFamVariant k c g sp wS f = true)
    (hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f = true)
    -- Tail/head sieve & `allPrimes` hypotheses
    (hTH_all : ∀ D : Finset ℕ, rosserSubsetWeight false g.cap (T ++ H) D = rosserSubsetWeight false g.cap allPrimes D)
    (hTH_fin : ((T ++ H).map Prod.fst).toFinset = (allPrimes.map Prod.fst).toFinset)
    (hsorted_all : SortedCosts allPrimes)
    (hpr_all : ∀ l ∈ allPrimes, l.1.Prime ∧ 3 ≤ l.1)
    (hnd_all : (allPrimes.map Prod.fst).Nodup)
    (hcover_all : ∀ r : ℕ, r.Prime → ¬ r ∣ N →
      ((r : ℝ) ≤ Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)) ↔ r ∈ allPrimes.map Prod.fst))
    (hcap_all : maxPrimeCost allPrimes ≤ g.cap)
    (hEt_pr : ∀ l ∈ T, l.1.Prime ∧ (l.1 : ℝ) ≤ Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
    (hEh_pr : ∀ l ∈ H, l.1.Prime ∧ (l.1 : ℝ) ≤ Real.exp sp.qLo.val)
    (hdisj_TH : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1)
    (hcut_lt_rLo : (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < sp.rLo.val) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
    let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
    let primesN := T_N ++ H_N
    famTotalSievedSum k c primesN g.cap N sp f ≤
      (famCorePrincMass k c N zs sp f + famExtraPrincMass k c N zs sp f) *
        ((sieveVolume N zs / sieveVolume N Z) * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) *
        (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) +
      (Real.log (N : ℝ) / (fwFacDen f : ℝ)) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖ := by
  intro Z zs gAll T_N H_N primesN
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  have hN_pos : 0 < N := by lia
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hX_pos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr hN_pos)
  have hVZ_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hEtN_pr : ∀ ℓ ∈ E_tN, ℓ.Prime := fun ℓ hℓ => by
    simp only [E_tN, T_N, List.mem_toFinset, List.mem_map, List.mem_filter] at hℓ
    rcases hℓ with ⟨x, ⟨hx, _⟩, rfl⟩; exact (hEt_pr x hx).1
  have hEhN_pr : ∀ ℓ ∈ E_hN, ℓ.Prime := fun ℓ hℓ => by
    simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter] at hℓ
    rcases hℓ with ⟨x, ⟨hx, _⟩, rfl⟩; exact (hEh_pr x hx).1
  have hdisj_N : Disjoint E_tN E_hN := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    simp only [E_tN, E_hN, T_N, H_N, List.mem_toFinset, List.mem_map, List.mem_filter] at h1 h2
    rcases h1 with ⟨a, ⟨ha, _⟩, rfl⟩
    rcases h2 with ⟨b, ⟨hb, _⟩, hba⟩
    exact hdisj_TH a ha b hb hba.symm
  have hcopN_t : ∀ ℓ ∈ E_tN, ¬ ℓ ∣ N := fun ℓ hℓ => by
    simp only [E_tN, T_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hℓ
    rcases hℓ with ⟨_, ⟨_, hnd⟩, rfl⟩; exact hnd
  have hcopN_h : ∀ ℓ ∈ E_hN, ¬ ℓ ∣ N := fun ℓ hℓ => by
    simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hℓ
    rcases hℓ with ⟨_, ⟨_, hnd⟩, rfl⟩; exact hnd
  have hEtN_le_zs : ∀ ℓ ∈ E_tN, (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    simp only [E_tN, T_N, List.mem_toFinset, List.mem_map, List.mem_filter] at hℓ
    rcases hℓ with ⟨x, ⟨hx, _⟩, rfl⟩; exact (hEt_pr x hx).2
  have hEhN_le_q : ∀ ℓ ∈ E_hN, (ℓ : ℝ) ≤ Real.exp sp.qLo.val := fun ℓ hℓ => by
    simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter] at hℓ
    rcases hℓ with ⟨x, ⟨hx, _⟩, rfl⟩; exact (hEh_pr x hx).2
  have hEhN_le_zs : ∀ ℓ ∈ E_hN, (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    have hmem : ℓ ∈ allPrimes.map Prod.fst := by
      have h1 : ℓ ∈ ((T ++ H).map Prod.fst).toFinset := by
        simp only [List.map_append, List.toFinset_append, Finset.mem_union]
        right
        simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter] at hℓ ⊢
        rcases hℓ with ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [hTH_fin, List.mem_toFinset] at h1; exact h1
    exact (hcover_all ℓ (hEhN_pr ℓ hℓ) (hcopN_h ℓ hℓ)).mpr hmem
  -- Every `r ∈ famRSet` and `s ∈ famSSet` has `zs < r` and `zs < s`!
  have hr_gt_zs : ∀ r ∈ famRSet k N sp f, zs < (r : ℝ) := by
    intro r hr
    cases f with
    | single _ _ _ =>
      have := (mem_swSharpPrimes_log_iff.mp hr).2.2.1
      have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (mem_swSharpPrimes_iff.mp hr).1.pos
      exact (Real.lt_log_iff_exp_lt hrp).mp (hcut_lt_rLo.trans this)
    | hybrid _ _ _ _ _ _ =>
      have := (mem_swSharpPrimes_log_iff.mp hr).2.2.1
      have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (mem_swSharpPrimes_iff.mp hr).1.pos
      exact (Real.lt_log_iff_exp_lt hrp).mp (hcut_lt_rLo.trans this)
    | double fd qi rIdx sIdx exHi =>
      unfold checkFamDecompExtra at hextra; simp only [hqr, Bool.and_eq_true] at hextra
      have heR := hextra.1.1.1.2
      unfold famRSet at hr
      cases hgetR : envLookupBMax k rIdx with
      | none => unfold checkEnvCutLo at heR; simp [hgetR] at heR
      | some trip =>
        rcases trip with ⟨wR, ciR, mdR⟩
        simp only [hgetR] at hr
        have hlt := (checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hgetR heR).2.2.2.2.2
        have hcut_val : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val = (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) := by
          unfold RatQ.val; push_cast; rfl
        rw [hcut_val] at hlt
        have hr_log := (mem_swSharpPrimes_log_iff.mp hr).2.2.1
        have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (mem_swSharpPrimes_iff.mp hr).1.pos
        exact (Real.lt_log_iff_exp_lt hrp).mp (hlt.trans hr_log)
  have hs_gt_zs : ∀ s ∈ famSSet k N f, zs < (s : ℝ) := by
    intro s hs
    unfold famSSet at hs; simp only [hwS] at hs
    have hs_log := (mem_swSharpPrimes_log_iff.mp hs).2.2.1
    have hsp : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (mem_swSharpPrimes_iff.mp hs).1.pos
    have hlt := (checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hwS (checkFamDecompExtra_sWin hextra)).2.2.2.2.2
    have hcut_val : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val = (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) := by
      unfold RatQ.val; push_cast; rfl
    rw [hcut_val] at hlt
    exact (Real.lt_log_iff_exp_lt hsp).mp (hlt.trans hs_log)
  -- Apply `mixed_tail_head_regrouping_natAbs` to every `(q, r, s) ∈ Q × R × S`!
  have hfin_u : (primesN.map Prod.fst).toFinset = E_tN ∪ E_hN := by
    simp [primesN, E_tN, E_hN, List.map_append, List.toFinset_append]
  have hpt_split : ∀ q ∈ famQSet N sp, ∀ r ∈ famRSet k N sp f, ∀ s ∈ famSSet k N f,
      ((swRosserEval primesN g.cap N (q * r * s) : ℝ) : ℂ) =
      ((∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
          rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
          (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ))) := by
    intro q hq r hr s hs
    have hq_pr := (mem_swSharpPrimes_iff.mp hq).1
    have hq_gt := (mem_swSharpPrimes_iff.mp hq).2.2.1
    have hr_gt := hr_gt_zs r hr
    have hs_gt := hs_gt_zs s hs
    have hr_pr : r.Prime := by
      cases f with
      | double _ _ rI _ _ =>
        unfold famRSet at hr
        cases hg : envLookupBMax k rI with
        | none => simp [hg] at hr
        | some _ => simp only [hg] at hr; exact (mem_swSharpPrimes_iff.mp hr).1
      | single _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1
      | hybrid _ _ _ _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1
    have hs_pr : s.Prime := by
      unfold famSSet at hs; simp only [hwS] at hs; exact (mem_swSharpPrimes_iff.mp hs).1
    have hnd_lt : ∀ {a b : ℕ}, a.Prime → b.Prime → (a : ℝ) < (b : ℝ) → ¬ a ∣ b := fun ha hb hlt hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; subst heq; linarith
    have hreg := mixed_tail_head_regrouping_natAbs E_tN E_hN hEtN_pr hEhN_pr hdisj_N
      (rosserSubsetWeight false g.cap primesN) hq_pr hcopN_t hcopN_h
      (fun ℓ hℓ => hnd_lt (hEhN_pr ℓ hℓ) hq_pr ((hEhN_le_q ℓ hℓ).trans_lt hq_gt))
      (fun ℓ hℓ => hnd_lt (hEtN_pr ℓ hℓ) hr_pr ((hEtN_le_zs ℓ hℓ).trans_lt hr_gt))
      (fun ℓ hℓ => hnd_lt (hEhN_pr ℓ hℓ) hr_pr ((hEhN_le_zs ℓ hℓ).trans_lt hr_gt))
      (fun ℓ hℓ => hnd_lt (hEtN_pr ℓ hℓ) hs_pr ((hEtN_le_zs ℓ hℓ).trans_lt hs_gt))
      (fun ℓ hℓ => hnd_lt (hEhN_pr ℓ hℓ) hs_pr ((hEhN_le_zs ℓ hℓ).trans_lt hs_gt))
    unfold swRosserEval; rw [hfin_u, hreg]
    congr 1
    rw [← Finset.sum_product']
    have h0mem : ((∅ : Finset ℕ), (∅ : Finset ℕ)) ∈ E_tN.powerset ×ˢ E_hN.powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0_zero :
        ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (∅ ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN ∅ / (Nat.totient (∏ ℓ ∈ (∅ : Finset ℕ), ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if (∅ : Finset ℕ) = ∅ then
                (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ (∅ : Finset ℕ), ℓ) * (∏ ℓ ∈ (∅ : Finset ℕ), ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ (∅ : Finset ℕ), ℓ) * (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))) = 0 := by
      have her1 : (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))).erase 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro χ hχ
        apply (Finset.mem_erase.mp hχ).1
        ext x
        have hsub : Subsingleton (ZMod (∏ ℓ ∈ (∅ : Finset ℕ), ℓ)) := by
          rw [Finset.prod_empty]; infer_instance
        have hx1 : x = 1 := Units.ext (@Subsingleton.elim _ hsub (x : ZMod (∏ ℓ ∈ (∅ : Finset ℕ), ℓ)) 1)
        subst hx1; rw [Units.val_one, map_one, map_one]
      simp only [↓reduceIte, her1, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
    rw [h0_zero, zero_add]
  -- Bound the principal coefficient at `q` using `rosser_principal_sum_le`!
  have hprinc_le : ∀ q ∈ famQSet N sp,
      (∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
          rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) ≤
        qRemoval zs q * (sieveVolume N zs * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) := by
    intro q hq
    obtain ⟨hq_pr, hq_nd, _, _⟩ := mem_swSharpPrimes_iff.mp hq
    have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hq_nd (h2 ▸ even_iff_two_dvd.mp heven)
      have := hq_pr.two_le; lia
    have hros := rosser_principal_sum_le (cap := g.cap) (zs := zs) heven hq_pr hq_nd hq3
      hsorted_all hpr_all hnd_all hcover_all hcap_all
    dsimp only at hros
    set primesNq := allPrimes.filter (fun l => decide (¬ l.1 ∣ N ∧ l.1 ≠ q))
    have hfin_eq : (E_tN ∪ E_hN).erase q = (primesNq.map Prod.fst).toFinset := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_union, E_tN, E_hN, T_N, H_N, primesNq,
        List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hne, ⟨x, ⟨hx, hnd⟩, rfl⟩ | ⟨x, ⟨hx, hnd⟩, rfl⟩⟩
        · have hmem : x.1 ∈ (allPrimes.map Prod.fst).toFinset := by
            rw [← hTH_fin, List.mem_toFinset, List.mem_map]
            exact ⟨x, List.mem_append_left H hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
          exact ⟨y, ⟨hy, hyx.symm ▸ hnd, hyx.symm ▸ hne⟩, hyx⟩
        · have hmem : x.1 ∈ (allPrimes.map Prod.fst).toFinset := by
            rw [← hTH_fin, List.mem_toFinset, List.mem_map]
            exact ⟨x, List.mem_append_right T hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
          exact ⟨y, ⟨hy, hyx.symm ▸ hnd, hyx.symm ▸ hne⟩, hyx⟩
      · rintro ⟨y, ⟨hy, hnd, hne⟩, rfl⟩
        have hmem : y.1 ∈ ((T ++ H).map Prod.fst).toFinset := by
          rw [hTH_fin, List.mem_toFinset, List.mem_map]; exact ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hxy⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        refine ⟨hne, ?_⟩
        rcases List.mem_append.mp hx with hT | hH
        · exact Or.inl ⟨x, ⟨hT, hxy ▸ hnd⟩, hxy⟩
        · exact Or.inr ⟨x, ⟨hH, hxy ▸ hnd⟩, hxy⟩
    have hsum_eq :
        (∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
          rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) =
        (∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
          rosserSubsetWeight false g.cap primesNq D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) := by
      rw [hfin_eq]
      refine Finset.sum_congr rfl fun D hD => ?_
      congr 1
      have hfilt_TH : primesN = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
        simp [primesN, T_N, H_N, List.filter_append]
      have h1 : rosserSubsetWeight false g.cap primesN D = rosserSubsetWeight false g.cap (T ++ H) D := by
        rw [hfilt_TH]
        refine rosserSubsetWeight_filter_pred false g.cap (T ++ H) _ fun x _ hxD => ?_
        have hmem := Finset.mem_powerset.mp hD hxD
        simp only [primesNq, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem ⊢
        rcases hmem with ⟨y, ⟨_, hnd, _⟩, hyx⟩; rwa [← hyx]
      have h2 : rosserSubsetWeight false g.cap primesNq D = rosserSubsetWeight false g.cap allPrimes D := by
        refine rosserSubsetWeight_filter_pred false g.cap allPrimes _ fun x _ hxD => ?_
        have hmem := Finset.mem_powerset.mp hD hxD
        simp only [primesNq, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem ⊢
        rcases hmem with ⟨y, ⟨_, hnd, hne⟩, hyx⟩; exact ⟨hyx ▸ hnd, hyx ▸ hne⟩
      rw [h1, h2, hTH_all D]
    rw [hsum_eq]
    refine hros.trans (le_of_eq ?_)
    unfold qRemoval; ring
  -- Combine principal + nonprincipal via `Complex.re` of the sum identity!
  have hcomplex_eq :
      ((∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s) *
            swRosserEval primesN g.cap N (q * r * s) : ℝ) : ℂ) =
      ((∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s) *
            (∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
              rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) : ℝ) : ℂ) +
      ((Real.log (N : ℝ) : ℂ)) * famNonPrincSum k c T_N H_N g.cap N sp f := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    have hsplit_inner :
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            ((swKernelMaj c N (q * r * s) : ℝ) : ℂ) * ((swRosserEval primesN g.cap N (q * r * s) : ℝ) : ℂ)) =
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            ((swKernelMaj c N (q * r * s) : ℝ) : ℂ) *
            ((∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
              rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            ((Real.log (N : ℝ) : ℂ) * swKernelC c N (q * r * s)) *
            ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
              ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
                (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
                ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                  ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                    else Finset.univ),
                    coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                      coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hm_pos : 0 < q * r * s := by
        have hq_pos := (mem_swSharpPrimes_iff.mp hq).1.pos
        have hr_pos : 0 < r := by
          cases f with
          | double _ _ rI _ _ =>
            unfold famRSet at hr; cases hg : envLookupBMax k rI with
            | none => simp [hg] at hr
            | some _ => simp only [hg] at hr; exact (mem_swSharpPrimes_iff.mp hr).1.pos
          | single _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
          | hybrid _ _ _ _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
        have hs_pos : 0 < s := by
          unfold famSSet at hs; simp only [hwS] at hs; exact (mem_swSharpPrimes_iff.mp hs).1.pos
        exact Nat.mul_pos (Nat.mul_pos hq_pos hr_pos) hs_pos
      have hk_eq : ((swKernelMaj c N (q * r * s) : ℝ) : ℂ) = (Real.log (N : ℝ) : ℂ) * swKernelC c N (q * r * s) := by
        unfold swKernelMaj; rw [Complex.ofReal_mul, swKernelC_ofReal_re c hN_pos hm_pos]
      rw [hpt_split q hq r hr s hs, mul_add]
      congr 1; rw [hk_eq]
    have hnonprinc_eq :
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            ((Real.log (N : ℝ) : ℂ) * swKernelC c N (q * r * s)) *
            ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
              ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
                (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
                ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                  ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                    else Finset.univ),
                    coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                      coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))) =
        (Real.log (N : ℝ) : ℂ) * famNonPrincSum k c T_N H_N g.cap N sp f := by
      unfold famNonPrincSum
      dsimp only
      rw [Finset.mul_sum]
      have hpush :
          (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
            ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
              ((Real.log (N : ℝ) : ℂ) * swKernelC c N (q * r * s)) *
              ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
                ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
                    (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
                  (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
                  ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                    ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                      else Finset.univ),
                      coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                        coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))) =
          ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
            ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
              ((Real.log (N : ℝ) : ℂ) *
                ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
                    (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
                  (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ)) *
                ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                  ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                    else Finset.univ),
                    coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                      (((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
                        coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ))) *
                        swKernelC c N (q * r * s)) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        set cW : ℂ := ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ)
        set cK : ℂ := swKernelC c N (q * r * s)
        set cC : ℂ := ((upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap primesN (p.1 ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ)
        have hre : cW * ((Real.log (N : ℝ) : ℂ) * cK) * (cC *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))) =
            ((Real.log (N : ℝ) : ℂ) * cC) * ((cW * cK) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t ((q * r * s : ℕ) : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))) := by ring
        rw [hre]
        refine congrArg (((Real.log (N : ℝ) : ℂ) * cC) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ_h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ_t _ => by ring
      rw [hpush]
      simp_rw [Finset.sum_comm (s := famSSet k N f) (t := (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅))]
      simp_rw [Finset.sum_comm (s := famRSet k N sp f) (t := (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [← Finset.mul_sum]
      rw [mul_assoc]
      refine congrArg ((Real.log (N : ℝ) : ℂ) * ·) (congrArg (_ * ·) ?_)
      simp_rw [Finset.sum_comm (s := famSSet k N f)]
      simp_rw [Finset.sum_comm (s := famRSet k N sp f)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ_h _ => ?_
      simp_rw [Finset.sum_comm (s := famSSet k N f)]
      simp_rw [Finset.sum_comm (s := famRSet k N sp f)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ_t _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hsplit_inner, hnonprinc_eq]; simp only [Complex.ofReal_sum]
  have hreal_eq := congrArg Complex.re hcomplex_eq
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hreal_eq
  have hre_le : Real.log (N : ℝ) * (famNonPrincSum k c T_N H_N g.cap N sp f).re ≤
      Real.log (N : ℝ) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖ :=
    mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hL_pos.le
  -- Bound the principal real sum by `(famCorePrincMass + famExtraPrincMass) * volRatio * (1 + gap) * (X * V_N(Z))`!
  have hprinc_sum_le :
      (1 / (fwFacDen f : ℝ)) *
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s) *
            (∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
              rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ))) ≤
      (famCorePrincMass k c N zs sp f + famExtraPrincMass k c N zs sp f) *
        ((sieveVolume N zs / sieveVolume N Z) * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) *
        (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
    have h1 :
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s) *
            (∑ D ∈ ((E_tN ∪ E_hN).erase q).powerset,
              rosserSubsetWeight false g.cap primesN D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ))) ≤
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          qRemoval zs q * famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s)) *
          (sieveVolume N zs * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs => ?_
      have hm_pos : 0 < q * r * s := by
        have hq_pos := (mem_swSharpPrimes_iff.mp hq).1.pos
        have hr_pos : 0 < r := by
          cases f with
          | double _ _ rI _ _ =>
            unfold famRSet at hr; cases hg : envLookupBMax k rI with
            | none => simp [hg] at hr
            | some _ => simp only [hg] at hr; exact (mem_swSharpPrimes_iff.mp hr).1.pos
          | single _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
          | hybrid _ _ _ _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
        have hs_pos : 0 < s := by
          unfold famSSet at hs; simp only [hwS] at hs; exact (mem_swSharpPrimes_iff.mp hs).1.pos
        exact Nat.mul_pos (Nat.mul_pos hq_pos hr_pos) hs_pos
      have hcoeff_nn : 0 ≤ famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s) :=
        mul_nonneg (mul_nonneg (famRWeight_nonneg _ _ _ _) (famSWeight_nonneg _ _ _))
          (swKernelMaj_nonneg hN2 hm_pos hH hK)
      calc _ ≤ (famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s)) *
            (qRemoval zs q * (sieveVolume N zs * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap))) :=
            mul_le_mul_of_nonneg_left (hprinc_le q hq) hcoeff_nn
        _ = _ := by ring
    -- Split `famRSet`/`famRWeight` into `famCorePrincMass + famExtraPrincMass`!
    have hcore_extra :
        (1 / ((fwFacDen f : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
            qRemoval zs q * famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s)) =
        famCorePrincMass k c N zs sp f + famExtraPrincMass k c N zs sp f := by
      have hmaj := famR_majorizes_swR (N := N) hsi hvar hextra (RatQ.isPos_iff.mp hsp_pos.2.2.1).2
        (RatQ.isPos_iff.mp hsp_pos.2.2.2.1).2 hsp_pos.2.2.2.2.1 hsp_pos.2.2.2.2.2
      cases f with
      | single _ _ _ => simp [famCorePrincMass, famExtraPrincMass, famRSet, famRWeight]
      | hybrid _ _ _ _ _ _ => simp [famCorePrincMass, famExtraPrincMass, famRSet, famRWeight]
      | double fd qi rI sI exHi =>
        unfold famCorePrincMass famExtraPrincMass famRSet famRWeight fwFacDen
        cases hg : envLookupBMax k rI with
        | none =>
          simp only [hg, Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero]
          have hsub := hmaj.1
          unfold famRSet at hsub; simp only [hg] at hsub
          have hemp : swRPrimes N sp = ∅ := Finset.subset_empty.mp hsub
          simp [hemp]
        | some trip =>
          rcases trip with ⟨wR, ciR, mdR⟩
          simp only [hg]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          have hsub : swRPrimes N sp ⊆ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val := by
            have := hmaj.1; unfold famRSet at this; simpa [hg] using this
          have hr_ite :
              (∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N (.double fd qi rI sI exHi),
                qRemoval zs q * swRWeight sp r * famSWeight k (.double fd qi rI sI exHi) s * swKernelMaj c N (q * r * s)) =
              ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
                ∑ s ∈ famSSet k N (.double fd qi rI sI exHi),
                  qRemoval zs q * (if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
                    famSWeight k (.double fd qi rI sI exHi) s * swKernelMaj c N (q * r * s) := by
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s _ => by simp [hr]
            · intro r _ hnr; simp [hnr]
          rw [hr_ite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
    calc (1 / (fwFacDen f : ℝ)) * _
        ≤ (1 / (fwFacDen f : ℝ)) *
            ((∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
              qRemoval zs q * famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s)) *
              (sieveVolume N zs * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 / ((fwFacDen f : ℝ) * weightNormalizer c.mode (N : ℝ))) *
            (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
              qRemoval zs q * famRWeight k sp f r * famSWeight k f s * swKernelMaj c N (q * r * s))) *
            ((sieveVolume N zs / sieveVolume N Z) * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) *
            (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
          field_simp [hX_pos.ne', hVZ_pos.ne']
      _ = _ := by rw [hcore_extra]
  unfold famTotalSievedSum
  rw [hreal_eq, mul_add]
  have h2 : (1 / (fwFacDen f : ℝ)) * (Real.log (N : ℝ) * (famNonPrincSum k c T_N H_N g.cap N sp f).re) ≤
      (Real.log (N : ℝ) / (fwFacDen f : ℝ)) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖ := by
    calc _ ≤ (1 / (fwFacDen f : ℝ)) * (Real.log (N : ℝ) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖) :=
          mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ = _ := by ring
  exact add_le_add hprinc_sum_le h2

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
