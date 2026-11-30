import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `PrimeBin18`, Rosser/Folded Bin DP, Cell Scalars, and `PrimeGridHyp` Construction (`OrdinaryCertSound.lean`)

Zero-`sorry`, zero-custom-axiom soundness proofs for Sections 3–4 of `OrdinaryCertCheck.lean`:
1. **Section 1 (`allPrimesOfBins`)**: canonical cost-nonincreasing enumeration of all odd primes
   `≤ exp(zBin / stepInv)` with bin costs `j ∈ {1, ..., zBin}`, plus exact pigeonhole equivalence
   with `oddPrimes52.take m` whenever `m ≤ 52`.
2. **Section 2 (`PrimeBin18Valid`, `computeVolLo18`, `binElemCoeffs18`, `binCountCoeffs18`)**:
   high-precision (`10^18`) prime-bin enclosure validity, exact elementary symmetric polynomial
   and binomial bounds, and certified sieve-volume lower bound `volLo18 / OrdS18 ≤ V_N(Z)`.
3. **Section 3 (Uniform-Cost Bin DP Soundness)**: `runGapDp18_sound`, `runCountDp18_sound`,
   `evalHeadProfileAt_sound`, and `runFoldedDp18_sound` via uniform-cost block induction.
4. **Section 4 (`checkDpTabForCfg`, `checkCellOrdScalars`, `checkCellPrunedRows`, `build_primeGridHyp`)**:
   constructs `OrdinaryBudget.PrimeGridHyp grids grid dpTab c N` directly from
   `PrimeGridSoundness.PrimeGridValid` + `PrimeBin18Valid` + pure-`Init` checker witnesses!
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## Section 1: Canonical Bin-Ordered Prime List `allPrimesOfBins` -/

/-- All odd primes in bin `j` (`exp((j-1)/stepInv) < p ≤ exp(j/stepInv)`), each tagged with cost `j`. -/
noncomputable def binPrimeList (stepInv j : ℕ) : List (ℕ × ℕ) :=
  ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j)).sort (· ≥ ·)).map (fun p => (p, j))

/-- Canonical cost-nonincreasing list of all odd primes in bins `1 .. zBin`. -/
noncomputable def allPrimesOfBins (stepInv : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => binPrimeList stepInv (j + 1) ++ allPrimesOfBins stepInv j

theorem mem_binPrimeList_iff {stepInv j : ℕ} {q : ℕ × ℕ} :
    q ∈ binPrimeList stepInv j ↔
      q.1 ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) ∧ q.2 = j := by
  unfold binPrimeList
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
  · rintro ⟨hp, hq2⟩; exact ⟨q.1, hp, Prod.ext rfl hq2.symm⟩

theorem binPrimeList_nodup_fst (stepInv j : ℕ) :
    ((binPrimeList stepInv j).map Prod.fst).Nodup := by
  unfold binPrimeList
  rw [List.map_map]
  have hfun : (Prod.fst ∘ fun p : ℕ => (p, j)) = id := rfl
  rw [hfun, List.map_id]
  exact Finset.sort_nodup _ _

theorem mem_allPrimesOfBins_iff {stepInv zBin : ℕ} {q : ℕ × ℕ} :
    q ∈ allPrimesOfBins stepInv zBin ↔
      1 ≤ q.2 ∧ q.2 ≤ zBin ∧ q.1 ∈ oddPrimesInBin (binLo stepInv q.2) (binHi stepInv q.2) := by
  induction zBin with
  | zero =>
    simp only [allPrimesOfBins, List.not_mem_nil, false_iff, not_and]
    intro h1 h0; lia
  | succ k ih =>
    simp only [allPrimesOfBins, List.mem_append, mem_binPrimeList_iff, ih]
    constructor
    · rintro (⟨hp, hq2⟩ | ⟨h1, h2, hp⟩)
      · exact ⟨by lia, by lia, hq2.symm ▸ hp⟩
      · exact ⟨h1, Nat.le_succ_of_le h2, hp⟩
    · rintro ⟨h1, h2, hp⟩
      rcases eq_or_lt_of_le h2 with hEq | hlt
      · left; exact ⟨hEq ▸ hp, hEq⟩
      · right; exact ⟨h1, by lia, hp⟩

theorem sortedCosts_append_of_ge {l₁ l₂ : List (ℕ × ℕ)} {k : ℕ}
    (h1 : ∀ q ∈ l₁, q.2 = k) (h2 : ∀ q ∈ l₂, q.2 ≤ k) (hs2 : SortedCosts l₂) :
    SortedCosts (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using hs2
  | cons a rest ih =>
    simp only [List.cons_append]
    have hak : a.2 = k := h1 a List.mem_cons_self
    refine SortedCosts.cons ?_ (ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)))
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · rw [hak, h1 q (List.mem_cons_of_mem _ hq1)]
    · rw [hak]; exact h2 q hq2

theorem allPrimesOfBins_sorted (stepInv zBin : ℕ) :
    SortedCosts (allPrimesOfBins stepInv zBin) := by
  induction zBin with
  | zero => exact SortedCosts.nil
  | succ k ih =>
    unfold allPrimesOfBins
    exact sortedCosts_append_of_ge (k := k + 1)
      (fun q hq => (mem_binPrimeList_iff.mp hq).2)
      (fun q hq => Nat.le_succ_of_le (mem_allPrimesOfBins_iff.mp hq).2.1)
      ih

theorem allPrimesOfBins_primes3 {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) : q.1.Prime ∧ 3 ≤ q.1 := by
  obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
  have hmem := mem_oddPrimesInBin_iff.mp hbin
  exact ⟨hmem.2.2.1, by lia⟩

theorem allPrimesOfBins_cost_le {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) :
    (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ)) := by
  obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
  exact (mem_oddPrimesInBin_iff.mp hbin).2.1

theorem allPrimesOfBins_le_exp {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) :
    (q.1 : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) := by
  obtain ⟨_, hq2, _⟩ := mem_allPrimesOfBins_iff.mp hq
  refine (allPrimesOfBins_cost_le hq).trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq2) (Nat.cast_nonneg _)

theorem allPrimesOfBins_nodup (stepInv zBin : ℕ) :
    ((allPrimesOfBins stepInv zBin).map Prod.fst).Nodup := by
  induction zBin with
  | zero => simp [allPrimesOfBins]
  | succ k ih =>
    unfold allPrimesOfBins
    rw [List.map_append, List.nodup_append]
    refine ⟨binPrimeList_nodup_fst stepInv (k + 1), ih, ?_⟩
    intro p hp1 p2 hp2 heq
    subst heq
    rcases List.mem_map.mp hp1 with ⟨q1, hq1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨q2, hq2, hqeq⟩
    have h1 := mem_oddPrimesInBin_iff.mp (mem_binPrimeList_iff.mp hq1).1
    have h2m := mem_allPrimesOfBins_iff.mp hq2
    have h2 := mem_oddPrimesInBin_iff.mp h2m.2.2
    rw [hqeq] at h2
    have hhi_le_lo : binHi stepInv q2.2 ≤ binLo stepInv (k + 1) := by
      unfold binHi binLo
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2m.2.1) (Nat.cast_nonneg _)
    have hexp_le : Real.exp (binHi stepInv q2.2) ≤ Real.exp (binLo stepInv (k + 1)) :=
      Real.exp_le_exp.mpr hhi_le_lo
    linarith [h1.1, h2.2.1]

theorem allPrimesOfBins_maxCost (stepInv zBin : ℕ) :
    maxPrimeCost (allPrimesOfBins stepInv zBin) ≤ zBin := by
  cases h : allPrimesOfBins stepInv zBin with
  | nil => simp [maxPrimeCost]
  | cons a rest =>
    simp only [maxPrimeCost]
    exact (mem_allPrimesOfBins_iff.mp (h ▸ List.mem_cons_self)).2.1

theorem mem_allPrimesOfBins_map_fst_iff {stepInv zBin r : ℕ} (hsi : 0 < stepInv) :
    r ∈ (allPrimesOfBins stepInv zBin).map Prod.fst ↔
      r.Prime ∧ Odd r ∧ (r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) := by
  constructor
  · intro hr
    rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
    obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
    have hm := mem_oddPrimesInBin_iff.mp hbin
    exact ⟨hm.2.2.1, hm.2.2.1.odd_of_ne_two (by lia), allPrimesOfBins_le_exp hq⟩
  · rintro ⟨hrP, hrOdd, hrLe⟩
    have hr3 : 3 ≤ r := by
      have h2 := hrP.two_le
      have hne2 : r ≠ 2 := fun h => by subst h; rcases hrOdd with ⟨t, ht⟩; lia
      lia
    have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
    have hrR_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by lia)
    have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos hrR_gt1
    have hlog_le : Real.log (r : ℝ) ≤ (zBin : ℝ) / (stepInv : ℝ) :=
      (Real.log_le_iff_le_exp (by linarith)).mpr hrLe
    set x : ℝ := Real.log (r : ℝ) * (stepInv : ℝ)
    have hx_pos : 0 < x := mul_pos hlog_pos hsiR
    have hx_le : x ≤ (zBin : ℝ) := (le_div_iff₀ hsiR).mp hlog_le
    set j : ℕ := Nat.ceil x
    have hj_ge1 : 1 ≤ j := by
      have : 0 < j := Nat.ceil_pos.mpr hx_pos
      lia
    have hj_le : j ≤ zBin := Nat.ceil_le.mpr hx_le
    have hlo_lt : binLo stepInv j < Real.log (r : ℝ) := by
      unfold binLo
      rw [div_lt_iff₀ hsiR]
      have hlt : ((j - 1 : ℕ) : ℝ) < x := by
        have h1 : j - 1 < j := by lia
        by_contra hge; push Not at hge
        have hcle := Nat.ceil_le.mpr hge
        lia
      exact hlt
    have hle_hi : Real.log (r : ℝ) ≤ binHi stepInv j := by
      unfold binHi
      rw [le_div_iff₀ hsiR]
      exact Nat.le_ceil x
    have hbin : r ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) := by
      rw [mem_oddPrimesInBin_iff]
      refine ⟨?_, ?_, hrP, by lia⟩
      · exact (Real.lt_log_iff_exp_lt (by linarith)).mp hlo_lt
      · exact (Real.log_le_iff_le_exp (by linarith)).mp hle_hi
    exact List.mem_map.mpr ⟨(r, j), mem_allPrimesOfBins_iff.mpr ⟨hj_ge1, hj_le, hbin⟩, rfl⟩

theorem allPrimesOfBins_cover {stepInv zBin N : ℕ} (hsi : 0 < stepInv) (heven : Even N) :
    ∀ r : ℕ, r.Prime → ¬ r ∣ N →
      ((r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) ↔
        r ∈ (allPrimesOfBins stepInv zBin).map Prod.fst) := by
  intro r hrP hrnd
  have hrOdd : Odd r := by
    have hne2 : r ≠ 2 := fun h2 => hrnd (h2 ▸ even_iff_two_dvd.mp heven)
    exact hrP.odd_of_ne_two hne2
  rw [mem_allPrimesOfBins_map_fst_iff hsi]
  exact ⟨fun h => ⟨hrP, hrOdd, h⟩, fun h => h.2.2⟩

/-- **Exact Pigeonhole Equivalence with `oddPrimes52` (`allPrimesOfBins_eq_oddPrimes52`)**:
    whenever `m := (allPrimesOfBins stepInv zBin).length ≤ 52`, the first `m` primes of `oddPrimes52`
    enumerate the EXACT set of all odd primes `≤ exp(zBin / stepInv)`! -/
theorem allPrimesOfBins_eq_oddPrimes52 {stepInv zBin : ℕ} (hsi : 0 < stepInv)
    (hm : (allPrimesOfBins stepInv zBin).length ≤ 52) :
    let m := (allPrimesOfBins stepInv zBin).length
    let Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
    (∀ i < m, (oddPrimes52.getD i 3 : ℝ) ≤ Z) ∧
    (∀ r : ℕ, r.Prime → Odd r → ((r : ℝ) ≤ Z ↔ ∃ i < m, oddPrimes52.getD i 3 = r)) := by
  intro m Z
  set S : Finset ℕ := ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset
  have hS_card : S.card = m := by
    rw [List.toFinset_card_of_nodup (allPrimesOfBins_nodup stepInv zBin), List.length_map]
  have hS_mem : ∀ r : ℕ, r ∈ S ↔ r.Prime ∧ Odd r ∧ (r : ℝ) ≤ Z := fun r => by
    simp only [S, Z, List.mem_toFinset, mem_allPrimesOfBins_map_fst_iff hsi]
  -- Every prime in `oddPrimes52.take m` is `≤ Z`!
  have htake_le : ∀ i < m, (oddPrimes52.getD i 3 : ℝ) ≤ Z := by
    intro i hi
    by_contra hgt; push Not at hgt
    -- Then EVERY `r ∈ S` satisfies `r < oddPrimes52.getD i 3 ≤ 241`, so `S ⊆ {p_0, ..., p_{i-1}}`!
    have hi52 : i < 52 := lt_of_lt_of_le hi hm
    have hpi_le241 : oddPrimes52.getD i 3 ≤ 241 := by
      have hchk : oddPrimes52.all (fun p => Nat.ble p 241) = true := by decide +kernel
      have hltL : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi52
      have hmem : oddPrimes52.getD i 3 ∈ oddPrimes52 := by
        rw [List.getD_eq_getElem _ _ hltL]; exact List.getElem_mem hltL
      exact Nat.ble_eq.mp (List.all_eq_true.mp hchk _ hmem)
    have hsub : S ⊆ (Finset.range i).image (fun k => oddPrimes52.getD k 3) := by
      intro r hr
      obtain ⟨hrP, hrOdd, hrZ⟩ := (hS_mem r).mp hr
      have hr_lt : r < oddPrimes52.getD i 3 := by exact_mod_cast lt_of_le_of_lt hrZ hgt
      have hr3 : 3 ≤ r := by
        have hne2 : r ≠ 2 := fun h => by subst h; rcases hrOdd with ⟨t, ht⟩; lia
        have := hrP.two_le; lia
      have hr_in : r ∈ oddPrimes52 := oddPrimes52_complete_le_241 r (by lia) hrP hr3
      rcases List.mem_iff_getElem.mp hr_in with ⟨k, hkL, hrk⟩
      have hk52 : k < 52 := by rw [oddPrimes52_length] at hkL; exact hkL
      have hget : oddPrimes52.getD k 3 = r := by rw [List.getD_eq_getElem _ _ hkL]; exact hrk
      have hki : k < i := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · lia
        · have := oddPrimes52_getD_strictMono hlt hk52; lia
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hki, hget⟩
    have hcard_le : S.card ≤ i :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    lia
  refine ⟨htake_le, fun r hrP hrOdd => ?_⟩
  constructor
  · intro hrZ
    -- Show `S = (Finset.range m).image (oddPrimes52.getD · 3)` by subset + equal cardinality!
    set T : Finset ℕ := (Finset.range m).image (fun k => oddPrimes52.getD k 3)
    have hT_sub : T ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      have hk52 : k < 52 := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
      obtain ⟨hpP, hp3⟩ := oddPrimes52_getD_prime_ge3 hk52
      exact (hS_mem _).mpr ⟨hpP, hpP.odd_of_ne_two (by lia), htake_le k (Finset.mem_range.mp hk)⟩
    have hT_card : T.card = m := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb heq
        by_contra hne
        exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp ha) hm)
          (lt_of_lt_of_le (Finset.mem_range.mp hb) hm) hne heq
    have hTS : T = S := Finset.eq_of_subset_of_card_le hT_sub (by lia)
    have hrT : r ∈ T := hTS ▸ (hS_mem r).mpr ⟨hrP, hrOdd, hrZ⟩
    rcases Finset.mem_image.mp hrT with ⟨k, hk, hkr⟩
    exact ⟨k, Finset.mem_range.mp hk, hkr⟩
  · rintro ⟨i, hi, rfl⟩
    exact htake_le i hi

/-! ## Section 2: `PrimeBin18Valid`, `computeVolLo18`, `binElemCoeffs18`, and `binCountCoeffs18` -/

/-- Exact validity specification of a high-precision (`10^28` gap/survival, `10^18` count)
    prime-bin enclosure `PrimeBin18`. -/
structure PrimeBin18Valid (stepInv j : ℕ) (b : PrimeBin18) : Prop where
  hSmallNodup : b.smallPrimes.Nodup
  hSmallSub   : ∀ p ∈ b.smallPrimes, p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j)
  hRestCount  : SciHi18.MemUpper
    ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset).card : ℝ)
    b.restCountHi
  hRestMass   :
    (∑ p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset,
      (1 : ℝ) / ((p : ℝ) - 1)) ≤ (b.restMassHi : ℝ) / (S28 : ℝ)
  hRestMassNN : 0 ≤ b.restMassHi
  hSurvPos    : 0 < b.survLo18
  hSurvLe     : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)

/-- Exact product lower bound:
    `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} oddPrimeBinSurvival j`. -/
theorem computeVolLo18_le_prod_survival {stepInv zBin : ℕ} {bins18 : ℕ → PrimeBin18}
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      ∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
  have hgo : ∀ (rem start : ℕ) (acc : ℤ),
      1 ≤ start → start + rem = zBin + 1 → 0 ≤ acc →
      ((computeVolLo18.go bins18 rem start acc : ℝ) / (OrdS18 : ℝ)) ≤
        ((acc : ℝ) / (S28 : ℝ)) *
          ∏ j ∈ Finset.Ico start (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc _ hst _
      have hIco : Finset.Ico start (zBin + 1) = ∅ := Finset.Ico_eq_empty (by lia)
      simp only [computeVolLo18.go, hIco, Finset.prod_empty, mul_one]
      have hed : ((acc / SCALE : ℤ) : ℝ) * (SCALE : ℝ) ≤ (acc : ℝ) := by
        exact_mod_cast ediv_mul_le_self acc SCALE_pos
      have hmul : (S28 : ℝ) = (SCALE : ℝ) * (OrdS18 : ℝ) := by exact_mod_cast S28_eq_SCALE_mul_S18
      rw [hmul, div_le_div_iff₀ S18_real_pos (mul_pos SCALE_real_pos S18_real_pos)]
      have hstep := mul_le_mul_of_nonneg_right hed S18_real_pos.le
      linarith
    | succ r ih =>
      intro start acc hst1 hst hacc0
      unfold computeVolLo18.go
      have hst_le : start ≤ zBin := by lia
      have hv := hb start hst1 hst_le
      have hnext0 : 0 ≤ (acc * (bins18 start).survLo18) / S28 :=
        Int.ediv_nonneg (mul_nonneg hacc0 hv.hSurvPos.le) S28_pos.le
      have hrec := ih (start + 1) ((acc * (bins18 start).survLo18) / S28) (by lia) (by lia) hnext0
      have hIco : Finset.Ico start (zBin + 1) = insert start (Finset.Ico (start + 1) (zBin + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hIco, Finset.prod_insert (by simp)]
      have hstep : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ) ≤
          ((acc : ℝ) / (S28 : ℝ)) * oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start) := by
        have hed : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) * (S28 : ℝ) ≤
            (acc : ℝ) * ((bins18 start).survLo18 : ℝ) := by
          exact_mod_cast ediv_mul_le_self (acc * (bins18 start).survLo18) S28_pos
        have h1 : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ) ≤
            ((acc : ℝ) / (S28 : ℝ)) * (((bins18 start).survLo18 : ℝ) / (S28 : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ S28_real_pos (mul_pos S28_real_pos S28_real_pos)]
          have hm := mul_le_mul_of_nonneg_right hed S28_real_pos.le
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hv.hSurvLe
          (div_nonneg (by exact_mod_cast hacc0) S28_real_pos.le))
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (start + 1) (zBin + 1),
          oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) :=
        Finset.prod_nonneg fun j hj => by
          have hvj := hb j (by have := (Finset.mem_Ico.mp hj).1; lia) (by have := (Finset.mem_Ico.mp hj).2; lia)
          exact le_trans (div_nonneg (by exact_mod_cast hvj.hSurvPos.le) S28_real_pos.le) hvj.hSurvLe
      calc ((computeVolLo18.go bins18 r (start + 1) ((acc * (bins18 start).survLo18) / S28) : ℝ) / (OrdS18 : ℝ))
          ≤ ((((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ)) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := hrec
        _ ≤ (((acc : ℝ) / (S28 : ℝ)) * oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start)) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) :=
            mul_le_mul_of_nonneg_right hstep hprod_nn
        _ = ((acc : ℝ) / (S28 : ℝ)) * (oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) := by ring
  have h1 := hgo zBin 1 S28 le_rfl (by lia) S28_pos.le
  rw [div_self S28_real_pos.ne', one_mul] at h1
  exact h1

/-- Exact product lower bound: `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} survival(j) ≤ V_N(Z)`! -/
theorem computeVolLo18_le_sieveVolume {stepInv zBin N : ℕ} {bins18 : ℕ → PrimeBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  refine le_trans (computeVolLo18_le_prod_survival hb) ?_
  have hprod_all :
      (∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) =
      ∏ p ∈ ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (zBin + 1)) : Set ℕ)
        (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)) := by
      intro j1 hj1 j2 hj2 hne
      show Disjoint (oddPrimesInBin (binLo stepInv j1) (binHi stepInv j1))
        (oddPrimesInBin (binLo stepInv j2) (binHi stepInv j2))
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := mem_oddPrimesInBin_iff.mp hp1
      have h2 := mem_oddPrimesInBin_iff.mp hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : binHi stepInv j1 ≤ binLo stepInv j2 := by
          unfold binHi binLo; exact div_le_div_of_nonneg_right (by exact_mod_cast (show j1 ≤ j2 - 1 by lia)) (Nat.cast_nonneg _)
        linarith [Real.exp_le_exp.mpr hle, h1.2.1, h2.1]
      · have hle : binHi stepInv j2 ≤ binLo stepInv j1 := by
          unfold binHi binLo; exact div_le_div_of_nonneg_right (by exact_mod_cast (show j2 ≤ j1 - 1 by lia)) (Nat.cast_nonneg _)
        linarith [Real.exp_le_exp.mpr hle, h2.2.1, h1.1]
    have hbiU : (Finset.Ico 1 (zBin + 1)).biUnion (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)) =
        ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Ico, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, hp⟩
        exact ⟨(p, j), mem_allPrimesOfBins_iff.mpr ⟨hj1, by lia, hp⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨h1, h2, hp⟩ := mem_allPrimesOfBins_iff.mp hq
        exact ⟨q.2, ⟨h1, by lia⟩, hp⟩
    rw [← hbiU, Finset.prod_biUnion hdisj]
    rfl
  rw [hprod_all]
  -- `sieveVolume N Z` is the product over the subset `p ∤ N`, and every factor is in `(0, 1]`!
  unfold sieveVolume
  set Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
  set S_all := ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset
  set S_N := (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  have hsub : S_N ⊆ S_all := by
    intro p hp
    simp only [S_N, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
    have hZ_nn : 0 ≤ Z := (Real.exp_pos _).le
    have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff hZ_nn).mp hp.1
    exact List.mem_toFinset.mpr ((allPrimesOfBins_cover hsi heven p hp.2.1 hp.2.2).mp hpZ)
  have hsplit : (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) =
      ∏ p ∈ S_all, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_sdiff hsub
  have hsdiff_le1 : (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤ 1 := by
    have hprod_le : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ 1) → ∏ p ∈ s, f p ≤ 1 := by
      intro s f; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro h0 h1; rw [Finset.prod_insert ha]
        have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
        calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a s)) hs1 hs0 zero_le_one
          _ = 1 := one_mul 1
    refine hprod_le _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp_mem := (mem_allPrimesOfBins_map_fst_iff hsi).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hne2 : p ≠ 2 := fun h => by subst h; rcases hp_mem.2.1 with ⟨t, ht⟩; lia
        exact_mod_cast (show 3 ≤ p by have := hp_mem.1.two_le; lia)
      have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have hp_mem := (mem_allPrimesOfBins_map_fst_iff hsi).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hne2 : p ≠ 2 := fun h => by subst h; rcases hp_mem.2.1 with ⟨t, ht⟩; lia
        exact_mod_cast (show 3 ≤ p by have := hp_mem.1.two_le; lia)
      have hinv : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hSN_nn : 0 ≤ ∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    (sieveVolume_pos_of_even heven Z).le
  rw [← hsplit]
  calc (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
      ≤ 1 * (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_right hsdiff_le1 hSN_nn
    _ = ∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := one_mul _

/-- Elementary symmetric polynomial `e_r(S; g) = ∑_{T ⊆ S, |T| = r} ∏_{p ∈ T} g(p)`. -/
noncomputable def elemSymm (g : ℕ → ℝ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard r, ∏ p ∈ T, g p

theorem elemSymm_zero (g : ℕ → ℝ) (S : Finset ℕ) : elemSymm g S 0 = 1 := by
  simp [elemSymm]

theorem elemSymm_nonneg {g : ℕ → ℝ} {S : Finset ℕ} (hg : ∀ p ∈ S, 0 ≤ g p) (r : ℕ) :
    0 ≤ elemSymm g S r :=
  Finset.sum_nonneg fun _ hT => Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hT).1 hp)

/-- Pascal recurrence for `elemSymm`: `e_{r+1}(insert a S) = e_{r+1}(S) + g(a) * e_r(S)` for `a ∉ S`. -/
theorem elemSymm_insert_succ (g : ℕ → ℝ) {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (r : ℕ) :
    elemSymm g (insert a S) (r + 1) = elemSymm g S (r + 1) + g a * elemSymm g S r := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T1 hT1 T2 hT2 heq
      have h1 : a ∉ T1 := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
      have h2 : a ∉ T2 := fun h => ha ((Finset.mem_powersetCard.mp hT2).1 h)
      simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun z : Finset ℕ => z.erase a) heq
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))

/-- Classical Maclaurin/multinomial upper bound: `r! * e_r(S; g) ≤ (∑_{p ∈ S} g p)^r` for `g ≥ 0`! -/
theorem factorial_mul_elemSymm_le_sum_pow {g : ℕ → ℝ} {S : Finset ℕ}
    (hg : ∀ p ∈ S, 0 ≤ g p) :
    ∀ r : ℕ, (r.factorial : ℝ) * elemSymm g S r ≤ (∑ p ∈ S, g p) ^ r := by
  induction S using Finset.induction_on with
  | empty =>
    intro r
    cases r with
    | zero => simp [elemSymm]
    | succ k =>
      have hemp : Finset.powersetCard (k + 1) (∅ : Finset ℕ) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [elemSymm, hemp]
  | @insert a S ha ih =>
    have hgS : ∀ p ∈ S, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a S)
    have hsumS : 0 ≤ ∑ p ∈ S, g p := Finset.sum_nonneg hgS
    intro r
    cases r with
    | zero => simp [elemSymm]
    | succ k =>
      rw [elemSymm_insert_succ g ha k, Finset.sum_insert ha, mul_add]
      have h1 : ((k + 1).factorial : ℝ) * elemSymm g S (k + 1) ≤ (∑ p ∈ S, g p) ^ (k + 1) :=
        ih hgS (k + 1)
      have h2 : ((k + 1).factorial : ℝ) * (g a * elemSymm g S k) ≤
          (k + 1 : ℝ) * g a * (∑ p ∈ S, g p) ^ k := by
        rw [Nat.factorial_succ]; push_cast
        have ihk := ih hgS k
        calc ((k : ℝ) + 1) * (k.factorial : ℝ) * (g a * elemSymm g S k)
            = ((k : ℝ) + 1) * g a * ((k.factorial : ℝ) * elemSymm g S k) := by ring
          _ ≤ ((k : ℝ) + 1) * g a * (∑ p ∈ S, g p) ^ k :=
              mul_le_mul_of_nonneg_left ihk (by positivity)
      -- By Bernoulli / binomial expansion: `(x + y)^{k+1} ≥ y^{k+1} + (k+1) * x * y^k` for `x, y ≥ 0`!
      have hbin : (∑ p ∈ S, g p) ^ (k + 1) + (k + 1 : ℝ) * g a * (∑ p ∈ S, g p) ^ k ≤
          (g a + ∑ p ∈ S, g p) ^ (k + 1) := by
        clear h1 h2 ih hg hgS
        induction k with
        | zero => simp [add_comm]
        | succ m ihm =>
          have hpow : (g a + ∑ p ∈ S, g p) ^ (m + 2) = (g a + ∑ p ∈ S, g p) * (g a + ∑ p ∈ S, g p) ^ (m + 1) := by
            rw [pow_succ']
          have hstep := mul_le_mul_of_nonneg_left ihm (add_nonneg hga hsumS)
          have hsq_nn : 0 ≤ g a * ((m + 1 : ℝ) * g a * (∑ p ∈ S, g p) ^ m) := by positivity
          have hexp : (g a + ∑ p ∈ S, g p) * ((∑ p ∈ S, g p) ^ (m + 1) + (m + 1 : ℝ) * g a * (∑ p ∈ S, g p) ^ m) =
              (∑ p ∈ S, g p) ^ (m + 2) + ((m + 1 : ℝ) + 1) * g a * (∑ p ∈ S, g p) ^ (m + 1) +
              g a * ((m + 1 : ℝ) * g a * (∑ p ∈ S, g p) ^ m) := by ring
          push_cast at hstep ihm ⊢
          linarith
      linarith

/-- Disjoint union convolution for `elemSymm`: `e_r(A ∪ B) = ∑_{k=0}^r e_k(A) * e_{r-k}(B)`. -/
theorem elemSymm_union_disjoint (g : ℕ → ℝ) {A B : Finset ℕ} (hd : Disjoint A B) (r : ℕ) :
    elemSymm g (A ∪ B) r = ∑ k ∈ Finset.range (r + 1), elemSymm g A k * elemSymm g B (r - k) := by
  induction A using Finset.induction_on generalizing r with
  | empty =>
    simp only [Finset.empty_union]
    rw [Finset.sum_eq_single 0]
    · simp [elemSymm_zero]
    · intro k _ hk
      have hemp : Finset.powersetCard k (∅ : Finset ℕ) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp; lia)
      simp [elemSymm, hemp]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h
  | @insert a A ha ih =>
    have haB : a ∉ B := Finset.disjoint_left.mp hd (Finset.mem_insert_self a A)
    have haAB : a ∉ A ∪ B := by simp [ha, haB]
    have hd' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert a A) hd
    cases r with
    | zero => simp [elemSymm_zero]
    | succ m =>
      rw [Finset.insert_union, elemSymm_insert_succ g haAB m, ih hd' (m + 1), ih hd' m,
        Finset.mul_sum]
      have hsplit : ∑ k ∈ Finset.range (m + 2), elemSymm g (insert a A) k * elemSymm g B (m + 1 - k) =
          elemSymm g (insert a A) 0 * elemSymm g B (m + 1) +
          ∑ k ∈ Finset.range (m + 1), elemSymm g (insert a A) (k + 1) * elemSymm g B (m - k) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
        ring
      rw [hsplit]
      have hsplitA : ∑ k ∈ Finset.range (m + 2), elemSymm g A k * elemSymm g B (m + 1 - k) =
          elemSymm g A 0 * elemSymm g B (m + 1) +
          ∑ k ∈ Finset.range (m + 1), elemSymm g A (k + 1) * elemSymm g B (m - k) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
        ring
      rw [hsplitA, elemSymm_zero, elemSymm_zero]
      have hbody : ∑ k ∈ Finset.range (m + 1), elemSymm g (insert a A) (k + 1) * elemSymm g B (m - k) =
          (∑ k ∈ Finset.range (m + 1), elemSymm g A (k + 1) * elemSymm g B (m - k)) +
          ∑ k ∈ Finset.range (m + 1), g a * (elemSymm g A k * elemSymm g B (m - k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [elemSymm_insert_succ g ha k]; ring
      rw [hbody]; ring

/-! ### Soundness of `binElemCoeffs18` (`S28` Scale) and `binCountCoeffs18` (`SciHi18`) -/

private theorem elemSymm_eq_zero_of_card_lt (g : ℕ → ℝ) {S : Finset ℕ} {r : ℕ} (h : S.card < r) :
    elemSymm g S r = 0 := by
  unfold elemSymm
  rw [Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

private theorem smallStepGo_len (p : ℕ) :
    ∀ (prev : ℤ) (l : List ℤ), (binElemCoeffs18.go p prev l).length = l.length
  | _, [] => rfl
  | prev, c :: rest => by simp [binElemCoeffs18.go, smallStepGo_len p c rest]

private theorem smallStep_sound {g : ℕ → ℝ} {p : ℕ} (hp3 : 3 ≤ p)
    (hgp : g p = 1 / ((p : ℝ) - 1)) :
    ∀ (cs : List ℤ) (A : Finset ℕ) (nS : ℕ),
      p ∉ A → (∀ q ∈ A, 0 ≤ g q) →
      cs.length = nS + 1 →
      (∀ k ≤ nS, 0 ≤ cs.getD k 0 ∧ elemSymm g A k ≤ (cs.getD k 0 : ℝ) / (S28 : ℝ)) →
      let res := match cs with | [] => [] | c0 :: rest => c0 :: binElemCoeffs18.go p c0 rest
      res.length = nS + 1 ∧
      ∀ k ≤ nS, 0 ≤ res.getD k 0 ∧ elemSymm g (insert p A) k ≤ (res.getD k 0 : ℝ) / (S28 : ℝ) := by
  intro cs A nS hpA hgA hlen hcs
  have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast (show 0 < p - 1 by lia)
  have hp1_R : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hp1_cast : (((p - 1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.cast_sub (by lia), Nat.cast_one]
  have hgo : ∀ (rest : List ℤ) (prev : ℤ) (idx : ℕ),
      0 ≤ prev → elemSymm g A idx ≤ (prev : ℝ) / (S28 : ℝ) →
      (∀ t < rest.length, 0 ≤ rest.getD t 0 ∧
        elemSymm g A (idx + 1 + t) ≤ (rest.getD t 0 : ℝ) / (S28 : ℝ)) →
      (binElemCoeffs18.go p prev rest).length = rest.length ∧
      ∀ t < rest.length,
        0 ≤ (binElemCoeffs18.go p prev rest).getD t 0 ∧
        elemSymm g (insert p A) (idx + 1 + t) ≤ ((binElemCoeffs18.go p prev rest).getD t 0 : ℝ) / (S28 : ℝ) := by
    intro rest
    induction rest with
    | nil => intro _ _ _ _ _; exact ⟨rfl, fun _ ht => by simp at ht⟩
    | cons c tl ih =>
      intro prev idx hprev0 hprev_bd hrest
      have hc0 := hrest 0 (by simp)
      simp only [List.getD_cons_zero, Nat.add_zero] at hc0
      have hcd_nn : 0 ≤ ceilDiv prev ((p - 1 : ℕ) : ℤ) := by
        have h1 := self_le_ceilDiv_mul prev hp1_pos
        nlinarith
      have hcd_bd : g p * elemSymm g A idx ≤ (ceilDiv prev ((p - 1 : ℕ) : ℤ) : ℝ) / (S28 : ℝ) := by
        have h1 : (prev : ℝ) ≤ (ceilDiv prev ((p - 1 : ℕ) : ℤ) : ℝ) * ((p : ℝ) - 1) := by
          have := (Int.cast_le (R := ℝ)).mpr (self_le_ceilDiv_mul prev hp1_pos)
          rw [Int.cast_mul, hp1_cast] at this
          exact this
        have h2 : (prev : ℝ) / ((p : ℝ) - 1) ≤ (ceilDiv prev ((p - 1 : ℕ) : ℤ) : ℝ) :=
          (div_le_iff₀ hp1_R).mpr h1
        rw [hgp]
        calc (1 / ((p : ℝ) - 1)) * elemSymm g A idx
            ≤ (1 / ((p : ℝ) - 1)) * ((prev : ℝ) / (S28 : ℝ)) :=
              mul_le_mul_of_nonneg_left hprev_bd (div_nonneg zero_le_one hp1_R.le)
          _ = ((prev : ℝ) / ((p : ℝ) - 1)) / (S28 : ℝ) := by ring
          _ ≤ (ceilDiv prev ((p - 1 : ℕ) : ℤ) : ℝ) / (S28 : ℝ) :=
              div_le_div_of_nonneg_right h2 S28_real_pos.le
      have hrec := ih c (idx + 1) hc0.1 hc0.2 (fun t ht => by
        have hr := hrest (t + 1) (by simp; lia)
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr)
      refine ⟨by simp [binElemCoeffs18.go, hrec.1], fun t ht => ?_⟩
      cases t with
      | zero =>
        simp only [binElemCoeffs18.go, List.getD_cons_zero, Nat.add_zero]
        refine ⟨add_nonneg hc0.1 hcd_nn, ?_⟩
        rw [elemSymm_insert_succ g hpA idx, Int.cast_add, add_div]
        linarith [hc0.2, hcd_bd]
      | succ t' =>
        simp only [binElemCoeffs18.go, List.getD_cons_succ]
        have hidx : idx + 1 + (t' + 1) = (idx + 1) + 1 + t' := by lia
        rw [hidx]
        exact hrec.2 t' (by simp at ht; lia)
  cases cs with
  | nil => simp at hlen
  | cons c0 tl =>
    have htl_len : tl.length = nS := by simp at hlen; lia
    have hc0 := hcs 0 (Nat.zero_le nS)
    simp only [List.getD_cons_zero] at hc0
    have hres := hgo tl c0 0 hc0.1 hc0.2 (fun t ht => by
      have hk := hcs (t + 1) (by lia)
      simpa [List.getD_cons_succ, Nat.add_comm] using hk)
    refine ⟨by simp [hres.1, htl_len], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, elemSymm_zero]
      exact ⟨hc0.1, by simpa [elemSymm_zero] using hc0.2⟩
    | succ k' =>
      simp only [List.getD_cons_succ]
      simpa [Nat.add_comm] using hres.2 k' (by lia)

private theorem binElemCoeffs18_length_le (b : PrimeBin18) (rMax : ℕ) :
    (binElemCoeffs18 b rMax).length ≤ rMax + 1 := by
  have hfl : ∀ (ps : List ℕ) (cs : List ℤ),
      (ps.foldl (fun cs p => match cs with | [] => [] | c0 :: rest => c0 :: binElemCoeffs18.go p c0 rest) cs).length =
        cs.length := by
    intro ps
    induction ps with
    | nil => intro cs; rfl
    | cons p tl ihp =>
      intro cs
      cases cs with
      | nil => rw [List.foldl_cons, ihp]
      | cons c0 rest => rw [List.foldl_cons, ihp]; simp [smallStepGo_len]
  unfold binElemCoeffs18; dsimp only
  split_ifs
  · exact le_trans (le_of_eq (hfl _ _)) (by simp)
  · have hbr : ∀ (rem r : ℕ) (cur : ℤ) (acc : List ℤ),
        (binElemCoeffs18.buildRest b rem r cur acc).length = rem + acc.length := by
      intro rem; induction rem with
      | zero => intro _ _ acc; simp [binElemCoeffs18.buildRest]
      | succ m ihm => intro r cur acc; unfold binElemCoeffs18.buildRest; rw [ihm]; simp; lia
    rw [hbr]; simp
  · have hcv : ∀ (sc rc : List ℤ) (rem : ℕ) (acc : List ℤ),
        (binElemCoeffs18.conv rMax sc rc rem acc).length = rem + acc.length := by
      intro sc rc rem; induction rem with
      | zero => intro acc; simp [binElemCoeffs18.conv]
      | succ m ihm => intro acc; unfold binElemCoeffs18.conv; rw [ihm]; simp; lia
    simp [hcv]

set_option maxHeartbeats 600000 in
/-- Soundness of `binElemCoeffs18`: for every `r ≤ rMax`, `(binElemCoeffs18 b rMax).getD r 0 / 10^28`
    is nonnegative and upper-bounds `e_r(oddPrimesInBin j; p ↦ 1 / (p - 1))`! -/
theorem binElemCoeffs18_sound {stepInv j rMax : ℕ} {b : PrimeBin18}
    (hb : PrimeBin18Valid stepInv j b) (r : ℕ) (hr : r ≤ rMax) :
    let S := oddPrimesInBin (binLo stepInv j) (binHi stepInv j)
    let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    0 ≤ (binElemCoeffs18 b rMax).getD r 0 ∧
    elemSymm g S r ≤ ((binElemCoeffs18 b rMax).getD r 0 : ℝ) / (S28 : ℝ) := by
  intro S g
  have hS_ge3 : ∀ p ∈ S, 3 ≤ p := fun p hp => by
    have hm := mem_oddPrimesInBin_iff.mp hp
    lia
  have hg_nn : ∀ p ∈ S, 0 ≤ g p := fun p hp => by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS_ge3 p hp
    unfold g; exact div_nonneg zero_le_one (by linarith)
  set nSmall := min b.smallPrimes.length rMax
  let smallStep (cs : List ℤ) (p : ℕ) : List ℤ :=
    match cs with
    | [] => []
    | c0 :: rest => c0 :: binElemCoeffs18.go p c0 rest
  have hfold_small : ∀ (ps : List ℕ) (A : Finset ℕ) (cs : List ℤ),
      ps.Nodup → (∀ p ∈ ps, p ∈ S ∧ p ∉ A) → (∀ q ∈ A, 0 ≤ g q) →
      cs.length = nSmall + 1 →
      (∀ k ≤ nSmall, 0 ≤ cs.getD k 0 ∧ elemSymm g A k ≤ (cs.getD k 0 : ℝ) / (S28 : ℝ)) →
      let out := ps.foldl smallStep cs
      out.length = nSmall + 1 ∧
      ∀ k ≤ nSmall, 0 ≤ out.getD k 0 ∧
        elemSymm g (A ∪ ps.toFinset) k ≤ (out.getD k 0 : ℝ) / (S28 : ℝ) := by
    intro ps
    induction ps with
    | nil =>
      intro A cs _ _ _ hlen hcs
      simpa using ⟨hlen, hcs⟩
    | cons p tl ih =>
      intro A cs hnd hmem hgA hlen hcs
      rcases List.nodup_cons.mp hnd with ⟨hp_not_tl, htl_nd⟩
      have hpS := (hmem p List.mem_cons_self).1
      have hpA := (hmem p List.mem_cons_self).2
      have hstep := smallStep_sound (g := g) (hS_ge3 p hpS) rfl cs A nSmall hpA hgA hlen hcs
      have hrec := ih (insert p A) (smallStep cs p) htl_nd
        (fun q hq => ⟨(hmem q (List.mem_cons_of_mem _ hq)).1, fun hq' => by
          rcases Finset.mem_insert.mp hq' with rfl | hqA
          · exact hp_not_tl hq
          · exact (hmem q (List.mem_cons_of_mem _ hq)).2 hqA⟩)
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqA
          · exact hg_nn _ hpS
          · exact hgA q hqA)
        hstep.1 hstep.2
      have hunion : insert p A ∪ tl.toFinset = A ∪ (p :: tl).toFinset := by
        ext q; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
      simpa [List.foldl_cons, hunion] using hrec
  have hinit_bd : ∀ k ≤ nSmall,
      0 ≤ (S28 :: List.replicate nSmall (0 : ℤ)).getD k 0 ∧
      elemSymm g ∅ k ≤ ((S28 :: List.replicate nSmall (0 : ℤ)).getD k 0 : ℝ) / (S28 : ℝ) := by
    intro k hk
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, elemSymm_zero, div_self S28_real_pos.ne']
      exact ⟨S28_pos.le, le_rfl⟩
    | succ k' =>
      simp only [List.getD_cons_succ]
      have hget : (List.replicate nSmall (0 : ℤ)).getD k' 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; lia)]; simp
      rw [hget]
      have hemp : Finset.powersetCard (k' + 1) (∅ : Finset ℕ) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      exact ⟨le_rfl, by simp [elemSymm, hemp]⟩
  have hsmall := hfold_small b.smallPrimes ∅ (S28 :: List.replicate nSmall 0)
    hb.hSmallNodup (fun p hp => ⟨hb.hSmallSub p hp, Finset.notMem_empty p⟩)
    (fun _ h => absurd h (Finset.notMem_empty _)) (by simp) hinit_bd
  simp only [Finset.empty_union] at hsmall
  have hsmall_len : (b.smallPrimes.foldl smallStep (S28 :: List.replicate nSmall 0)).length = nSmall + 1 := hsmall.1
  have hsmall_le : ∀ k ≤ rMax, 0 ≤ (b.smallPrimes.foldl smallStep (S28 :: List.replicate nSmall 0)).getD k 0 ∧
      elemSymm g b.smallPrimes.toFinset k ≤ ((b.smallPrimes.foldl smallStep (S28 :: List.replicate nSmall 0)).getD k 0 : ℝ) / (S28 : ℝ) := by
    intro k hk
    by_cases hkn : k ≤ nSmall
    · exact hsmall.2 k hkn
    · have hgt : (b.smallPrimes.foldl smallStep (S28 :: List.replicate nSmall 0)).length ≤ k := by rw [hsmall_len]; lia
      rw [List.getD_eq_default _ _ hgt]
      have hcard_lt : b.smallPrimes.toFinset.card < k := by
        have hle := List.toFinset_card_le b.smallPrimes
        dsimp [nSmall] at hkn; lia
      rw [elemSymm_eq_zero_of_card_lt g hcard_lt]; simp
  unfold binElemCoeffs18
  dsimp only
  by_cases hrm0 : b.restMassHi ≤ 0
  · have hrmb : bleInt b.restMassHi 0 = true := by rw [bleInt_eq]; exact decide_eq_true hrm0
    simp only [hrmb, ↓reduceIte]
    have hrest_empty : S \ b.smallPrimes.toFinset = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
      have hgp_pos : 0 < g p := by
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS_ge3 p hpS
        unfold g; exact div_pos one_pos (by linarith)
      have hsum_ge : g p ≤ ∑ q ∈ S \ b.smallPrimes.toFinset, g q :=
        Finset.single_le_sum (fun q hq => hg_nn q (Finset.mem_sdiff.mp hq).1) hp
      have hle0 : (b.restMassHi : ℝ) / (S28 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hrm0) S28_real_pos.le
      linarith [hb.hRestMass]
    have hSeq : S = b.smallPrimes.toFinset := by
      ext p; constructor
      · intro hp
        by_contra hnot
        have : p ∈ S \ b.smallPrimes.toFinset := Finset.mem_sdiff.mpr ⟨hp, hnot⟩
        rw [hrest_empty] at this; exact Finset.notMem_empty p this
      · intro hp; exact hb.hSmallSub p (List.mem_toFinset.mp hp)
    rw [hSeq]
    exact hsmall_le r hr
  · have hrm_pos : 0 < b.restMassHi := not_le.mp hrm0
    have hrmb : bleInt b.restMassHi 0 = false := by rw [bleInt_eq]; exact decide_eq_false hrm0
    simp only [hrmb, Bool.false_eq_true, ↓reduceIte]
    -- Step 2: `buildRest` bounds `elemSymm g (S \ small) t` for all `t ≤ rMax`!
    set Rset : Finset ℕ := S \ b.smallPrimes.toFinset
    have hR_nn : ∀ p ∈ Rset, 0 ≤ g p := fun p hp => hg_nn p (Finset.mem_sdiff.mp hp).1
    have hbuild : ∀ (rem k : ℕ) (cur : ℤ) (acc : List ℤ),
        k ≥ 1 → acc.length = k → acc.head? = some cur →
        0 ≤ cur →
        ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ (cur : ℝ) / (S28 : ℝ) →
        (∀ t < k, 0 ≤ acc.reverse.getD t 0 ∧
          ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ t / (t.factorial : ℝ) ≤ (acc.reverse.getD t 0 : ℝ) / (S28 : ℝ)) →
        let out := binElemCoeffs18.buildRest b rem k cur acc
        out.length = k + rem ∧
        ∀ t < k + rem, 0 ≤ out.getD t 0 ∧
          ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ t / (t.factorial : ℝ) ≤ (out.getD t 0 : ℝ) / (S28 : ℝ) := by
      intro rem
      induction rem with
      | zero =>
        intro k cur acc _ hlen _ _ _ hacc
        simpa [binElemCoeffs18.buildRest, hlen] using hacc
      | succ rem' ih =>
        intro k cur acc hk1 hlen hhd hcur0 hcur_bd hacc
        unfold binElemCoeffs18.buildRest
        set nxt : ℤ := ceilDiv (cur * b.restMassHi) ((k : ℤ) * S28)
        have hden_pos : (0 : ℤ) < (k : ℤ) * S28 := mul_pos (Int.natCast_pos.mpr (by lia)) S28_pos
        have hnxt0 : 0 ≤ nxt := by
          have h1 := self_le_ceilDiv_mul (cur * b.restMassHi) hden_pos
          have h2 : 0 ≤ cur * b.restMassHi := mul_nonneg hcur0 hrm_pos.le
          nlinarith
        have hnxt_bd : ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ k / (k.factorial : ℝ) ≤ (nxt : ℝ) / (S28 : ℝ) := by
          have hcd : (cur : ℝ) * (b.restMassHi : ℝ) ≤ (nxt : ℝ) * ((k : ℝ) * (S28 : ℝ)) := by
            have := (Int.cast_le (R := ℝ)).mpr (self_le_ceilDiv_mul (cur * b.restMassHi) hden_pos)
            push_cast at this; linarith
          have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
          have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
            cases k with
            | zero => lia
            | succ k' => simp [Nat.factorial_succ]
          have hpow : ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ k =
              ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ (k - 1) * ((b.restMassHi : ℝ) / (S28 : ℝ)) := by
            cases k with
            | zero => lia
            | succ k' => simp [pow_succ]
          rw [hpow, hfac]
          have hrm_nn : 0 ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := div_nonneg (by exact_mod_cast hrm_pos.le) S28_real_pos.le
          calc (((b.restMassHi : ℝ) / (S28 : ℝ)) ^ (k - 1) * ((b.restMassHi : ℝ) / (S28 : ℝ))) /
                ((k : ℝ) * ((k - 1).factorial : ℝ))
              = (((b.restMassHi : ℝ) / (S28 : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
                  (((b.restMassHi : ℝ) / (S28 : ℝ)) / (k : ℝ)) := by ring
            _ ≤ ((cur : ℝ) / (S28 : ℝ)) * (((b.restMassHi : ℝ) / (S28 : ℝ)) / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hcur_bd (div_nonneg hrm_nn hkR.le)
            _ = ((cur : ℝ) * (b.restMassHi : ℝ)) / ((k : ℝ) * (S28 : ℝ) * (S28 : ℝ)) := by ring
            _ ≤ ((nxt : ℝ) * ((k : ℝ) * (S28 : ℝ))) / ((k : ℝ) * (S28 : ℝ) * (S28 : ℝ)) :=
                div_le_div_of_nonneg_right hcd (mul_nonneg (mul_nonneg hkR.le S28_real_pos.le) S28_real_pos.le)
            _ = (nxt : ℝ) / (S28 : ℝ) := by field_simp [hkR.ne', S28_real_pos.ne']
        have hacc' : ∀ t < k + 1, 0 ≤ (nxt :: acc).reverse.getD t 0 ∧
            ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ t / (t.factorial : ℝ) ≤
              ((nxt :: acc).reverse.getD t 0 : ℝ) / (S28 : ℝ) := by
          intro t ht
          rw [List.reverse_cons]
          by_cases htk : t < k
          · have hlt_rev : t < acc.reverse.length := by simp [hlen]; exact htk
            rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hlt_rev,
              ← List.getD_eq_getElem _ _ hlt_rev]
            exact hacc t htk
          · have ht_eq : t = k := by lia
            rcases ht_eq with rfl
            have hrev_len : acc.reverse.length = t := by simp [hlen]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hrev_len), hrev_len, Nat.sub_self]
            exact ⟨hnxt0, hnxt_bd⟩
        have hrec := ih (k + 1) nxt (nxt :: acc) (by lia) (by simp [hlen]) rfl hnxt0
          (by simpa using hnxt_bd) hacc'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
    have hrest := hbuild rMax 1 S28 [S28] le_rfl rfl rfl S28_pos.le
      (by simp [div_self S28_real_pos.ne']) (fun t ht => by
        have ht0 : t = 0 := by lia
        subst ht0; simp [S28_pos.le, div_self S28_real_pos.ne'])
    set restCoeffs := binElemCoeffs18.buildRest b rMax 1 S28 [S28]
    have hrest_elem : ∀ t ≤ rMax, 0 ≤ restCoeffs.getD t 0 ∧
        elemSymm g Rset t ≤ (restCoeffs.getD t 0 : ℝ) / (S28 : ℝ) := by
      intro t ht
      obtain ⟨hnn, hbd⟩ := hrest.2 t (by lia)
      refine ⟨hnn, le_trans ?_ hbd⟩
      have hmac := factorial_mul_elemSymm_le_sum_pow hR_nn t
      have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
      have hsum_nn : 0 ≤ ∑ p ∈ Rset, g p := Finset.sum_nonneg hR_nn
      have hpow_le : (∑ p ∈ Rset, g p) ^ t ≤ ((b.restMassHi : ℝ) / (S28 : ℝ)) ^ t :=
        pow_le_pow_left₀ hsum_nn hb.hRestMass t
      rw [le_div_iff₀ hfac_pos, mul_comm]
      exact hmac.trans hpow_le
    by_cases hempty : b.smallPrimes.isEmpty = true
    · simp only [hempty, ↓reduceIte]
      have hsp_nil : b.smallPrimes = [] := List.isEmpty_iff.mp hempty
      have hR_eq : Rset = S := by simp [Rset, hsp_nil]
      rw [← hR_eq]
      exact hrest_elem r hr
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      -- Step 3: `conv` computes exact convolution `∑_{k=0}^r small[k] * rest[r - k]`!
      generalize hsc_def : b.smallPrimes.foldl smallStep (S28 :: List.replicate nSmall 0) = smallCoeffs at hsmall_len hsmall_le ⊢
      have hsumK : ∀ (t : ℕ) (ht : t ≤ rMax) (k : ℕ) (ss : List ℤ) (s : ℤ),
          ss = smallCoeffs.drop k →
          0 ≤ s →
          (∑ i ∈ Finset.range k, elemSymm g b.smallPrimes.toFinset i * elemSymm g Rset (t - i)) ≤
            (s : ℝ) / (S28 : ℝ) →
          let v := binElemCoeffs18.conv.sumK restCoeffs t k ss s
          0 ≤ v ∧
          (∑ i ∈ Finset.range (t + 1), elemSymm g b.smallPrimes.toFinset i * elemSymm g Rset (t - i)) ≤
            (v : ℝ) / (S28 : ℝ) := by
        intro t ht k ss
        induction ss generalizing k with
        | nil =>
          intro s hss hs0 hsbd
          unfold binElemCoeffs18.conv.sumK
          refine ⟨hs0, le_trans ?_ hsbd⟩
          have hlen_le : smallCoeffs.length ≤ k := by
            have := congrArg List.length hss
            simp only [List.length_nil, List.length_drop] at this
            lia
          by_cases hkt : t + 1 ≤ k
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkt)
              (fun i _ _ => mul_nonneg (elemSymm_nonneg (fun p hp => hg_nn p (hb.hSmallSub p (List.mem_toFinset.mp hp))) i)
                (elemSymm_nonneg hR_nn _))
          · have hsub : Finset.range k ⊆ Finset.range (t + 1) := Finset.range_mono (by lia)
            have heq : ∑ i ∈ Finset.range (t + 1), elemSymm g b.smallPrimes.toFinset i * elemSymm g Rset (t - i) =
                ∑ i ∈ Finset.range k, elemSymm g b.smallPrimes.toFinset i * elemSymm g Rset (t - i) := by
              symm
              refine Finset.sum_subset hsub fun i hi hnot => ?_
              have hi_ge : k ≤ i := by simp only [Finset.mem_range, not_lt] at hnot; exact hnot
              have hi_le : i ≤ rMax := by simp only [Finset.mem_range] at hi; lia
              have hcard_lt : b.smallPrimes.toFinset.card < i := by
                have hle := List.toFinset_card_le b.smallPrimes
                have : nSmall < i := by lia
                dsimp [nSmall] at this; lia
              rw [elemSymm_eq_zero_of_card_lt g hcard_lt, zero_mul]
            rw [heq]
        | cons sk tl ih =>
          intro s hss hs0 hsbd
          unfold binElemCoeffs18.conv.sumK
          by_cases hgt : k > t
          · simp only [hgt, ↓reduceIte]
            refine ⟨hs0, le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by lia))
              (fun i _ _ => mul_nonneg (elemSymm_nonneg (fun p hp => hg_nn p (hb.hSmallSub p (List.mem_toFinset.mp hp))) i)
                (elemSymm_nonneg hR_nn _))) hsbd⟩
          · simp only [hgt, ↓reduceIte]
            have hk_lt : k < smallCoeffs.length := by
              have := congrArg List.length hss
              simp only [List.length_cons, List.length_drop] at this; lia
            have hsk_eq : sk = smallCoeffs.getD k 0 := by
              have h1 : (smallCoeffs.drop k)[0]? = some sk := by rw [← hss]; rfl
              rw [List.getElem?_drop, Nat.add_zero] at h1
              rw [List.getD_eq_getElem?_getD, h1]; rfl
            have htl_eq : tl = smallCoeffs.drop (k + 1) := by
              have h1 := congrArg List.tail hss
              simpa [List.tail_drop] using h1
            have hk_le_t : k ≤ t := Nat.le_of_not_lt hgt
            have hsk_bd := hsmall_le k (hk_le_t.trans ht)
            rw [← hsk_eq] at hsk_bd
            have hrk_bd := hrest_elem (t - k) ((Nat.sub_le t k).trans ht)
            set rk := restCoeffs.getD (t - k) 0
            have hcd_nn : 0 ≤ ceilDiv (sk * rk) S28 := by
              have h1 := self_le_ceilDiv_mul (sk * rk) S28_pos
              have h2 : 0 ≤ sk * rk := mul_nonneg hsk_bd.1 hrk_bd.1
              nlinarith [S28_pos]
            have hterm_bd : elemSymm g b.smallPrimes.toFinset k * elemSymm g Rset (t - k) ≤
                (ceilDiv (sk * rk) S28 : ℝ) / (S28 : ℝ) := by
              have hprod_le : elemSymm g b.smallPrimes.toFinset k * elemSymm g Rset (t - k) ≤
                  ((sk : ℝ) / (S28 : ℝ)) * ((rk : ℝ) / (S28 : ℝ)) :=
                mul_le_mul hsk_bd.2 hrk_bd.2 (elemSymm_nonneg hR_nn _)
                  (div_nonneg (by exact_mod_cast hsk_bd.1) S28_real_pos.le)
              have hcd : (sk : ℝ) * (rk : ℝ) ≤ (ceilDiv (sk * rk) S28 : ℝ) * (S28 : ℝ) := by
                exact_mod_cast self_le_ceilDiv_mul (sk * rk) S28_pos
              have h2 : ((sk : ℝ) / (S28 : ℝ)) * ((rk : ℝ) / (S28 : ℝ)) ≤
                  (ceilDiv (sk * rk) S28 : ℝ) / (S28 : ℝ) := by
                rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos S28_real_pos S28_real_pos) S28_real_pos]
                have hm := mul_le_mul_of_nonneg_right hcd S28_real_pos.le
                linarith
              exact hprod_le.trans h2
            refine ih (k + 1) (s + ceilDiv (sk * rk) S28) htl_eq (add_nonneg hs0 hcd_nn) ?_
            rw [Finset.sum_range_succ, Int.cast_add, add_div]
            linarith [hsbd, hterm_bd]
      have hconv : ∀ (rem : ℕ) (acc : List ℤ),
          rem ≤ rMax → acc.length = rMax - rem →
          (∀ u < rMax - rem, 0 ≤ acc.reverse.getD u 0 ∧
            elemSymm g S (u + 1) ≤ (acc.reverse.getD u 0 : ℝ) / (S28 : ℝ)) →
          let out := binElemCoeffs18.conv rMax smallCoeffs restCoeffs rem acc
          out.length = rMax ∧
          ∀ u < rMax, 0 ≤ out.getD u 0 ∧ elemSymm g S (u + 1) ≤ (out.getD u 0 : ℝ) / (S28 : ℝ) := by
        intro rem
        induction rem with
        | zero =>
          intro acc _ hlen hacc
          simpa [binElemCoeffs18.conv, hlen] using hacc
        | succ rem' ih =>
          intro acc hrem hlen hacc
          unfold binElemCoeffs18.conv
          set t := rMax - rem'
          have ht_le : t ≤ rMax := Nat.sub_le rMax rem'
          have ht_eq : t = (rMax - (rem' + 1)) + 1 := by lia
          have hsk := hsumK t ht_le 0 smallCoeffs 0 rfl le_rfl (by simp)
          have hdisj : Disjoint b.smallPrimes.toFinset Rset := Finset.disjoint_sdiff
          have hunion : b.smallPrimes.toFinset ∪ Rset = S :=
            Finset.union_sdiff_of_subset (fun p hp => hb.hSmallSub p (List.mem_toFinset.mp hp))
          have helem_t : elemSymm g S t =
              ∑ i ∈ Finset.range (t + 1), elemSymm g b.smallPrimes.toFinset i * elemSymm g Rset (t - i) := by
            rw [← hunion, elemSymm_union_disjoint g hdisj t]
          set v := binElemCoeffs18.conv.sumK restCoeffs t 0 smallCoeffs 0
          refine ih (v :: acc) (by lia) (by simp [hlen]; lia) (fun u hu => ?_)
          rw [List.reverse_cons]
          by_cases hu' : u < rMax - (rem' + 1)
          · have hlt_rev : u < acc.reverse.length := by simp [hlen]; exact hu'
            rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hlt_rev,
              ← List.getD_eq_getElem _ _ hlt_rev]
            exact hacc u hu'
          · have hu_eq : u = rMax - (rem' + 1) := by lia
            subst hu_eq
            have hrev_len : acc.reverse.length = rMax - (rem' + 1) := by simp [hlen]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hrev_len),
              hrev_len, Nat.sub_self, ← ht_eq, helem_t]
            exact hsk
      have hc := hconv rMax [] le_rfl (by simp) (fun _ hu => by simp at hu)
      cases r with
      | zero =>
        simp only [List.getD_cons_zero, elemSymm_zero, div_self S28_real_pos.ne']
        exact ⟨S28_pos.le, le_rfl⟩
      | succ r' =>
        simp only [List.getD_cons_succ]
        have hres := hc.2 r' (by lia)
        rwa [← hsc_def] at hres

private theorem choose_mul_factorial_le_pow (n r : ℕ) :
    (Nat.choose n r : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
  have hnat : Nat.choose n r * r.factorial ≤ n ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n r
  exact_mod_cast hnat

/-- Soundness of `binCountCoeffs18`: for every `1 ≤ r ≤ rMax`, `(binCountCoeffs18 b rMax).getD (r - 1) 0`
    upper-bounds `Nat.choose (oddPrimesInBin j).card r` as a `SciHi18`! -/
theorem binCountCoeffs18_sound {stepInv j rMax : ℕ} {b : PrimeBin18}
    (hb : PrimeBin18Valid stepInv j b) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ rMax) :
    SciHi18.MemUpper ((Nat.choose (oddPrimesInBin (binLo stepInv j) (binHi stepInv j)).card r : ℕ) : ℝ)
      ((binCountCoeffs18 b rMax).getD (r - 1) SciHi18.zero) := by
  set S := oddPrimesInBin (binLo stepInv j) (binHi stepInv j)
  set Rset := S \ b.smallPrimes.toFinset
  have hS_card : S.card = b.smallPrimes.length + Rset.card := by
    have hsub : b.smallPrimes.toFinset ⊆ S := fun p hp => hb.hSmallSub p (List.mem_toFinset.mp hp)
    have hdisj : Disjoint b.smallPrimes.toFinset Rset := Finset.disjoint_sdiff
    have hu : b.smallPrimes.toFinset ∪ Rset = S := Finset.union_sdiff_of_subset hsub
    rw [← hu, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hb.hSmallNodup]
  unfold binCountCoeffs18
  dsimp only
  by_cases hexp0 : b.restCountHi.exp10 ≤ 0
  · have hexpb : bleInt b.restCountHi.exp10 0 = true := by rw [bleInt_eq]; exact decide_eq_true hexp0
    simp only [hexpb, ↓reduceIte]
    set restNat : ℕ :=
      if b.restCountHi.mant == 0 then 0
      else (ceilDiv b.restCountHi.mant (pow10Int (-b.restCountHi.exp10).toNat)).toNat
    have hR_le : Rset.card ≤ restNat := by
      rcases hb.hRestCount with ⟨hm0, hrc⟩
      unfold SciHi18.val at hrc
      by_cases hm_eq0 : b.restCountHi.mant = 0
      · have hzero : (Rset.card : ℝ) ≤ 0 := by
          have : (b.restCountHi.mant : ℝ) * (10 : ℝ) ^ b.restCountHi.exp10 = 0 := by simp [hm_eq0]
          linarith
        have hcard0 : Rset.card = 0 := by exact_mod_cast le_antisymm hzero (Nat.cast_nonneg _)
        simp [restNat, hm_eq0, hcard0]
      · have hm_pos : 0 < b.restCountHi.mant := lt_of_le_of_ne hm0 (Ne.symm hm_eq0)
        simp only [restNat, beq_false_of_ne hm_eq0, Bool.false_eq_true, ↓reduceIte]
        set negE : ℕ := (-b.restCountHi.exp10).toNat
        have hnegE : (negE : ℤ) = -b.restCountHi.exp10 := Int.toNat_of_nonneg (by lia)
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hpow_eq : (10 : ℝ) ^ b.restCountHi.exp10 = ((10 : ℝ) ^ negE)⁻¹ := by
          rw [show b.restCountHi.exp10 = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
        rw [hpow_eq, ← div_eq_mul_inv] at hrc
        have hcd_pos : 0 ≤ ceilDiv b.restCountHi.mant (pow10Int negE) := by
          have h1 := self_le_ceilDiv_mul b.restCountHi.mant (pow10Int_pos negE)
          nlinarith [pow10Int_pos negE]
        have hcd_R : (b.restCountHi.mant : ℝ) / ((10 : ℝ) ^ negE) ≤
            (ceilDiv b.restCountHi.mant (pow10Int negE) : ℝ) := by
          rw [div_le_iff₀ (pow_pos h10 negE)]
          have := (Int.cast_le (R := ℝ)).mpr (self_le_ceilDiv_mul b.restCountHi.mant (pow10Int_pos negE))
          simpa [pow10Int_real] using this
        have hleR : (Rset.card : ℝ) ≤ ((ceilDiv b.restCountHi.mant (pow10Int negE)).toNat : ℝ) := by
          rw [show ((ceilDiv b.restCountHi.mant (pow10Int negE)).toNat : ℝ) =
            (ceilDiv b.restCountHi.mant (pow10Int negE) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg hcd_pos]
          exact hrc.trans hcd_R
        exact_mod_cast hleR
    set n := b.smallPrimes.length + restNat
    have hSn : S.card ≤ n := by rw [hS_card]; lia
    set lim := min n rMax
    have hgo : ∀ (rem k : ℕ) (prev : SciHi18) (acc : List SciHi18),
        1 ≤ k → k + rem = lim + 1 → acc.length = k - 1 →
        SciHi18.MemUpper ((Nat.choose n (k - 1) : ℕ) : ℝ) prev →
        (∀ t < k - 1, SciHi18.MemUpper ((Nat.choose n (t + 1) : ℕ) : ℝ) (acc.reverse.getD t SciHi18.zero)) →
        let out := binCountCoeffs18.go n rem k prev acc
        out.length = lim ∧
        ∀ t < lim, SciHi18.MemUpper ((Nat.choose n (t + 1) : ℕ) : ℝ) (out.getD t SciHi18.zero) := by
      intro rem
      induction rem with
      | zero =>
        intro k prev acc hk1 hkr hlen _ hacc
        have hk_eq : k - 1 = lim := by lia
        simpa [binCountCoeffs18.go, hlen, hk_eq] using hacc
      | succ rem' ih =>
        intro k prev acc hk1 hkr hlen hprev hacc
        unfold binCountCoeffs18.go
        have hk_le_n : k ≤ n := by dsimp [lim] at hkr; lia
        have hmul := SciHi18.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) hprev (SciHi18.ofNat_mem (n + 1 - k))
        have hdiv := SciHi18.divNatCeil_mem (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by lia : 0 < k) hmul
        have hch_eq : ((Nat.choose n (k - 1) : ℕ) : ℝ) * ((n + 1 - k : ℕ) : ℝ) / (k : ℝ) =
            ((Nat.choose n k : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
          rw [div_eq_iff hk_pos.ne']
          have hnat : Nat.choose n (k - 1) * (n + 1 - k) = Nat.choose n k * k := by
            have h1 := Nat.choose_succ_right_eq n (k - 1)
            have hksub : k - 1 + 1 = k := by lia
            have hnsub : n - (k - 1) = n + 1 - k := by lia
            rw [hksub, hnsub] at h1
            exact h1.symm
          exact_mod_cast hnat
        rw [hch_eq] at hdiv
        set chNext := SciHi18.divNatCeil (SciHi18.mul prev (SciHi18.ofNat (n + 1 - k))) k
        refine ih (k + 1) chNext (chNext :: acc) (by lia) (by lia) (by simp [hlen]; lia) (by simpa using hdiv) ?_
        intro t ht
        rw [List.reverse_cons]
        by_cases htk : t < k - 1
        · have hlt_rev : t < acc.reverse.length := by simp [hlen]; exact htk
          rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hlt_rev,
            ← List.getD_eq_getElem _ _ hlt_rev]
          exact hacc t htk
        · have ht_eq : t = k - 1 := by lia
          subst ht_eq
          have hrev_len : acc.reverse.length = k - 1 := by simp [hlen]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hrev_len),
            hrev_len, Nat.sub_self, show k - 1 + 1 = k by lia]
          exact hdiv
    have hout := hgo lim 1 SciHi18.one [] le_rfl (by lia) rfl (by simpa using SciHi18.one_mem) (fun _ ht => by simp at ht)
    by_cases hr_le : r ≤ lim
    · obtain ⟨hm, hv⟩ := hout.2 (r - 1) (by lia)
      rw [show r - 1 + 1 = r by lia] at hv
      have hmono : ((Nat.choose S.card r : ℕ) : ℝ) ≤ ((Nat.choose n r : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose r hSn
      exact ⟨hm, hmono.trans hv⟩
    · have hgt : (binCountCoeffs18.go n lim 1 SciHi18.one []).length ≤ r - 1 := by rw [hout.1]; lia
      rw [List.getD_eq_default _ _ hgt]
      have hn_lt : S.card < r := by dsimp [lim] at hr_le; lia
      rw [Nat.choose_eq_zero_of_lt hn_lt]; simpa using SciHi18.zero_mem le_rfl
  · have hexpb : bleInt b.restCountHi.exp10 0 = false := by rw [bleInt_eq]; exact decide_eq_false hexp0
    simp only [hexpb, Bool.false_eq_true, ↓reduceIte]
    set nSci := SciHi18.add (SciHi18.ofNat b.smallPrimes.length) b.restCountHi
    have hnSci_mem : SciHi18.MemUpper (S.card : ℝ) nSci := by
      have hsum := SciHi18.add_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (SciHi18.ofNat_mem b.smallPrimes.length) hb.hRestCount
      rw [hS_card]; push_cast; exact hsum
    have hgoSci : ∀ (rem k : ℕ) (prev : SciHi18) (acc : List SciHi18),
        1 ≤ k → k + rem = rMax + 1 → acc.length = k - 1 →
        SciHi18.MemUpper ((S.card : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) prev →
        (∀ t < k - 1, SciHi18.MemUpper ((S.card : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ))
          (acc.reverse.getD t SciHi18.zero)) →
        let out := binCountCoeffs18.goSci nSci rem k prev acc
        out.length = rMax ∧
        ∀ t < rMax, SciHi18.MemUpper ((S.card : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ))
          (out.getD t SciHi18.zero) := by
      intro rem
      induction rem with
      | zero =>
        intro k prev acc hk1 hkr hlen _ hacc
        have hk_eq : k - 1 = rMax := by lia
        simpa [binCountCoeffs18.goSci, hlen, hk_eq] using hacc
      | succ rem' ih =>
        intro k prev acc hk1 hkr hlen hprev hacc
        unfold binCountCoeffs18.goSci
        have hmul := SciHi18.mul_mem (by positivity) (Nat.cast_nonneg _) hprev hnSci_mem
        have hdiv := SciHi18.divNatCeil_mem (by positivity) (by lia : 0 < k) hmul
        have hpow_eq : ((S.card : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (S.card : ℝ) / (k : ℝ) =
            (S.card : ℝ) ^ k / (k.factorial : ℝ) := by
          cases k with
          | zero => lia
          | succ k' =>
            simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
            ring
        rw [hpow_eq] at hdiv
        set ch := SciHi18.divNatCeil (SciHi18.mul prev nSci) k
        refine ih (k + 1) ch (ch :: acc) (by lia) (by lia) (by simp [hlen]; lia) (by simpa using hdiv) ?_
        intro t ht
        rw [List.reverse_cons]
        by_cases htk : t < k - 1
        · have hlt_rev : t < acc.reverse.length := by simp [hlen]; exact htk
          rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hlt_rev,
            ← List.getD_eq_getElem _ _ hlt_rev]
          exact hacc t htk
        · have ht_eq : t = k - 1 := by lia
          subst ht_eq
          have hrev_len : acc.reverse.length = k - 1 := by simp [hlen]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hrev_len),
            hrev_len, Nat.sub_self, show k - 1 + 1 = k by lia]
          exact hdiv
    have hout := hgoSci rMax 1 SciHi18.one [] le_rfl (by lia) rfl (by simpa using SciHi18.one_mem) (fun _ ht => by simp at ht)
    obtain ⟨hm, hv⟩ := hout.2 (r - 1) (by lia)
    rw [show r - 1 + 1 = r by lia] at hv
    have hch_le : ((Nat.choose S.card r : ℕ) : ℝ) ≤ (S.card : ℝ) ^ r / (r.factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
      exact choose_mul_factorial_le_pow S.card r
    exact ⟨hm, hch_le.trans hv⟩

private theorem binCountCoeffs18_length_le (b : PrimeBin18) (rMax : ℕ) :
    (binCountCoeffs18 b rMax).length ≤ rMax := by
  have hgoL : ∀ (n rem r : ℕ) (prev : SciHi18) (acc : List SciHi18),
      (binCountCoeffs18.go n rem r prev acc).length = rem + acc.length := by
    intro n rem; induction rem with
    | zero => intro _ _ acc; simp [binCountCoeffs18.go]
    | succ m ihm => intro r prev acc; unfold binCountCoeffs18.go; rw [ihm]; simp; lia
  have hgoSciL : ∀ (nSci : SciHi18) (rem r : ℕ) (prev : SciHi18) (acc : List SciHi18),
      (binCountCoeffs18.goSci nSci rem r prev acc).length = rem + acc.length := by
    intro nSci rem; induction rem with
    | zero => intro _ _ acc; simp [binCountCoeffs18.goSci]
    | succ m ihm => intro r prev acc; unfold binCountCoeffs18.goSci; rw [ihm]; simp; lia
  unfold binCountCoeffs18; dsimp only
  by_cases h : bleInt b.restCountHi.exp10 0 = true
  · simp only [h, ↓reduceIte]
    rw [hgoL]; simp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hgoSciL]; simp

/-! ## Section 3: Uniform-Cost Block Recurrences & DP Soundness (`runGapDp18`, `runCountDp18`, `runFoldedDp18`) -/

private lemma minCapOrd_0_eq (r cost : ℕ) :
    minCapOrd 0 r cost = (2 * ((r - 1) / 2) + 3) * cost + 1 := by
  simp [minCapOrd]

private lemma minCapOrd_1_one (cost : ℕ) : minCapOrd 1 1 cost = cost := by
  simp [minCapOrd]

private lemma minCapOrd_1_ge2 {r : ℕ} (hr : 2 ≤ r) (cost : ℕ) :
    minCapOrd 1 r cost = (2 * ((r - 2) / 2) + 4) * cost + 1 := by
  have hne : (r == 1) = false := beq_false_of_ne (by lia)
  simp [minCapOrd, hne]

private lemma minCapOrd_ge_mul (side r cost : ℕ) (hr : 1 ≤ r) :
    r * cost ≤ minCapOrd side r cost := by
  cases side with
  | zero =>
    rw [minCapOrd_0_eq]
    have : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
    have := Nat.mul_le_mul_right cost this
    lia
  | succ s =>
    by_cases hr1 : r = 1
    · subst hr1; simp [minCapOrd]
    · have hr2 : 2 ≤ r := by lia
      have hne : (r == 1) = false := beq_false_of_ne hr1
      simp only [minCapOrd, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, beq_iff_eq,
        ↓reduceIte, hne, Bool.false_eq_true]
      have : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
      have := Nat.mul_le_mul_right cost this
      lia

private lemma minCapOrd_step_0 {r' cost k : ℕ} (hr' : 1 ≤ r') (hcost : 0 < cost) :
    (3 * cost < k ∧ minCapOrd 1 r' cost ≤ k - cost) ↔ minCapOrd 0 (r' + 1) cost ≤ k := by
  rw [minCapOrd_0_eq]
  by_cases h1 : r' = 1
  · subst h1; rw [minCapOrd_1_one]; lia
  · rw [minCapOrd_1_ge2 (by lia)]
    have hdiv : (r' - 2) / 2 + 1 = r' / 2 := by lia
    have hmul : (2 * ((r' - 2) / 2) + 4) * cost + cost = (2 * (r' / 2) + 3) * cost := by
      have : 2 * ((r' - 2) / 2) + 4 + 1 = 2 * (r' / 2) + 3 := by lia
      nlinarith
    have h3le : 3 * cost < (2 * (r' / 2) + 3) * cost + 1 := by
      have : 3 * cost ≤ (2 * (r' / 2) + 3) * cost := Nat.mul_le_mul_right cost (by lia)
      lia
    lia

private lemma minCapOrd_step_1 {r' cost k : ℕ} (hr' : 1 ≤ r') (hcost : 0 < cost) :
    (cost ≤ k ∧ minCapOrd 0 r' cost ≤ k - cost) ↔ minCapOrd 1 (r' + 1) cost ≤ k := by
  rw [minCapOrd_0_eq, minCapOrd_1_ge2 (by lia)]
  have hmul : (2 * ((r' - 1) / 2) + 3) * cost + cost = (2 * ((r' + 1 - 2) / 2) + 4) * cost := by
    have : 2 * ((r' - 1) / 2) + 3 + 1 = 2 * ((r' + 1 - 2) / 2) + 4 := by lia
    nlinarith
  lia

private lemma minCapOrd_stop_step_0 {r' cost k : ℕ} (hr' : 2 ≤ r') (heven : (r' - 1) % 2 = 1)
    (hcost : 0 < cost) (h3 : 3 * cost < k) (hlo : minCapOrd 1 (r' - 1) cost ≤ k - cost) :
    minCapOrd 0 r' cost ≤ k := by
  rw [minCapOrd_0_eq]
  by_cases h2 : r' = 2
  · subst h2; lia
  · rw [minCapOrd_1_ge2 (by lia)] at hlo
    have hle : 2 * ((r' - 1) / 2) + 3 ≤ 2 * ((r' - 1 - 2) / 2) + 4 + 1 := by lia
    have := Nat.mul_le_mul_right cost hle
    lia

private lemma minCapOrd_stop_step_1 {r' cost k : ℕ} (hr' : 1 ≤ r') (hodd : (r' - 1) % 2 = 0)
    (hcost : 0 < cost) (h1 : cost ≤ k)
    (hlo : (if r' = 1 then 0 else minCapOrd 0 (r' - 1) cost) ≤ k - cost) :
    minCapOrd 1 r' cost ≤ k := by
  by_cases h1r : r' = 1
  · subst h1r; rw [minCapOrd_1_one]; exact h1
  · simp only [h1r, ↓reduceIte, minCapOrd_0_eq] at hlo
    rw [minCapOrd_1_ge2 (by lia)]
    have hle : 2 * ((r' - 2) / 2) + 4 ≤ 2 * ((r' - 1 - 1) / 2) + 3 + 1 := by lia
    have := Nat.mul_le_mul_right cost hle
    lia

/-- Exact block-step numerator for `rosserExpectedGap` over a uniform-cost prime set `S`,
    summing over `r ∈ Icc 1 rMax` (matching `addGapBin18` with `rMax = cap / cost`). -/
noncomputable def blockGapNum (g : ℕ → ℝ) (cost rMax : ℕ) (S : Finset ℕ) (tp tm : ℕ → ℝ) :
    (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k =>
     tp k + ∑ r ∈ Finset.Icc 1 rMax,
       elemSymm g S r *
         ((if minCapOrd 0 r cost ≤ k then
             (if r % 2 = 1 then tm else tp) (k - r * cost)
           else 0) +
          (if (r - 1) % 2 = 0 ∧ (if r = 1 then 0 else minCapOrd 0 (r - 1) cost) ≤ k ∧
              k < (r + 2) * cost + 1 then 1 else 0)),
   fun k =>
     tm k + ∑ r ∈ Finset.Icc 1 rMax,
       elemSymm g S r *
         ((if minCapOrd 1 r cost ≤ k then
             (if r % 2 = 1 then tp else tm) (k - r * cost)
           else 0) +
          (if (r - 1) % 2 = 1 ∧ (if r = 1 then 0 else minCapOrd 1 (r - 1) cost) ≤ k ∧
              k < (r + 2) * cost + 1 then 1 else 0)))

/-- **Uniform-Cost Block Upper Bound for `rosserExpectedGap`**:
    for any nodup list `L` of primes all of cost `cost > 0`, and any `cap` with `2 * cost ≤ cap`
    (`rMax := cap / cost ≥ 2`), every `k ≤ cap` satisfies
    `rosserExpectedGap g (L ++ rest) k * ∏_{p ∈ S} (1 - g p) ≤ blockGapNum g cost rMax S tp0 tm0 k`! -/
theorem rosserExpectedGap_block_le {g : ℕ → ℝ} {cost cap : ℕ}
    (hcost : 0 < cost) (h2c : 2 * cost ≤ cap)
    (L rest : List (ℕ × ℕ))
    (hL_cost : ∀ q ∈ L, q.2 = cost)
    (hL_nd : (L.map Prod.fst).Nodup)
    (hLg : ∀ q ∈ L, 0 ≤ g q.1 ∧ g q.1 < 1)
    (hrest_nn : (∀ k, 0 ≤ (rosserExpectedGap g rest).1 k) ∧ (∀ k, 0 ≤ (rosserExpectedGap g rest).2 k)) :
    let S := (L.map Prod.fst).toFinset
    let P := ∏ p ∈ S, (1 - g p)
    let tp0 := (rosserExpectedGap g rest).1
    let tm0 := (rosserExpectedGap g rest).2
    let rMax := cap / cost
    (∀ k ≤ cap, (rosserExpectedGap g (L ++ rest)).1 k * P ≤ (blockGapNum g cost rMax S tp0 tm0).1 k) ∧
    (∀ k ≤ cap, (rosserExpectedGap g (L ++ rest)).2 k * P ≤ (blockGapNum g cost rMax S tp0 tm0).2 k) := by
  set tp0 := (rosserExpectedGap g rest).1
  set tm0 := (rosserExpectedGap g rest).2
  set rMax := cap / cost
  have hrMax2 : 2 ≤ rMax := (Nat.le_div_iff_mul_le hcost).mpr h2c
  induction L with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.toFinset_nil, Finset.prod_empty, mul_one]
    constructor <;> (
      intro k _
      simp only [blockGapNum]
      have h0 : ∀ F : ℕ → ℝ, ∑ r ∈ Finset.Icc 1 rMax, elemSymm g ∅ r * F r = 0 := fun F =>
        Finset.sum_eq_zero fun r hr => by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [elemSymm_eq_zero_of_card_lt g (by simp; lia), zero_mul]
      rw [h0, add_zero])
  | cons hd tl ih =>
    rcases hd with ⟨p, c⟩
    have hc : c = cost := hL_cost (p, c) List.mem_cons_self
    rcases hc.symm with rfl
    simp only [List.map_cons, List.nodup_cons] at hL_nd
    rcases hL_nd with ⟨hp_not_tl, htl_nd⟩
    have hp_not_S : p ∉ (tl.map Prod.fst).toFinset := by simpa using hp_not_tl
    have hpg := hLg (p, cost) List.mem_cons_self
    have h1mp_pos : 0 < 1 - g p := by linarith [hpg.2]
    have h1mp_le1 : 1 - g p ≤ 1 := by linarith [hpg.1]
    have htl_g : ∀ q ∈ tl, 0 ≤ g q.1 ∧ g q.1 < 1 := fun q hq => hLg q (List.mem_cons_of_mem _ hq)
    have hih := ih (fun q hq => hL_cost q (List.mem_cons_of_mem _ hq)) htl_nd htl_g
    set S := (tl.map Prod.fst).toFinset
    set P := ∏ q ∈ S, (1 - g q)
    have hP_pos : 0 < P := Finset.prod_pos fun q hq => by
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨x, hx, rfl⟩
      linarith [(htl_g x hx).2]
    have hP_le1 : P ≤ 1 := by
      have hprod_le : ∀ (s : Finset ℕ), (∀ q ∈ s, 0 ≤ 1 - g q ∧ 1 - g q ≤ 1) → ∏ q ∈ s, (1 - g q) ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ihs =>
          intro hq; rw [Finset.prod_insert ha]
          have haq := hq a (Finset.mem_insert_self a s)
          have hsq := fun i hi => hq i (Finset.mem_insert_of_mem hi)
          have hs1 := ihs hsq
          have hs0 : 0 ≤ ∏ i ∈ s, (1 - g i) := Finset.prod_nonneg fun i hi => (hsq i hi).1
          calc (1 - g a) * ∏ i ∈ s, (1 - g i) ≤ 1 * 1 := mul_le_mul haq.2 hs1 hs0 zero_le_one
            _ = 1 := one_mul 1
      refine hprod_le S fun q hq => ?_
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨x, hx, rfl⟩
      exact ⟨by linarith [(htl_g x hx).2], by linarith [(htl_g x hx).1]⟩
    have hS_ins : ((p, cost) :: tl |>.map Prod.fst).toFinset = insert p S := by simp [S]
    have hP_ins : ∏ q ∈ insert p S, (1 - g q) = (1 - g p) * P := Finset.prod_insert hp_not_S
    have hS_nn : ∀ q ∈ S, 0 ≤ g q := fun q hq => by
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨x, hx, rfl⟩
      exact (htl_g x hx).1
    have hsplit_sum : ∀ (F : ℕ → ℝ),
        (∑ r ∈ Finset.Icc 1 rMax, elemSymm g (insert p S) r * F r) =
        (∑ r ∈ Finset.Icc 1 rMax, elemSymm g S r * F r) +
        g p * F 1 +
        g p * (∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F (r' + 1)) := by
      intro F
      have hterm : ∀ r ∈ Finset.Icc 1 rMax,
          elemSymm g (insert p S) r * F r =
          elemSymm g S r * F r + g p * (elemSymm g S (r - 1) * F r) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by lia⟩
        rw [elemSymm_insert_succ g hp_not_S r']; simp only [Nat.add_sub_cancel]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      obtain ⟨M', hM'⟩ : ∃ M', rMax = M' + 1 := ⟨rMax - 1, by lia⟩
      rw [hM']
      have hIcc : Finset.Icc 1 (M' + 1) = insert 1 (Finset.Icc 2 (M' + 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      nth_rw 2 [hIcc]
      rw [Finset.sum_insert (by simp), Nat.sub_self, elemSymm_zero, one_mul]
      have hshift : ∑ r ∈ Finset.Icc 2 (M' + 1), elemSymm g S (r - 1) * F r =
          ∑ r' ∈ Finset.Icc 1 M', elemSymm g S r' * F (r' + 1) := by
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; lia
        · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
        · intro r' hr'; refine ⟨r' + 1, ?_, by lia⟩
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr' ⊢; lia
        · intro r hr; simp only [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by lia]
      rw [hshift]; simp only [Nat.add_sub_cancel]; ring
    dsimp only
    rw [hS_ins, hP_ins]
    constructor
    · -- Side 0 (upper gap)
      intro k hk
      simp only [List.cons_append, rosserExpectedGap]
      set U := (rosserExpectedGap g (tl ++ rest)).1
      set V := (rosserExpectedGap g (tl ++ rest)).2
      have hmul_div : ((if cost ≤ k ∧ 3 * cost < k then (U k + g p * V (k - cost)) / (1 - g p)
            else (U k + g p) / (1 - g p)) * ((1 - g p) * P)) =
          U k * P + if cost ≤ k ∧ 3 * cost < k then g p * (V (k - cost) * P) else g p * P := by
        split_ifs <;> field_simp [h1mp_pos.ne']
      rw [hmul_div]
      let F0 (r : ℕ) : ℝ :=
        (if minCapOrd 0 r cost ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * cost) else 0) +
        (if (r - 1) % 2 = 0 ∧ (if r = 1 then 0 else minCapOrd 0 (r - 1) cost) ≤ k ∧
            k < (r + 2) * cost + 1 then 1 else 0)
      have hF0_nn : ∀ r, 0 ≤ F0 r := fun r => by
        dsimp [F0]; apply add_nonneg
        · split_ifs <;> [exact hrest_nn.2 _; exact hrest_nn.1 _; exact le_rfl]
        · split_ifs <;> norm_num
      have hrhs : (blockGapNum g cost rMax (insert p S) tp0 tm0).1 k =
          (blockGapNum g cost rMax S tp0 tm0).1 k +
          g p * F0 1 +
          g p * (∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1)) := by
        change tp0 k + ∑ r ∈ Finset.Icc 1 rMax, elemSymm g (insert p S) r * F0 r = _
        rw [hsplit_sum F0]
        simp only [blockGapNum]; ring
      rw [hrhs]
      have hU := hih.1 k hk
      by_cases h3 : cost ≤ k ∧ 3 * cost < k
      · simp only [h3, and_self, ↓reduceIte]
        have hV := hih.2 (k - cost) (by lia)
        have hF01 : tm0 (k - cost) ≤ F0 1 := by
          dsimp [F0]
          have hmc : minCapOrd 0 1 cost ≤ k := by rw [minCapOrd_0_eq]; lia
          simp only [hmc, ↓reduceIte, one_mul]
          exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
        -- Show the `r' = rMax` term in `(blockGapNum ... S).2 (k - cost)` is `0`!
        have htop_zero :
            ((if minCapOrd 1 rMax cost ≤ k - cost then (if rMax % 2 = 1 then tp0 else tm0) (k - cost - rMax * cost) else 0) +
             (if (rMax - 1) % 2 = 1 ∧ (if rMax = 1 then 0 else minCapOrd 1 (rMax - 1) cost) ≤ k - cost ∧
                 k - cost < (rMax + 2) * cost + 1 then 1 else 0)) = 0 := by
          have h1 : ¬ minCapOrd 1 rMax cost ≤ k - cost := by
            intro hle
            have hm := minCapOrd_ge_mul 1 rMax cost (by lia)
            have hmul : (rMax + 1) * cost ≤ k := calc
              (rMax + 1) * cost = rMax * cost + cost := by ring
              _ ≤ k := by lia
            have hdiv : rMax + 1 ≤ cap / cost := (Nat.le_div_iff_mul_le hcost).mpr (hmul.trans hk)
            lia
          have h2 : ¬ ((rMax - 1) % 2 = 1 ∧ (if rMax = 1 then 0 else minCapOrd 1 (rMax - 1) cost) ≤ k - cost ∧
              k - cost < (rMax + 2) * cost + 1) := by
            rintro ⟨hodd, hlo, _⟩
            have hne1 : rMax ≠ 1 := by lia
            simp only [hne1, ↓reduceIte] at hlo
            by_cases h2r : rMax = 2
            · have hdiv : 3 ≤ cap / cost := (Nat.le_div_iff_mul_le hcost).mpr (by lia)
              lia
            · have hr4 : 4 ≤ rMax := by lia
              rw [minCapOrd_1_ge2 (by lia)] at hlo
              have heq : 2 * ((rMax - 1 - 2) / 2) + 4 = rMax := by lia
              have hmul : (rMax + 1) * cost ≤ k := by
                have hlo' : rMax * cost + 1 ≤ k - cost := by rw [heq] at hlo; exact hlo
                calc (rMax + 1) * cost = rMax * cost + cost := by ring
                  _ ≤ k := by lia
              have hdiv : rMax + 1 ≤ cap / cost := (Nat.le_div_iff_mul_le hcost).mpr (hmul.trans hk)
              lia
          simp only [h1, h2, ↓reduceIte, add_zero]
        have hIcc_split : Finset.Icc 1 rMax = insert rMax (Finset.Icc 1 (rMax - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        have hsum_le :
            (∑ r' ∈ Finset.Icc 1 rMax, elemSymm g S r' *
              ((if minCapOrd 1 r' cost ≤ k - cost then (if r' % 2 = 1 then tp0 else tm0) (k - cost - r' * cost) else 0) +
               (if (r' - 1) % 2 = 1 ∧ (if r' = 1 then 0 else minCapOrd 1 (r' - 1) cost) ≤ k - cost ∧
                   k - cost < (r' + 2) * cost + 1 then 1 else 0))) ≤
            ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1) := by
          rw [hIcc_split, Finset.sum_insert (by simp; lia), htop_zero, mul_zero, zero_add]
          refine Finset.sum_le_sum fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          refine mul_le_mul_of_nonneg_left ?_ (elemSymm_nonneg hS_nn r')
          dsimp [F0]
          apply add_le_add
          · have hiff := minCapOrd_step_0 hr'1 hcost (k := k)
            by_cases hm : minCapOrd 1 r' cost ≤ k - cost
            · have hm' : minCapOrd 0 (r' + 1) cost ≤ k := hiff.mp ⟨h3.2, hm⟩
              simp only [hm, hm', ↓reduceIte]
              have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
                rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
              rw [hsub]
              by_cases hp : r' % 2 = 1
              · have hp' : ¬ (r' + 1) % 2 = 1 := by lia
                simp [hp, hp']
              · have hp' : (r' + 1) % 2 = 1 := by lia
                simp [hp, hp']
            · simp only [hm, ↓reduceIte]
              split_ifs <;> [exact hrest_nn.2 _; exact hrest_nn.1 _; exact le_rfl]
          · by_cases hc1 : (r' - 1) % 2 = 1 ∧ (if r' = 1 then 0 else minCapOrd 1 (r' - 1) cost) ≤ k - cost ∧
                k - cost < (r' + 2) * cost + 1
            · have hc2 : r' % 2 = 0 ∧ (if r' + 1 = 1 then 0 else minCapOrd 0 r' cost) ≤ k ∧
                  k < (r' + 1 + 2) * cost + 1 := by
                have hr'2 : 2 ≤ r' := by lia
                refine ⟨by lia, ?_, by lia⟩
                have hne : r' + 1 ≠ 1 := by lia
                simp only [hne, ↓reduceIte]
                have hlo : minCapOrd 1 (r' - 1) cost ≤ k - cost := by
                  have hne1 : r' ≠ 1 := by lia
                  simpa [hne1] using hc1.2.1
                exact minCapOrd_stop_step_0 hr'2 hc1.1 hcost h3.2 hlo
              simp only [hc1, hc2]
              exact le_rfl
            · simp only [hc1, ↓reduceIte]
              split_ifs <;> norm_num
        have hV_bd : V (k - cost) * P ≤ F0 1 + ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1) := by
          have : (blockGapNum g cost rMax S tp0 tm0).2 (k - cost) ≤
              F0 1 + ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1) := by
            simp only [blockGapNum]; linarith [hF01, hsum_le]
          exact hV.trans this
        have hgpV := mul_le_mul_of_nonneg_left hV_bd hpg.1
        linarith
      · simp only [h3, ↓reduceIte]
        have hk3 : k < 3 * cost + 1 := by lia
        have hF01 : (1 : ℝ) ≤ F0 1 := by
          dsimp [F0]
          simp only [hk3, Nat.zero_le, and_self, ↓reduceIte]
          exact le_add_of_nonneg_left (by split_ifs <;> [exact hrest_nn.2 _; exact le_rfl])
        have hsum_nn : 0 ≤ ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1) :=
          Finset.sum_nonneg fun r' _ => mul_nonneg (elemSymm_nonneg hS_nn r') (hF0_nn _)
        have hgpP : g p * P ≤ g p * F0 1 :=
          mul_le_mul_of_nonneg_left (hP_le1.trans hF01) hpg.1
        have hgpS : 0 ≤ g p * (∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F0 (r' + 1)) :=
          mul_nonneg hpg.1 hsum_nn
        linarith
    · -- Side 1 (lower gap)
      intro k hk
      simp only [List.cons_append, rosserExpectedGap]
      set U := (rosserExpectedGap g (tl ++ rest)).1
      set V := (rosserExpectedGap g (tl ++ rest)).2
      let F1 (r : ℕ) : ℝ :=
        (if minCapOrd 1 r cost ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * cost) else 0) +
        (if (r - 1) % 2 = 1 ∧ (if r = 1 then 0 else minCapOrd 1 (r - 1) cost) ≤ k ∧
            k < (r + 2) * cost + 1 then 1 else 0)
      have hF1_nn : ∀ r, 0 ≤ F1 r := fun r => by
        dsimp [F1]; apply add_nonneg
        · split_ifs <;> [exact hrest_nn.1 _; exact hrest_nn.2 _; exact le_rfl]
        · split_ifs <;> norm_num
      have hrhs : (blockGapNum g cost rMax (insert p S) tp0 tm0).2 k =
          (blockGapNum g cost rMax S tp0 tm0).2 k +
          g p * F1 1 +
          g p * (∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1)) := by
        change tm0 k + ∑ r ∈ Finset.Icc 1 rMax, elemSymm g (insert p S) r * F1 r = _
        rw [hsplit_sum F1]
        simp only [blockGapNum]; ring
      rw [hrhs]
      have hV := hih.2 k hk
      by_cases hck : cost ≤ k
      · simp only [hck, ↓reduceIte]
        have hmul_div : ((V k + g p * U (k - cost)) / (1 - g p)) * ((1 - g p) * P) =
            V k * P + g p * (U (k - cost) * P) := by
          field_simp [h1mp_pos.ne']
        rw [hmul_div]
        have hU := hih.1 (k - cost) (by lia)
        have hF11 : tp0 (k - cost) ≤ F1 1 := by
          dsimp [F1]
          have hmc : minCapOrd 1 1 cost ≤ k := by rw [minCapOrd_1_one]; exact hck
          simp only [hmc, ↓reduceIte, one_mul]
          exact le_add_of_nonneg_right le_rfl
        -- Show the `r' = rMax` term in `(blockGapNum ... S).1 (k - cost)` is `0`!
        have htop_zero :
            ((if minCapOrd 0 rMax cost ≤ k - cost then (if rMax % 2 = 1 then tm0 else tp0) (k - cost - rMax * cost) else 0) +
             (if (rMax - 1) % 2 = 0 ∧ (if rMax = 1 then 0 else minCapOrd 0 (rMax - 1) cost) ≤ k - cost ∧
                 k - cost < (rMax + 2) * cost + 1 then 1 else 0)) = 0 := by
          have h1 : ¬ minCapOrd 0 rMax cost ≤ k - cost := by
            intro hle
            have hm := minCapOrd_ge_mul 0 rMax cost (by lia)
            have hmul : (rMax + 1) * cost ≤ k := calc
              (rMax + 1) * cost = rMax * cost + cost := by ring
              _ ≤ k := by lia
            have hdiv : rMax + 1 ≤ cap / cost := (Nat.le_div_iff_mul_le hcost).mpr (hmul.trans hk)
            lia
          have h2 : ¬ ((rMax - 1) % 2 = 0 ∧ (if rMax = 1 then 0 else minCapOrd 0 (rMax - 1) cost) ≤ k - cost ∧
              k - cost < (rMax + 2) * cost + 1) := by
            rintro ⟨heven, hlo, _⟩
            have hne1 : rMax ≠ 1 := by lia
            simp only [hne1, ↓reduceIte, minCapOrd_0_eq] at hlo
            have heq : 2 * ((rMax - 1 - 1) / 2) + 3 = rMax := by lia
            have hmul : (rMax + 1) * cost ≤ k := by
              have hlo' : rMax * cost + 1 ≤ k - cost := by rw [heq] at hlo; exact hlo
              calc (rMax + 1) * cost = rMax * cost + cost := by ring
                _ ≤ k := by lia
            have hdiv : rMax + 1 ≤ cap / cost := (Nat.le_div_iff_mul_le hcost).mpr (hmul.trans hk)
            lia
          simp only [h1, h2, ↓reduceIte, add_zero]
        have hIcc_split : Finset.Icc 1 rMax = insert rMax (Finset.Icc 1 (rMax - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        have hsum_le :
            (∑ r' ∈ Finset.Icc 1 rMax, elemSymm g S r' *
              ((if minCapOrd 0 r' cost ≤ k - cost then (if r' % 2 = 1 then tm0 else tp0) (k - cost - r' * cost) else 0) +
               (if (r' - 1) % 2 = 0 ∧ (if r' = 1 then 0 else minCapOrd 0 (r' - 1) cost) ≤ k - cost ∧
                   k - cost < (r' + 2) * cost + 1 then 1 else 0))) ≤
            ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1) := by
          rw [hIcc_split, Finset.sum_insert (by simp; lia), htop_zero, mul_zero, zero_add]
          refine Finset.sum_le_sum fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          refine mul_le_mul_of_nonneg_left ?_ (elemSymm_nonneg hS_nn r')
          dsimp [F1]
          apply add_le_add
          · have hiff := minCapOrd_step_1 hr'1 hcost (k := k)
            by_cases hm : minCapOrd 0 r' cost ≤ k - cost
            · have hm' : minCapOrd 1 (r' + 1) cost ≤ k := hiff.mp ⟨hck, hm⟩
              simp only [hm, hm', ↓reduceIte]
              have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
                rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
              rw [hsub]
              by_cases hp : r' % 2 = 1
              · have hp' : ¬ (r' + 1) % 2 = 1 := by lia
                simp [hp, hp']
              · have hp' : (r' + 1) % 2 = 1 := by lia
                simp [hp, hp']
            · simp only [hm, ↓reduceIte]
              split_ifs <;> [exact hrest_nn.1 _; exact hrest_nn.2 _; exact le_rfl]
          · by_cases hc1 : (r' - 1) % 2 = 0 ∧ (if r' = 1 then 0 else minCapOrd 0 (r' - 1) cost) ≤ k - cost ∧
                k - cost < (r' + 2) * cost + 1
            · have hc2 : r' % 2 = 1 ∧ (if r' + 1 = 1 then 0 else minCapOrd 1 r' cost) ≤ k ∧
                  k < (r' + 1 + 2) * cost + 1 := by
                refine ⟨by lia, ?_, by lia⟩
                have hne : r' + 1 ≠ 1 := by lia
                simp only [hne, ↓reduceIte]
                exact minCapOrd_stop_step_1 hr'1 hc1.1 hcost hck hc1.2.1
              simp only [hc1, hc2]
              exact le_rfl
            · simp only [hc1, ↓reduceIte]
              split_ifs <;> norm_num
        have hU_bd : U (k - cost) * P ≤ F1 1 + ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1) := by
          have : (blockGapNum g cost rMax S tp0 tm0).1 (k - cost) ≤
              F1 1 + ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1) := by
            simp only [blockGapNum]; linarith [hF11, hsum_le]
          exact hU.trans this
        have hgpU := mul_le_mul_of_nonneg_left hU_bd hpg.1
        linarith
      · simp only [hck, ↓reduceIte]
        have hV_nonneg : 0 ≤ V k := by
          -- Derive `0 ≤ (rosserExpectedGap g (tl ++ rest)).2 k` by induction on `tl` from `hrest_nn`!
          have hgen : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, 0 ≤ g q.1 ∧ g q.1 < 1) →
              (∀ j, 0 ≤ (rosserExpectedGap g (l ++ rest)).1 j) ∧
              (∀ j, 0 ≤ (rosserExpectedGap g (l ++ rest)).2 j) := by
            intro l
            induction l with
            | nil => intro _; exact hrest_nn
            | cons a r ihl =>
              intro hl
              have ha := hl a List.mem_cons_self
              have hr' := ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))
              have hsub : 0 < 1 - g a.1 := by linarith [ha.2]
              simp only [List.cons_append, rosserExpectedGap]
              constructor <;> intro j <;> split_ifs
              · exact div_nonneg (add_nonneg (hr'.1 j) (mul_nonneg ha.1 (hr'.2 _))) hsub.le
              · exact div_nonneg (add_nonneg (hr'.1 j) ha.1) hsub.le
              · exact div_nonneg (add_nonneg (hr'.2 j) (mul_nonneg ha.1 (hr'.1 _))) hsub.le
              · exact hr'.2 j
          exact (hgen tl htl_g).2 k
        have hle1 : V k * ((1 - g p) * P) ≤ V k * P := by
          have : (1 - g p) * P ≤ 1 * P := mul_le_mul_of_nonneg_right h1mp_le1 hP_pos.le
          rw [one_mul] at this
          exact mul_le_mul_of_nonneg_left this hV_nonneg
        have hsum_nn : 0 ≤ ∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1) :=
          Finset.sum_nonneg fun r' _ => mul_nonneg (elemSymm_nonneg hS_nn r') (hF1_nn _)
        have hgp1 : 0 ≤ g p * F1 1 := mul_nonneg hpg.1 (hF1_nn 1)
        have hgpS : 0 ≤ g p * (∑ r' ∈ Finset.Icc 1 (rMax - 1), elemSymm g S r' * F1 (r' + 1)) :=
          mul_nonneg hpg.1 hsum_nn
        linarith

private theorem updGapRow18_getD (coeffHi : ℤ) (kStart shift addFirst addStop : ℕ)
    (cur old : List ℤ) (hsh : shift ≤ kStart) (hlen : cur.length = old.length) :
    (updGapRow18 coeffHi kStart shift addFirst addStop cur old).length = cur.length ∧
    ∀ k < cur.length,
      (updGapRow18 coeffHi kStart shift addFirst addStop cur old).getD k 0 =
        cur.getD k 0 +
        (if addFirst ≤ k ∧ k < addStop then coeffHi else 0) +
        (if kStart ≤ k then ceilDiv (coeffHi * old.getD (k - shift) 0) S28 else 0) := by
  unfold updGapRow18
  by_cases hskip : kStart ≥ cur.length ∧ (addFirst ≥ addStop ∨ addFirst ≥ cur.length)
  · have hsb : (decide (kStart ≥ cur.length) && (decide (addFirst ≥ addStop) || decide (addFirst ≥ cur.length))) = true := by
      rcases hskip.2 with h1 | h2
      · simp [hskip.1, h1]
      · simp [hskip.1, h2]
    simp only [hsb, ↓reduceIte, true_and]
    intro k hk
    have h1 : ¬ (addFirst ≤ k ∧ k < addStop) := by rcases hskip.2 with h | h <;> lia
    have h2 : ¬ kStart ≤ k := by lia
    simp [h1, h2]
  · have hsb : (decide (kStart ≥ cur.length) && (decide (addFirst ≥ addStop) || decide (addFirst ≥ cur.length))) = false := by
      rw [Bool.and_eq_false_iff, Bool.or_eq_false_iff]
      simp only [decide_eq_false_iff_not]
      tauto
    simp only [hsb, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (k0 : ℕ) (curL oldS : List ℤ),
        curL = cur.drop k0 →
        oldS = old.drop (if k0 ≤ kStart then kStart - shift else k0 - shift) →
        (updGapRow18.go coeffHi kStart addFirst addStop k0 curL oldS).length = curL.length ∧
        ∀ t < curL.length,
          (updGapRow18.go coeffHi kStart addFirst addStop k0 curL oldS).getD t 0 =
            cur.getD (k0 + t) 0 +
            (if addFirst ≤ k0 + t ∧ k0 + t < addStop then coeffHi else 0) +
            (if kStart ≤ k0 + t then ceilDiv (coeffHi * old.getD (k0 + t - shift) 0) S28 else 0) := by
      intro k0 curL
      induction curL generalizing k0 with
      | nil => intro _ _ _; exact ⟨rfl, fun _ ht => by simp at ht⟩
      | cons c cs ih =>
        intro oldS hcurL holdS
        unfold updGapRow18.go
        have hk0_lt : k0 < cur.length := by
          have := congrArg List.length hcurL; simp only [List.length_cons, List.length_drop] at this; lia
        have hc_eq : c = cur.getD k0 0 := by
          have h1 : (cur.drop k0)[0]? = some c := by rw [← hcurL]; rfl
          rw [List.getElem?_drop, Nat.add_zero] at h1
          rw [List.getD_eq_getElem?_getD, h1]; rfl
        have hcs_eq : cs = cur.drop (k0 + 1) := by
          have := congrArg List.tail hcurL; simpa [List.tail_drop] using this
        have hc1_eq : (if k0 ≥ addFirst && k0 < addStop then c + coeffHi else c) =
            cur.getD k0 0 + (if addFirst ≤ k0 ∧ k0 < addStop then coeffHi else 0) := by
          rw [hc_eq]; by_cases ha : addFirst ≤ k0 ∧ k0 < addStop
          · simp [ha.1, ha.2]
          · have : (decide (k0 ≥ addFirst) && decide (k0 < addStop)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; lia
            simp [this, ha]
        by_cases hks : kStart ≤ k0
        · simp only [hks, ↓reduceIte]
          have hdrop_eq : oldS = old.drop (k0 - shift) := by
            by_cases heq : k0 = kStart
            · subst heq; simpa using holdS
            · have hlt : ¬ k0 ≤ kStart := by lia
              simpa [hlt] using holdS
          have hsub_lt : k0 - shift < old.length := by lia
          cases oldS with
          | nil =>
            exfalso
            have := congrArg List.length hdrop_eq
            simp only [List.length_nil, List.length_drop] at this; lia
          | cons o os =>
            have ho_eq : o = old.getD (k0 - shift) 0 := by
              have h1 : (old.drop (k0 - shift))[0]? = some o := by rw [← hdrop_eq]; rfl
              rw [List.getElem?_drop, Nat.add_zero] at h1
              rw [List.getD_eq_getElem?_getD, h1]; rfl
            have hos_eq : os = old.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
              have hnot : ¬ k0 + 1 ≤ kStart := by lia
              simp only [hnot, ↓reduceIte]
              have htail := congrArg List.tail hdrop_eq
              simp only [List.tail_cons, List.tail_drop] at htail
              rw [show k0 - shift + 1 = k0 + 1 - shift by lia] at htail
              exact htail
            have hrec := ih (k0 + 1) os hcs_eq hos_eq
            refine ⟨by simp [hrec.1], fun t ht => ?_⟩
            cases t with
            | zero =>
              simp only [List.getD_cons_zero, Nat.add_zero, hks, ↓reduceIte]
              rw [hc1_eq, ho_eq]
            | succ t' =>
              simp only [List.getD_cons_succ]
              have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
              rw [hidx]; exact hrec.2 t' (by simp at ht; lia)
        · simp only [hks, ↓reduceIte]
          have hos_eq : oldS = old.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
            have hle1 : k0 ≤ kStart := by lia
            have hle2 : k0 + 1 ≤ kStart := by lia
            simpa [hle1, hle2] using holdS
          have hrec := ih (k0 + 1) oldS hcs_eq hos_eq
          refine ⟨by simp [hrec.1], fun t ht => ?_⟩
          cases t with
          | zero =>
            simp only [List.getD_cons_zero, hks, ↓reduceIte, add_zero]
            exact hc1_eq
          | succ t' =>
            simp only [List.getD_cons_succ]
            have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
            rw [hidx]; exact hrec.2 t' (by simp at ht; lia)
    have h0 := hgo 0 cur (old.drop (kStart - shift)) (by simp) (by simp)
    simpa using h0

private lemma addGapBin18_loopR_cons_pos (st : List ℤ × List ℤ) (start r0 : ℕ) (coeffHi : ℤ)
    (rest : List ℤ) (cur : List ℤ × List ℤ) (hcb : bleInt coeffHi 0 = false) :
    addGapBin18.loopR st start r0 (coeffHi :: rest) cur =
      let sh := r0 * start
      let old0 := if r0 % 2 == 1 then st.2 else st.1
      let old1 := if r0 % 2 == 1 then st.1 else st.2
      let new0 := updGapRow18 coeffHi (minCapOrd 0 r0 start) sh
        (if (r0 - 1) % 2 == 0 then (if r0 == 1 then 0 else minCapOrd 0 (r0 - 1) start) else 0)
        (if (r0 - 1) % 2 == 0 then (r0 + 2) * start + 1 else 0)
        cur.1 old0
      let new1 := updGapRow18 coeffHi (minCapOrd 1 r0 start) sh
        (if (r0 - 1) % 2 == 1 then (if r0 == 1 then 0 else minCapOrd 1 (r0 - 1) start) else 0)
        (if (r0 - 1) % 2 == 1 then (r0 + 2) * start + 1 else 0)
        cur.2 old1
      addGapBin18.loopR st start (r0 + 1) rest (new0, new1) := by
  conv_lhs => unfold addGapBin18.loopR
  simp only [hcb, Bool.false_eq_true, ↓reduceIte]
  by_cases hp0 : ((r0 - 1) % 2 == 0) = true <;> by_cases hp1 : ((r0 - 1) % 2 == 1) = true <;>
    simp only [hp0, hp1, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 400000 in
private lemma addGapBin18_loopR_sound
    (st : List ℤ × List ℤ) (start cap rMax Ltail : ℕ)
    (coeffs : List ℤ) (e tp0 tm0 : ℕ → ℝ)
    (he_nn : ∀ r, 0 ≤ e r)
    (htp0_nn : ∀ k, 0 ≤ tp0 k) (htm0_nn : ∀ k, 0 ≤ tm0 k)
    (hlen1 : st.1.length = cap + 1) (hlen2 : st.2.length = cap + 1)
    (hinv1 : ∀ k ≤ cap, 0 ≤ st.1.getD k 0 ∧ tp0 k ≤ (st.1.getD k 0 : ℝ) / (S28 : ℝ))
    (hinv2 : ∀ k ≤ cap, 0 ≤ st.2.getD k 0 ∧ tm0 k ≤ (st.2.getD k 0 : ℝ) / (S28 : ℝ))
    (hLtail : Ltail ≤ rMax)
    (hcoeffs_bd : ∀ r ≤ rMax, 0 ≤ coeffs.getD r 0 ∧ e r ≤ (coeffs.getD r 0 : ℝ) / (S28 : ℝ))
    (htail_zero : ∀ r, Ltail < r → r ≤ rMax → e r = 0) :
    ∀ (r0 : ℕ) (cs : List ℤ) (cur : List ℤ × List ℤ),
      1 ≤ r0 → r0 + cs.length = Ltail + 1 →
      (∀ i < cs.length, cs.getD i 0 = coeffs.getD (r0 + i) 0) →
      cur.1.length = cap + 1 → cur.2.length = cap + 1 →
      (∀ k ≤ cap, 0 ≤ cur.1.getD k 0 ∧
        tp0 k + ∑ r ∈ Finset.Ico 1 r0, e r *
          ((if minCapOrd 0 r start ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * start) else 0) +
           (if (r - 1) % 2 = 0 ∧ (if r = 1 then 0 else minCapOrd 0 (r - 1) start) ≤ k ∧
               k < (r + 2) * start + 1 then 1 else 0)) ≤ (cur.1.getD k 0 : ℝ) / (S28 : ℝ)) →
      (∀ k ≤ cap, 0 ≤ cur.2.getD k 0 ∧
        tm0 k + ∑ r ∈ Finset.Ico 1 r0, e r *
          ((if minCapOrd 1 r start ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * start) else 0) +
           (if (r - 1) % 2 = 1 ∧ (if r = 1 then 0 else minCapOrd 1 (r - 1) start) ≤ k ∧
               k < (r + 2) * start + 1 then 1 else 0)) ≤ (cur.2.getD k 0 : ℝ) / (S28 : ℝ)) →
      let raw := addGapBin18.loopR st start r0 cs cur
      raw.1.length = cap + 1 ∧ raw.2.length = cap + 1 ∧
      (∀ k ≤ cap, 0 ≤ raw.1.getD k 0 ∧
        tp0 k + ∑ r ∈ Finset.Icc 1 rMax, e r *
          ((if minCapOrd 0 r start ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * start) else 0) +
           (if (r - 1) % 2 = 0 ∧ (if r = 1 then 0 else minCapOrd 0 (r - 1) start) ≤ k ∧
               k < (r + 2) * start + 1 then 1 else 0)) ≤ (raw.1.getD k 0 : ℝ) / (S28 : ℝ)) ∧
      (∀ k ≤ cap, 0 ≤ raw.2.getD k 0 ∧
        tm0 k + ∑ r ∈ Finset.Icc 1 rMax, e r *
          ((if minCapOrd 1 r start ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * start) else 0) +
           (if (r - 1) % 2 = 1 ∧ (if r = 1 then 0 else minCapOrd 1 (r - 1) start) ≤ k ∧
               k < (r + 2) * start + 1 then 1 else 0)) ≤ (raw.2.getD k 0 : ℝ) / (S28 : ℝ)) := by
  intro r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro cur _ hr0 _ hc1 hc2 h1 h2
    have hr_eq : r0 = Ltail + 1 := by simp only [List.length_nil, Nat.add_zero] at hr0; exact hr0
    have hsub_sum : ∀ F : ℕ → ℝ,
        (∑ r ∈ Finset.Icc 1 rMax, e r * F r) = ∑ r ∈ Finset.Ico 1 r0, e r * F r := by
      intro F; symm
      refine Finset.sum_subset (fun r hr => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; lia) fun r hr hnot => ?_
      simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      rw [htail_zero r (by have := hnot hr.1; lia) hr.2, zero_mul]
    refine ⟨hc1, hc2, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [addGapBin18.loopR, hsub_sum]; exact h1 k hk
    · simp only [addGapBin18.loopR, hsub_sum]; exact h2 k hk
  | cons coeffHi rest ihc =>
    intro cur hr0 hrlen hcs hc1 hc2 h1 h2
    have hr0_le : r0 ≤ rMax := by simp only [List.length_cons] at hrlen; lia
    have hcoeff_eq : coeffHi = coeffs.getD r0 0 := by
      have h := hcs 0 (by simp); simpa only [List.getD_cons_zero, Nat.add_zero] using h
    have hcoeff_bd := hcoeffs_bd r0 hr0_le
    rw [← hcoeff_eq] at hcoeff_bd
    have hIco_succ : Finset.Ico 1 (r0 + 1) = insert r0 (Finset.Ico 1 r0) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    by_cases hc0 : coeffHi ≤ 0
    · unfold addGapBin18.loopR
      have hcb : bleInt coeffHi 0 = true := by rw [bleInt_eq]; exact decide_eq_true hc0
      simp only [hcb, ↓reduceIte]
      have he0 : e r0 = 0 := by
        have hle0 : (coeffHi : ℝ) / (S28 : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc0) S28_real_pos.le
        linarith only [he_nn r0, hcoeff_bd.2, hle0]
      refine ihc (r0 + 1) cur (Nat.le_succ_of_le hr0)
        (by rw [List.length_cons] at hrlen; exact (Nat.add_right_comm r0 1 rest.length).trans hrlen)
        (fun i hi => by
          have h := hcs (i + 1) (Nat.succ_lt_succ hi)
          simp only [List.getD_cons_succ] at h
          rw [Nat.add_right_comm r0 1 i]; exact h)
        hc1 hc2 ?_ ?_
      · intro k hk; rw [hIco_succ, Finset.sum_insert (by simp), he0, zero_mul, zero_add]; exact h1 k hk
      · intro k hk; rw [hIco_succ, Finset.sum_insert (by simp), he0, zero_mul, zero_add]; exact h2 k hk
    · have hc_pos : 0 < coeffHi := not_le.mp hc0
      have hcb : bleInt coeffHi 0 = false := by rw [bleInt_eq]; exact decide_eq_false hc0
      set sh := r0 * start
      set old0 := if r0 % 2 == 1 then st.2 else st.1
      set old1 := if r0 % 2 == 1 then st.1 else st.2
      have hold0_len : cur.1.length = old0.length := by dsimp [old0]; split_ifs <;> lia
      have hold1_len : cur.2.length = old1.length := by dsimp [old1]; split_ifs <;> lia
      obtain ⟨new0, hnew0⟩ : ∃ x, x = updGapRow18 coeffHi (minCapOrd 0 r0 start) sh
        (if (r0 - 1) % 2 == 0 then (if r0 == 1 then 0 else minCapOrd 0 (r0 - 1) start) else 0)
        (if (r0 - 1) % 2 == 0 then (r0 + 2) * start + 1 else 0)
        cur.1 old0 := ⟨_, rfl⟩
      obtain ⟨new1, hnew1⟩ : ∃ x, x = updGapRow18 coeffHi (minCapOrd 1 r0 start) sh
        (if (r0 - 1) % 2 == 1 then (if r0 == 1 then 0 else minCapOrd 1 (r0 - 1) start) else 0)
        (if (r0 - 1) % 2 == 1 then (r0 + 2) * start + 1 else 0)
        cur.2 old1 := ⟨_, rfl⟩
      have hloop_step : addGapBin18.loopR st start r0 (coeffHi :: rest) cur =
          addGapBin18.loopR st start (r0 + 1) rest (new0, new1) := by
        rw [hnew0, hnew1]
        exact addGapBin18_loopR_cons_pos st start r0 coeffHi rest cur hcb
      dsimp only
      rw [hloop_step]
      have hup0 : new0.length = cur.1.length ∧
          ∀ k < cur.1.length, new0.getD k 0 =
            cur.1.getD k 0 +
            (if (if (r0 - 1) % 2 == 0 then (if r0 == 1 then 0 else minCapOrd 0 (r0 - 1) start) else 0) ≤ k ∧
                k < (if (r0 - 1) % 2 == 0 then (r0 + 2) * start + 1 else 0) then coeffHi else 0) +
            (if minCapOrd 0 r0 start ≤ k then ceilDiv (coeffHi * old0.getD (k - sh) 0) S28 else 0) := by
        rw [hnew0]
        exact updGapRow18_getD coeffHi (minCapOrd 0 r0 start) sh _ _ cur.1 old0 (minCapOrd_ge_mul 0 r0 start hr0) hold0_len
      have hup1 : new1.length = cur.2.length ∧
          ∀ k < cur.2.length, new1.getD k 0 =
            cur.2.getD k 0 +
            (if (if (r0 - 1) % 2 == 1 then (if r0 == 1 then 0 else minCapOrd 1 (r0 - 1) start) else 0) ≤ k ∧
                k < (if (r0 - 1) % 2 == 1 then (r0 + 2) * start + 1 else 0) then coeffHi else 0) +
            (if minCapOrd 1 r0 start ≤ k then ceilDiv (coeffHi * old1.getD (k - sh) 0) S28 else 0) := by
        rw [hnew1]
        exact updGapRow18_getD coeffHi (minCapOrd 1 r0 start) sh _ _ cur.2 old1 (minCapOrd_ge_mul 1 r0 start hr0) hold1_len
      clear hnew0 hnew1 hloop_step
      have hterm_step : ∀ (oldVal : ℤ) (x : ℝ), 0 ≤ oldVal → 0 ≤ x → x ≤ (oldVal : ℝ) / (S28 : ℝ) →
          0 ≤ ceilDiv (coeffHi * oldVal) S28 ∧
          e r0 * x ≤ (ceilDiv (coeffHi * oldVal) S28 : ℝ) / (S28 : ℝ) := by
        intro oldVal x ho0 hx0 hxb
        have hcd_nn : 0 ≤ ceilDiv (coeffHi * oldVal) S28 := by
          have hcd1 := self_le_ceilDiv_mul (coeffHi * oldVal) S28_pos
          have hprod0 := mul_nonneg hc_pos.le ho0
          nlinarith only [hcd1, hprod0, S28_pos]
        refine ⟨hcd_nn, ?_⟩
        have hmul_le : e r0 * x ≤ ((coeffHi : ℝ) / (S28 : ℝ)) * ((oldVal : ℝ) / (S28 : ℝ)) :=
          mul_le_mul hcoeff_bd.2 hxb hx0 (div_nonneg (by exact_mod_cast hc_pos.le) S28_real_pos.le)
        have hcdR : (coeffHi : ℝ) * (oldVal : ℝ) ≤ (ceilDiv (coeffHi * oldVal) S28 : ℝ) * (S28 : ℝ) := by
          exact_mod_cast self_le_ceilDiv_mul (coeffHi * oldVal) S28_pos
        have hdiv_le : ((coeffHi : ℝ) / (S28 : ℝ)) * ((oldVal : ℝ) / (S28 : ℝ)) ≤
            (ceilDiv (coeffHi * oldVal) S28 : ℝ) / (S28 : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos S28_real_pos S28_real_pos) S28_real_pos]
          exact (mul_le_mul_of_nonneg_right hcdR S28_real_pos.le).trans_eq (by ring)
        exact hmul_le.trans hdiv_le
      refine ihc (r0 + 1) (new0, new1) (Nat.le_succ_of_le hr0)
        (by rw [List.length_cons] at hrlen; exact (Nat.add_right_comm r0 1 rest.length).trans hrlen)
        (fun i hi => by
          have h := hcs (i + 1) (Nat.succ_lt_succ hi)
          simp only [List.getD_cons_succ] at h
          rw [Nat.add_right_comm r0 1 i]; exact h)
        (hup0.1.trans hc1) (hup1.1.trans hc2) ?_ ?_
      · intro k hk
        rw [hup0.2 k (hc1 ▸ Nat.lt_succ_of_le hk), hIco_succ, Finset.sum_insert (by simp)]
        have hk1 := h1 k hk
        have hind_eq : (if (if (r0 - 1) % 2 == 0 then (if r0 == 1 then 0 else minCapOrd 0 (r0 - 1) start) else 0) ≤ k ∧
            k < (if (r0 - 1) % 2 == 0 then (r0 + 2) * start + 1 else 0) then coeffHi else 0) =
            (if (r0 - 1) % 2 = 0 ∧ (if r0 = 1 then 0 else minCapOrd 0 (r0 - 1) start) ≤ k ∧
                k < (r0 + 2) * start + 1 then coeffHi else 0) := by
          by_cases hp : (r0 - 1) % 2 = 0
          · by_cases hr1 : r0 = 1 <;> simp [hp, hr1]
          · have hpf : ((r0 - 1) % 2 == 0) = false := beq_false_of_ne hp
            simp [hp, hpf]
        rw [hind_eq]
        have hrec_bd :
            0 ≤ (if minCapOrd 0 r0 start ≤ k then ceilDiv (coeffHi * old0.getD (k - sh) 0) S28 else 0) ∧
            e r0 * (if minCapOrd 0 r0 start ≤ k then (if r0 % 2 = 1 then tm0 else tp0) (k - r0 * start) else 0) ≤
            ((if minCapOrd 0 r0 start ≤ k then ceilDiv (coeffHi * old0.getD (k - sh) 0) S28 else 0 : ℤ) : ℝ) / (S28 : ℝ) := by
          by_cases hmk : minCapOrd 0 r0 start ≤ k
          · simp only [hmk, ↓reduceIte]
            by_cases hp : r0 % 2 = 1
            · have h0 := hinv2 (k - sh) ((Nat.sub_le k sh).trans hk)
              have hts := hterm_step (st.2.getD (k - sh) 0) _ h0.1 (htm0_nn _) h0.2
              simp only [old0, hp, ↓reduceIte, sh]; exact hts
            · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
              have h0 := hinv1 (k - sh) ((Nat.sub_le k sh).trans hk)
              have hts := hterm_step (st.1.getD (k - sh) 0) _ h0.1 (htp0_nn _) h0.2
              simp only [old0, hpf, hp, Bool.false_eq_true, ↓reduceIte, sh]; exact hts
          · simp only [hmk, ↓reduceIte, mul_zero, Int.cast_zero, zero_div, le_rfl, and_self]
        by_cases hcond : (r0 - 1) % 2 = 0 ∧ (if r0 = 1 then 0 else minCapOrd 0 (r0 - 1) start) ≤ k ∧
            k < (r0 + 2) * start + 1
        · simp only [hcond, and_self, ↓reduceIte]
          refine ⟨add_nonneg (add_nonneg hk1.1 hc_pos.le) hrec_bd.1, ?_⟩
          rw [Int.cast_add, Int.cast_add, add_div, add_div, mul_add, mul_one]
          linarith only [hk1.2, hcoeff_bd.2, hrec_bd.2]
        · simp only [hcond, ↓reduceIte, add_zero]
          refine ⟨add_nonneg hk1.1 hrec_bd.1, ?_⟩
          rw [Int.cast_add, add_div]
          linarith only [hk1.2, hrec_bd.2]
      · intro k hk
        rw [hup1.2 k (hc2 ▸ Nat.lt_succ_of_le hk), hIco_succ, Finset.sum_insert (by simp)]
        have hk2 := h2 k hk
        have hind_eq : (if (if (r0 - 1) % 2 == 1 then (if r0 == 1 then 0 else minCapOrd 1 (r0 - 1) start) else 0) ≤ k ∧
            k < (if (r0 - 1) % 2 == 1 then (r0 + 2) * start + 1 else 0) then coeffHi else 0) =
            (if (r0 - 1) % 2 = 1 ∧ (if r0 = 1 then 0 else minCapOrd 1 (r0 - 1) start) ≤ k ∧
                k < (r0 + 2) * start + 1 then coeffHi else 0) := by
          by_cases hp : (r0 - 1) % 2 = 1
          · by_cases hr1 : r0 = 1 <;> simp [hp, hr1]
          · have hpf : ((r0 - 1) % 2 == 1) = false := beq_false_of_ne hp
            simp [hp, hpf]
        rw [hind_eq]
        have hrec_bd :
            0 ≤ (if minCapOrd 1 r0 start ≤ k then ceilDiv (coeffHi * old1.getD (k - sh) 0) S28 else 0) ∧
            e r0 * (if minCapOrd 1 r0 start ≤ k then (if r0 % 2 = 1 then tp0 else tm0) (k - r0 * start) else 0) ≤
            ((if minCapOrd 1 r0 start ≤ k then ceilDiv (coeffHi * old1.getD (k - sh) 0) S28 else 0 : ℤ) : ℝ) / (S28 : ℝ) := by
          by_cases hmk : minCapOrd 1 r0 start ≤ k
          · simp only [hmk, ↓reduceIte]
            by_cases hp : r0 % 2 = 1
            · have h0 := hinv1 (k - sh) ((Nat.sub_le k sh).trans hk)
              have hts := hterm_step (st.1.getD (k - sh) 0) _ h0.1 (htp0_nn _) h0.2
              simp only [old1, hp, ↓reduceIte, sh]; exact hts
            · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
              have h0 := hinv2 (k - sh) ((Nat.sub_le k sh).trans hk)
              have hts := hterm_step (st.2.getD (k - sh) 0) _ h0.1 (htm0_nn _) h0.2
              simp only [old1, hpf, hp, Bool.false_eq_true, ↓reduceIte, sh]; exact hts
          · simp only [hmk, ↓reduceIte, mul_zero, Int.cast_zero, zero_div, le_rfl, and_self]
        by_cases hcond : (r0 - 1) % 2 = 1 ∧ (if r0 = 1 then 0 else minCapOrd 1 (r0 - 1) start) ≤ k ∧
            k < (r0 + 2) * start + 1
        · simp only [hcond, and_self, ↓reduceIte]
          refine ⟨add_nonneg (add_nonneg hk2.1 hc_pos.le) hrec_bd.1, ?_⟩
          rw [Int.cast_add, Int.cast_add, add_div, add_div, mul_add, mul_one]
          linarith only [hk2.2, hcoeff_bd.2, hrec_bd.2]
        · simp only [hcond, ↓reduceIte, add_zero]
          refine ⟨add_nonneg hk2.1 hrec_bd.1, ?_⟩
          rw [Int.cast_add, add_div]
          linarith only [hk2.2, hrec_bd.2]

set_option maxHeartbeats 800000 in
/-- **Gap DP Soundness (`runGapDp18_sound`)**:
    for every `stepInv > 0`, `zBin`, `cap` with `2 * zBin ≤ cap`, and valid `bins18` on `1 .. zBin`,
    `(runGapDp18 bins18 zBin cap).1` and `.2` have length `cap + 1`, nonnegative entries, and
    divided by `S28 = 10^28` upper-bound `rosserExpectedGap (p ↦ 1/(p-1)) (allPrimesOfBins stepInv zBin)`
    at every `k ≤ cap`! -/
theorem runGapDp18_sound {stepInv zBin cap : ℕ} {bins18 : ℕ → PrimeBin18}
    (hsi : 0 < stepInv) (h2z : 2 * zBin ≤ cap)
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let res := runGapDp18 bins18 zBin cap
    res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
    (∀ k ≤ cap, 0 ≤ res.1.getD k (-1) ∧
      (rosserExpectedGap g (allPrimesOfBins stepInv zBin)).1 k ≤ (res.1.getD k (-1) : ℝ) / (S28 : ℝ)) ∧
    (∀ k ≤ cap, 0 ≤ res.2.getD k (-1) ∧
      (rosserExpectedGap g (allPrimesOfBins stepInv zBin)).2 k ≤ (res.2.getD k (-1) : ℝ) / (S28 : ℝ)) := by
  intro g
  have _ := hsi
  have hget_def : ∀ (l : List ℤ) (k : ℕ), k < l.length → l.getD k (-1) = l.getD k 0 := fun l k hk => by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]
  have hgo : ∀ (rem start : ℕ) (st : List ℤ × List ℤ),
      1 ≤ start → start + rem = zBin + 1 →
      st.1.length = cap + 1 → st.2.length = cap + 1 →
      (∀ k ≤ cap, 0 ≤ st.1.getD k 0 ∧
        (rosserExpectedGap g (allPrimesOfBins stepInv (start - 1))).1 k ≤ (st.1.getD k 0 : ℝ) / (S28 : ℝ)) →
      (∀ k ≤ cap, 0 ≤ st.2.getD k 0 ∧
        (rosserExpectedGap g (allPrimesOfBins stepInv (start - 1))).2 k ≤ (st.2.getD k 0 : ℝ) / (S28 : ℝ)) →
      let out := runGapDp18.go bins18 cap rem start st
      out.1.length = cap + 1 ∧ out.2.length = cap + 1 ∧
      (∀ k ≤ cap, 0 ≤ out.1.getD k 0 ∧
        (rosserExpectedGap g (allPrimesOfBins stepInv zBin)).1 k ≤ (out.1.getD k 0 : ℝ) / (S28 : ℝ)) ∧
      (∀ k ≤ cap, 0 ≤ out.2.getD k 0 ∧
        (rosserExpectedGap g (allPrimesOfBins stepInv zBin)).2 k ≤ (out.2.getD k 0 : ℝ) / (S28 : ℝ)) := by
    intro rem
    induction rem with
    | zero =>
      intro start st _ hst hlen1 hlen2 hst1 hst2
      have hsub : start - 1 = zBin := by lia
      rw [hsub] at hst1 hst2
      exact ⟨hlen1, hlen2, hst1, hst2⟩
    | succ rem' ih =>
      intro start st hst1 hst hlen1 hlen2 hinv1 hinv2
      unfold runGapDp18.go
      have hst_le : start ≤ zBin := by lia
      have hst_pos : 0 < start := by lia
      have h2st : 2 * start ≤ cap := by lia
      have hbv := hb start hst1 hst_le
      set b := bins18 start
      set rMax := cap / start
      have hrMax2 : 2 ≤ rMax := (Nat.le_div_iff_mul_le hst_pos).mpr h2st
      have hrest_g : ∀ q ∈ allPrimesOfBins stepInv (start - 1), 0 ≤ g q.1 ∧ g q.1 < 1 := fun q hq => by
        have h3 := (allPrimesOfBins_primes3 hq).2
        have h3R : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h3
        unfold g; constructor
        · exact div_nonneg zero_le_one (by linarith)
        · rw [div_lt_one (by linarith)]; linarith
      have hrest_nn := rosserExpectedGap_nonneg (allPrimesOfBins stepInv (start - 1)) hrest_g
      have hS_eq : ((binPrimeList stepInv start).map Prod.fst).toFinset =
          oddPrimesInBin (binLo stepInv start) (binHi stepInv start) := by
        ext p; simp only [List.mem_toFinset, List.mem_map, mem_binPrimeList_iff]
        constructor
        · rintro ⟨q, ⟨hp, _⟩, rfl⟩; exact hp
        · intro hp; exact ⟨(p, start), ⟨hp, rfl⟩, rfl⟩
      have hall_eq : allPrimesOfBins stepInv start =
          binPrimeList stepInv start ++ allPrimesOfBins stepInv (start - 1) := by
        cases start with
        | zero => lia
        | succ s' => rfl
      by_cases hskip : rMax == 0 || (b.smallPrimes.isEmpty && bleInt b.restMassHi 0)
      · simp only [hskip, ↓reduceIte]
        have hrne : (rMax == 0) = false := beq_false_of_ne (by lia)
        simp only [hrne, Bool.false_or, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hskip
        have hbin_empty : oddPrimesInBin (binLo stepInv start) (binHi stepInv start) = ∅ := by
          by_contra hne
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
          have hsp_nil : b.smallPrimes = [] := List.isEmpty_iff.mp hskip.1
          have hm := mem_oddPrimesInBin_iff.mp hp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by lia)
          have hgp_pos : 0 < g p := by unfold g; exact div_pos one_pos (by linarith)
          have hmem_sdiff : p ∈ oddPrimesInBin (binLo stepInv start) (binHi stepInv start) \ b.smallPrimes.toFinset := by
            simp [hsp_nil, hp]
          have hsum_ge : g p ≤ ∑ q ∈ oddPrimesInBin (binLo stepInv start) (binHi stepInv start) \ b.smallPrimes.toFinset, g q :=
            Finset.single_le_sum (fun q hq => by
              have hqm := mem_oddPrimesInBin_iff.mp (Finset.mem_sdiff.mp hq).1
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
              unfold g; exact div_nonneg zero_le_one (by linarith)) hmem_sdiff
          have hle0 : (b.restMassHi : ℝ) / (S28 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hskip.2) S28_real_pos.le
          linarith [hbv.hRestMass]
        have hlist_nil : binPrimeList stepInv start = [] := by
          unfold binPrimeList; rw [hbin_empty]; simp
        have heq_all : allPrimesOfBins stepInv start = allPrimesOfBins stepInv (start - 1) := by
          rw [hall_eq, hlist_nil, List.nil_append]
        exact ih (start + 1) st (by lia) (by lia) hlen1 hlen2
          (by simpa [Nat.add_sub_cancel, heq_all] using hinv1)
          (by simpa [Nat.add_sub_cancel, heq_all] using hinv2)
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hcoeffs_bd : ∀ r ≤ rMax, 0 ≤ (binElemCoeffs18 b rMax).getD r 0 ∧
            elemSymm g (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)) r ≤
              ((binElemCoeffs18 b rMax).getD r 0 : ℝ) / (S28 : ℝ) := fun r hr => binElemCoeffs18_sound hbv r hr
        have hlen_le_raw : (binElemCoeffs18 b rMax).length ≤ rMax + 1 := binElemCoeffs18_length_le b rMax
        generalize hcoeffs_eq : binElemCoeffs18 b rMax = coeffs at hcoeffs_bd hlen_le_raw ⊢
        have htail_len : coeffs.tail.length ≤ rMax ∧
            (∀ i < coeffs.tail.length, coeffs.tail.getD i 0 = coeffs.getD (i + 1) 0) ∧
            (∀ r, coeffs.tail.length < r → r ≤ rMax →
              elemSymm g (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)) r = 0) := by
          have h1 : ∀ i < coeffs.tail.length, coeffs.tail.getD i 0 = coeffs.getD (i + 1) 0 := by
            intro i hi
            cases coeffs with
            | nil => simp at hi
            | cons a tl => simp
          have htail_le : coeffs.tail.length ≤ rMax := by
            cases coeffs with
            | nil => exact Nat.zero_le _
            | cons a tl =>
              simp only [List.length_cons, List.tail_cons] at hlen_le_raw ⊢
              exact Nat.le_of_succ_le_succ hlen_le_raw
          refine ⟨htail_le, h1, fun r hgt hrle => ?_⟩
          have hbd := hcoeffs_bd r hrle
          have hge : coeffs.length ≤ r := by
            cases coeffs with
            | nil => exact Nat.zero_le _
            | cons a tl =>
              simp only [List.length_cons, List.tail_cons] at hgt ⊢
              exact hgt
          have hdef : coeffs.getD r 0 = 0 := List.getD_eq_default _ _ hge
          rw [hdef] at hbd
          have hnn := elemSymm_nonneg (g := g) (S := oddPrimesInBin (binLo stepInv start) (binHi stepInv start))
            (fun p hp => by
              have hm := mem_oddPrimesInBin_iff.mp hp
              have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by lia)
              unfold g; exact div_nonneg zero_le_one (by linarith)) r
          have : (0 : ℝ) / (S28 : ℝ) = 0 := zero_div _
          linarith [hbd.2]
        -- Run `addGapBin18.loopR` over `coeffs.tail` via extracted helper `addGapBin18_loopR_sound`!
        have he_nn_bin : ∀ r, 0 ≤ elemSymm g (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)) r :=
          fun r => elemSymm_nonneg (fun p hp => by
            have hm := mem_oddPrimesInBin_iff.mp hp
            have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by lia)
            dsimp only [g]; exact div_nonneg zero_le_one (by linarith)) r
        have hraw := addGapBin18_loopR_sound st start cap rMax coeffs.tail.length coeffs
          (elemSymm g (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)))
          (rosserExpectedGap g (allPrimesOfBins stepInv (start - 1))).1
          (rosserExpectedGap g (allPrimesOfBins stepInv (start - 1))).2
          he_nn_bin hrest_nn.1 hrest_nn.2 hlen1 hlen2 hinv1 hinv2
          htail_len.1 hcoeffs_bd htail_len.2.2
          1 coeffs.tail st le_rfl (by lia)
          (fun i hi => by rw [Nat.add_comm 1 i]; exact htail_len.2.1 i hi) hlen1 hlen2
          (fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact hinv1 k hk)
          (fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact hinv2 k hk)
        have hblk := rosserExpectedGap_block_le hst_pos h2st (binPrimeList stepInv start)
          (allPrimesOfBins stepInv (start - 1))
          (fun q hq => (mem_binPrimeList_iff.mp hq).2)
          (binPrimeList_nodup_fst stepInv start)
          (fun q hq => by
            have hm := mem_oddPrimesInBin_iff.mp (mem_binPrimeList_iff.mp hq).1
            have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 3 ≤ q.1 by lia)
            unfold g; constructor
            · exact div_nonneg zero_le_one (by linarith)
            · rw [div_lt_one (by linarith)]; linarith)
          hrest_nn
        -- Unfold `addGapBin18` and divide by `b.survLo18 ≤ S28 * oddPrimeBinSurvival`!
        have hadd_eq : addGapBin18 st start coeffs.tail b.survLo18 =
            ((addGapBin18.loopR st start 1 coeffs.tail st).1.map fun v => ceilDiv (v * S28) b.survLo18,
             (addGapBin18.loopR st start 1 coeffs.tail st).2.map fun v => ceilDiv (v * S28) b.survLo18) := by
          unfold addGapBin18
          have h1 : (start == 0) = false := beq_false_of_ne hst_pos.ne'
          have h2 : st.1.isEmpty = false := by cases hst_eq : st.1 <;> simp [hst_eq] at hlen1 ⊢
          have h3 : bleInt b.survLo18 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hbv.hSurvPos)
          simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hadd_eq]
        have hsurv_pos : (0 : ℝ) < (b.survLo18 : ℝ) := by exact_mod_cast hbv.hSurvPos
        have hP_ge : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ ∏ p ∈ oddPrimesInBin (binLo stepInv start) (binHi stepInv start), (1 - g p) :=
          hbv.hSurvLe
        have hP_pos : 0 < ∏ p ∈ oddPrimesInBin (binLo stepInv start) (binHi stepInv start), (1 - g p) :=
          lt_of_lt_of_le (div_pos hsurv_pos S28_real_pos) hP_ge
        have hdiv_step : ∀ (x : ℝ) (v : ℤ), 0 ≤ x → 0 ≤ v →
            x * (∏ p ∈ oddPrimesInBin (binLo stepInv start) (binHi stepInv start), (1 - g p)) ≤ (v : ℝ) / (S28 : ℝ) →
            0 ≤ ceilDiv (v * S28) b.survLo18 ∧ x ≤ (ceilDiv (v * S28) b.survLo18 : ℝ) / (S28 : ℝ) := by
          intro x v hx0 hv0 hxv
          have hcd_nn : 0 ≤ ceilDiv (v * S28) b.survLo18 := by
            have h1 := self_le_ceilDiv_mul (v * S28) hbv.hSurvPos
            have h2 := mul_nonneg hv0 S28_pos.le
            nlinarith only [h1, h2, hbv.hSurvPos]
          refine ⟨hcd_nn, ?_⟩
          have h1 : x * ((b.survLo18 : ℝ) / (S28 : ℝ)) ≤ (v : ℝ) / (S28 : ℝ) :=
            (mul_le_mul_of_nonneg_left hP_ge hx0).trans hxv
          have h2 : x * (b.survLo18 : ℝ) ≤ (v : ℝ) := by
            have h1' : (x * (b.survLo18 : ℝ)) / (S28 : ℝ) ≤ (v : ℝ) / (S28 : ℝ) := by
              rwa [mul_div_assoc]
            exact (div_le_div_iff_of_pos_right S28_real_pos).mp h1'
          have hcdR : (v : ℝ) * (S28 : ℝ) ≤ (ceilDiv (v * S28) b.survLo18 : ℝ) * (b.survLo18 : ℝ) := by
            exact_mod_cast self_le_ceilDiv_mul (v * S28) hbv.hSurvPos
          rw [le_div_iff₀ S28_real_pos]
          have hm1 : x * (S28 : ℝ) * (b.survLo18 : ℝ) ≤ (v : ℝ) * (S28 : ℝ) :=
            (mul_le_mul_of_nonneg_right h2 S28_real_pos.le).trans_eq' (by ring)
          nlinarith only [hm1, hcdR, hsurv_pos]
        have hnext_nn := rosserExpectedGap_nonneg (g := g) (allPrimesOfBins stepInv start) (fun q hq => by
          have h3 := (allPrimesOfBins_primes3 hq).2
          have h3R : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h3
          exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
        refine ih (start + 1) _ (by lia) (by lia) (by simp [hraw.1]) (by simp [hraw.2.1]) ?_ ?_
        · intro k hk
          simp only [Nat.add_sub_cancel]
          have hlt : k < (addGapBin18.loopR st start 1 coeffs.tail st).1.length := by rw [hraw.1]; lia
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, ← List.getD_eq_getElem _ _ hlt]
          have hb1 := hblk.1 k hk
          rw [← hall_eq, hS_eq] at hb1
          exact hdiv_step _ _ (hnext_nn.1 k) (hraw.2.2.1 k hk).1 (hb1.trans (hraw.2.2.1 k hk).2)
        · intro k hk
          simp only [Nat.add_sub_cancel]
          have hlt : k < (addGapBin18.loopR st start 1 coeffs.tail st).2.length := by rw [hraw.2.1]; lia
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, ← List.getD_eq_getElem _ _ hlt]
          have hb2 := hblk.2 k hk
          rw [← hall_eq, hS_eq] at hb2
          exact hdiv_step _ _ (hnext_nn.2 k) (hraw.2.2.2 k hk).1 (hb2.trans (hraw.2.2.2 k hk).2)
  have hinit1 : ∀ k ≤ cap, 0 ≤ (List.replicate (cap + 1) (0 : ℤ)).getD k 0 ∧
      (rosserExpectedGap g (allPrimesOfBins stepInv 0)).1 k ≤
        ((List.replicate (cap + 1) (0 : ℤ)).getD k 0 : ℝ) / (S28 : ℝ) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simp; lia)]; simp [allPrimesOfBins, rosserExpectedGap]
  have hinit2 : ∀ k ≤ cap, 0 ≤ (List.replicate (cap + 1) (0 : ℤ)).getD k 0 ∧
      (rosserExpectedGap g (allPrimesOfBins stepInv 0)).2 k ≤
        ((List.replicate (cap + 1) (0 : ℤ)).getD k 0 : ℝ) / (S28 : ℝ) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simp; lia)]; simp [allPrimesOfBins, rosserExpectedGap]
  unfold runGapDp18
  dsimp only
  have hres := hgo zBin 1 (List.replicate (cap + 1) 0, List.replicate (cap + 1) 0)
    le_rfl (by lia) (by simp) (by simp) hinit1 hinit2
  refine ⟨hres.1, hres.2.1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hget_def _ k (by rw [hres.1]; lia)]; exact hres.2.2.1 k hk
  · rw [hget_def _ k (by rw [hres.2.1]; lia)]; exact hres.2.2.2 k hk

/-! ### Uniform-Cost Weighted & Support-Count Recurrences (`rosserWeightedCount`, `rosserWeightedDeg`, `runCountDp18`, `runFoldedDp18`) -/

/-- Generalized Rosser weighted support-count functional seeded by `(b0, b1)` on tail primes. -/
def rosserWeightedCount (b0 b1 : ℕ → ℝ) : Bool → ℕ → List (ℕ × ℕ) → ℝ
  | false, k, [] => b0 k
  | true, k, [] => b1 k
  | false, k, (_, cost) :: rest =>
    rosserWeightedCount b0 b1 false k rest +
      if cost ≤ k ∧ 3 * cost < k then rosserWeightedCount b0 b1 true (k - cost) rest else 0
  | true, k, (_, cost) :: rest =>
    rosserWeightedCount b0 b1 true k rest +
      if cost ≤ k then rosserWeightedCount b0 b1 false (k - cost) rest else 0

/-- Generalized Rosser weighted degree-moment functional seeded by `(b0, b1, d0, d1)` on tail primes. -/
def rosserWeightedDeg (b0 b1 d0 d1 : ℕ → ℝ) : Bool → ℕ → List (ℕ × ℕ) → ℝ
  | false, k, [] => d0 k
  | true, k, [] => d1 k
  | false, k, (_, cost) :: rest =>
    rosserWeightedDeg b0 b1 d0 d1 false k rest +
      if cost ≤ k ∧ 3 * cost < k then
        rosserWeightedDeg b0 b1 d0 d1 true (k - cost) rest +
          (cost : ℝ) * rosserWeightedCount b0 b1 true (k - cost) rest
      else 0
  | true, k, (_, cost) :: rest =>
    rosserWeightedDeg b0 b1 d0 d1 true k rest +
      if cost ≤ k then
        rosserWeightedDeg b0 b1 d0 d1 false (k - cost) rest +
          (cost : ℝ) * rosserWeightedCount b0 b1 false (k - cost) rest
      else 0

theorem rosserWeightedCount_one_eq_supportCount (side : Bool) (k : ℕ) (primes : List (ℕ × ℕ)) :
    rosserWeightedCount (fun _ => 1) (fun _ => 1) side k primes = (rosserSupportCount side k primes : ℝ) := by
  induction primes generalizing side k with
  | nil => cases side <;> simp [rosserWeightedCount, rosserSupportCount]
  | cons hd tl ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp only [rosserWeightedCount, rosserSupportCount, ih] <;> split_ifs <;> simp

theorem rosserWeightedCount_nonneg {b0 b1 : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b0 k) (hb1 : ∀ k, 0 ≤ b1 k)
    (side : Bool) (k : ℕ) (primes : List (ℕ × ℕ)) :
    0 ≤ rosserWeightedCount b0 b1 side k primes := by
  induction primes generalizing side k with
  | nil => cases side <;> [exact hb0 k; exact hb1 k]
  | cons hd tl ih =>
    cases side <;> simp only [rosserWeightedCount] <;>
    · apply add_nonneg (ih _ _)
      split_ifs <;> [exact ih _ _; exact le_rfl]

theorem rosserWeightedDeg_nonneg {b0 b1 d0 d1 : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b0 k) (hb1 : ∀ k, 0 ≤ b1 k)
    (hd0 : ∀ k, 0 ≤ d0 k) (hd1 : ∀ k, 0 ≤ d1 k)
    (side : Bool) (k : ℕ) (primes : List (ℕ × ℕ)) :
    0 ≤ rosserWeightedDeg b0 b1 d0 d1 side k primes := by
  induction primes generalizing side k with
  | nil => cases side <;> [exact hd0 k; exact hd1 k]
  | cons hd tl ih =>
    cases side <;> simp only [rosserWeightedDeg] <;>
    · apply add_nonneg (ih _ _)
      split_ifs
      · exact add_nonneg (ih _ _) (mul_nonneg (Nat.cast_nonneg _) (rosserWeightedCount_nonneg hb0 hb1 _ _ _))
      · exact le_rfl

theorem rosserWeighted_filter_le {b0 b1 d0 d1 : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b0 k) (hb1 : ∀ k, 0 ≤ b1 k)
    (hd0 : ∀ k, 0 ≤ d0 k) (hd1 : ∀ k, 0 ≤ d1 k)
    (P : ℕ × ℕ → Bool) (primes : List (ℕ × ℕ)) :
    ∀ side k,
      rosserWeightedCount b0 b1 side k (primes.filter P) ≤ rosserWeightedCount b0 b1 side k primes ∧
      rosserWeightedDeg b0 b1 d0 d1 side k (primes.filter P) ≤ rosserWeightedDeg b0 b1 d0 d1 side k primes := by
  induction primes with
  | nil => intro side k; exact ⟨le_rfl, le_rfl⟩
  | cons hd tl ih =>
    intro side k
    rcases hd with ⟨p, cost⟩
    cases hP : P (p, cost)
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih side k
      cases side <;> simp only [rosserWeightedCount, rosserWeightedDeg] <;> constructor
      · have hnn : 0 ≤ (if cost ≤ k ∧ 3 * cost < k then rosserWeightedCount b0 b1 true (k - cost) tl else 0) := by
          split_ifs <;> [exact rosserWeightedCount_nonneg hb0 hb1 _ _ _; exact le_rfl]
        linarith [hrec.1]
      · have hnn : 0 ≤ (if cost ≤ k ∧ 3 * cost < k then
            rosserWeightedDeg b0 b1 d0 d1 true (k - cost) tl + (cost : ℝ) * rosserWeightedCount b0 b1 true (k - cost) tl else 0) := by
          split_ifs
          · exact add_nonneg (rosserWeightedDeg_nonneg hb0 hb1 hd0 hd1 _ _ _)
              (mul_nonneg (Nat.cast_nonneg _) (rosserWeightedCount_nonneg hb0 hb1 _ _ _))
          · exact le_rfl
        linarith [hrec.2]
      · have hnn : 0 ≤ (if cost ≤ k then rosserWeightedCount b0 b1 false (k - cost) tl else 0) := by
          split_ifs <;> [exact rosserWeightedCount_nonneg hb0 hb1 _ _ _; exact le_rfl]
        linarith [hrec.1]
      · have hnn : 0 ≤ (if cost ≤ k then
            rosserWeightedDeg b0 b1 d0 d1 false (k - cost) tl + (cost : ℝ) * rosserWeightedCount b0 b1 false (k - cost) tl else 0) := by
          split_ifs
          · exact add_nonneg (rosserWeightedDeg_nonneg hb0 hb1 hd0 hd1 _ _ _)
              (mul_nonneg (Nat.cast_nonneg _) (rosserWeightedCount_nonneg hb0 hb1 _ _ _))
          · exact le_rfl
        linarith [hrec.2]
    · simp only [List.filter_cons, hP, ↓reduceIte]
      have hrec := ih side k
      cases side <;> simp only [rosserWeightedCount, rosserWeightedDeg] <;> constructor
      · split_ifs
        · linarith [hrec.1, (ih true (k - cost)).1]
        · linarith [hrec.1]
      · split_ifs
        · have hsub := ih true (k - cost)
          have hmul := mul_le_mul_of_nonneg_left hsub.1 (Nat.cast_nonneg (α := ℝ) cost)
          linarith [hrec.2, hsub.2]
        · linarith [hrec.2]
      · split_ifs
        · linarith [hrec.1, (ih false (k - cost)).1]
        · linarith [hrec.1]
      · split_ifs
        · have hsub := ih false (k - cost)
          have hmul := mul_le_mul_of_nonneg_left hsub.1 (Nat.cast_nonneg (α := ℝ) cost)
          linarith [hrec.2, hsub.2]
        · linarith [hrec.2]

/-- **Exact Uniform-Cost Binomial Block Identity** for `rosserWeightedCount` and `rosserWeightedDeg`! -/
theorem rosserWeighted_block_eq (b0 b1 d0 d1 : ℕ → ℝ) {cost : ℕ} (hcost : 0 < cost)
    (L rest : List (ℕ × ℕ)) (hL : ∀ q ∈ L, q.2 = cost) :
    let n := L.length
    (∀ k, rosserWeightedCount b0 b1 false k (L ++ rest) =
      rosserWeightedCount b0 b1 false k rest +
      ∑ r ∈ Finset.Icc 1 (k / cost), (Nat.choose n r : ℝ) *
        (if minCapOrd 0 r cost ≤ k then rosserWeightedCount b0 b1 (decide (r % 2 = 1)) (k - r * cost) rest else 0)) ∧
    (∀ k, rosserWeightedCount b0 b1 true k (L ++ rest) =
      rosserWeightedCount b0 b1 true k rest +
      ∑ r ∈ Finset.Icc 1 (k / cost), (Nat.choose n r : ℝ) *
        (if minCapOrd 1 r cost ≤ k then rosserWeightedCount b0 b1 (decide (r % 2 = 0)) (k - r * cost) rest else 0)) ∧
    (∀ k, rosserWeightedDeg b0 b1 d0 d1 false k (L ++ rest) =
      rosserWeightedDeg b0 b1 d0 d1 false k rest +
      ∑ r ∈ Finset.Icc 1 (k / cost), (Nat.choose n r : ℝ) *
        (if minCapOrd 0 r cost ≤ k then
          rosserWeightedDeg b0 b1 d0 d1 (decide (r % 2 = 1)) (k - r * cost) rest +
          ((r * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r % 2 = 1)) (k - r * cost) rest
         else 0)) ∧
    (∀ k, rosserWeightedDeg b0 b1 d0 d1 true k (L ++ rest) =
      rosserWeightedDeg b0 b1 d0 d1 true k rest +
      ∑ r ∈ Finset.Icc 1 (k / cost), (Nat.choose n r : ℝ) *
        (if minCapOrd 1 r cost ≤ k then
          rosserWeightedDeg b0 b1 d0 d1 (decide (r % 2 = 0)) (k - r * cost) rest +
          ((r * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r % 2 = 0)) (k - r * cost) rest
         else 0)) := by
  induction L with
  | nil =>
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    · simp only [List.nil_append, List.length_nil]
      have h0 : ∀ F : ℕ → ℝ, ∑ r ∈ Finset.Icc 1 (k / cost), (Nat.choose 0 r : ℝ) * F r = 0 := fun F =>
        Finset.sum_eq_zero fun r hr => by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [Nat.choose_eq_zero_of_lt (by lia)]; simp
      rw [h0]; simp
  | cons hd tl ih =>
    rcases hd with ⟨p, c⟩
    have hc : c = cost := hL (p, c) List.mem_cons_self
    subst c
    have hih := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    simp only [List.cons_append, List.length_cons]
    set n := tl.length
    have hpascal : ∀ (M : ℕ) (F : ℕ → ℝ),
        (∑ r ∈ Finset.Icc 1 M, (Nat.choose (n + 1) r : ℝ) * F r) =
        (∑ r ∈ Finset.Icc 1 M, (Nat.choose n r : ℝ) * F r) +
        (if 1 ≤ M then F 1 else 0) +
        (∑ r' ∈ Finset.Icc 1 (M - 1), (Nat.choose n r' : ℝ) * F (r' + 1)) := by
      intro M F
      have hterm : ∀ r ∈ Finset.Icc 1 M,
          (Nat.choose (n + 1) r : ℝ) * F r =
          (Nat.choose n r : ℝ) * F r + (Nat.choose n (r - 1) : ℝ) * F r := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by lia⟩
        rw [Nat.choose_succ_succ]; simp only [Nat.add_sub_cancel, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      cases M with
      | zero => simp
      | succ M' =>
        have hIcc : Finset.Icc 1 (M' + 1) = insert 1 (Finset.Icc 2 (M' + 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        nth_rw 2 [hIcc]
        rw [Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
        have hshift : ∑ r ∈ Finset.Icc 2 (M' + 1), (Nat.choose n (r - 1) : ℝ) * F r =
            ∑ r' ∈ Finset.Icc 1 M', (Nat.choose n r' : ℝ) * F (r' + 1) := by
          refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; lia
          · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
          · intro r' hr'; refine ⟨r' + 1, ?_, by lia⟩
            simp only [Finset.mem_coe, Finset.mem_Icc] at hr' ⊢; lia
          · intro r hr; simp only [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by lia]
        rw [hshift]; simp only [Nat.add_sub_cancel, show 1 ≤ M' + 1 by lia, ↓reduceIte]; ring
    have hkc_div : ∀ k, cost ≤ k → (k - cost) / cost = k / cost - 1 := fun k hck => by
      have : k = (k - cost) + cost := by lia
      conv_rhs => rw [this, Nat.add_div_right _ hcost]
      lia
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · -- Count, side = false
      rw [rosserWeightedCount, hih.1 k, hih.2.1 (k - cost),
        hpascal (k / cost) (fun r => if minCapOrd 0 r cost ≤ k then rosserWeightedCount b0 b1 (decide (r % 2 = 1)) (k - r * cost) rest else 0)]
      by_cases h3 : cost ≤ k ∧ 3 * cost < k
      · have h1le : 1 ≤ k / cost := (Nat.le_div_iff_mul_le hcost).mpr (by lia)
        have hmc1 : minCapOrd 0 1 cost ≤ k := by rw [minCapOrd_0_eq]; lia
        simp only [h3, and_self, h1le, hmc1, ↓reduceIte, Nat.one_mod, decide_true, one_mul, hkc_div k h3.1]
        have hsum_eq :
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 1 r' cost ≤ k - cost then rosserWeightedCount b0 b1 (decide (r' % 2 = 0)) (k - cost - r' * cost) rest else 0)) =
            ∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 0 (r' + 1) cost ≤ k then rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest else 0) := by
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          have hiff := minCapOrd_step_0 hr'1 hcost (k := k)
          have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
            rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
          have hpar : decide (r' % 2 = 0) = decide ((r' + 1) % 2 = 1) := by
            by_cases h : r' % 2 = 0 <;> simp [h] <;> lia
          congr 1; by_cases hm : minCapOrd 1 r' cost ≤ k - cost
          · simp [hm, hiff.mp ⟨h3.2, hm⟩, hsub, hpar]
          · have hm' : ¬ minCapOrd 0 (r' + 1) cost ≤ k := fun h => hm (hiff.mpr h).2
            simp [hm, hm']
        rw [hsum_eq]; ring
      · simp only [h3, ↓reduceIte, add_zero, Nat.one_mod, decide_true]
        have h0_1 : (if 1 ≤ k / cost then
            if minCapOrd 0 1 cost ≤ k then rosserWeightedCount b0 b1 true (k - 1 * cost) rest else 0 else 0) = 0 := by
          have : ¬ minCapOrd 0 1 cost ≤ k := by rw [minCapOrd_0_eq]; lia
          simp [this]
        have h0_s : (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
            (if minCapOrd 0 (r' + 1) cost ≤ k then rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest else 0)) = 0 :=
          Finset.sum_eq_zero fun r' _ => by
            have hnot : ¬ minCapOrd 0 (r' + 1) cost ≤ k := by
              rw [minCapOrd_0_eq]
              have := Nat.mul_le_mul_right cost (show 3 ≤ 2 * ((r' + 1 - 1) / 2) + 3 by lia)
              lia
            simp [hnot]
        rw [h0_1, h0_s]; ring
    · -- Count, side = true
      rw [rosserWeightedCount, hih.2.1 k, hih.1 (k - cost),
        hpascal (k / cost) (fun r => if minCapOrd 1 r cost ≤ k then rosserWeightedCount b0 b1 (decide (r % 2 = 0)) (k - r * cost) rest else 0)]
      by_cases hck : cost ≤ k
      · have h1le : 1 ≤ k / cost := (Nat.le_div_iff_mul_le hcost).mpr (by lia)
        have hmc1 : minCapOrd 1 1 cost ≤ k := by rw [minCapOrd_1_one]; exact hck
        simp only [hck, h1le, hmc1, ↓reduceIte, Nat.one_mod, one_mul, hkc_div k hck,
          show decide (1 = 0) = false by decide]
        have hsum_eq :
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 0 r' cost ≤ k - cost then rosserWeightedCount b0 b1 (decide (r' % 2 = 1)) (k - cost - r' * cost) rest else 0)) =
            ∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 1 (r' + 1) cost ≤ k then rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 0)) (k - (r' + 1) * cost) rest else 0) := by
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          have hiff := minCapOrd_step_1 hr'1 hcost (k := k)
          have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
            rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
          have hpar : decide (r' % 2 = 1) = decide ((r' + 1) % 2 = 0) := by
            by_cases h : r' % 2 = 1 <;> simp [h] <;> lia
          congr 1; by_cases hm : minCapOrd 0 r' cost ≤ k - cost
          · simp [hm, hiff.mp ⟨hck, hm⟩, hsub, hpar]
          · have hm' : ¬ minCapOrd 1 (r' + 1) cost ≤ k := fun h => hm (hiff.mpr h).2
            simp [hm, hm']
        rw [hsum_eq]; ring
      · have hdiv0 : k / cost = 0 := Nat.div_eq_of_lt (by lia)
        simp [hck, hdiv0]
    · -- Deg, side = false
      rw [rosserWeightedDeg, hih.2.2.1 k, hih.2.2.2 (k - cost), hih.2.1 (k - cost),
        hpascal (k / cost) (fun r => if minCapOrd 0 r cost ≤ k then
          rosserWeightedDeg b0 b1 d0 d1 (decide (r % 2 = 1)) (k - r * cost) rest +
          ((r * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r % 2 = 1)) (k - r * cost) rest else 0)]
      by_cases h3 : cost ≤ k ∧ 3 * cost < k
      · have h1le : 1 ≤ k / cost := (Nat.le_div_iff_mul_le hcost).mpr (by lia)
        have hmc1 : minCapOrd 0 1 cost ≤ k := by rw [minCapOrd_0_eq]; lia
        simp only [h3, and_self, h1le, hmc1, ↓reduceIte, Nat.one_mod, decide_true, one_mul, hkc_div k h3.1]
        rw [mul_add, Finset.mul_sum]
        have hsum_eq :
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 1 r' cost ≤ k - cost then
                rosserWeightedDeg b0 b1 d0 d1 (decide (r' % 2 = 0)) (k - cost - r' * cost) rest +
                ((r' * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r' % 2 = 0)) (k - cost - r' * cost) rest
               else 0)) +
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (cost : ℝ) * ((Nat.choose n r' : ℝ) *
              (if minCapOrd 1 r' cost ≤ k - cost then
                rosserWeightedCount b0 b1 (decide (r' % 2 = 0)) (k - cost - r' * cost) rest
               else 0))) =
            ∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 0 (r' + 1) cost ≤ k then
                rosserWeightedDeg b0 b1 d0 d1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest +
                (((r' + 1) * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest
               else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          have hiff := minCapOrd_step_0 hr'1 hcost (k := k)
          have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
            rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
          have hpar : decide (r' % 2 = 0) = decide ((r' + 1) % 2 = 1) := by
            by_cases h : r' % 2 = 0 <;> simp [h] <;> lia
          by_cases hm : minCapOrd 1 r' cost ≤ k - cost
          · simp only [hm, hiff.mp ⟨h3.2, hm⟩, hsub, hpar, ↓reduceIte]
            push_cast; ring
          · have hm' : ¬ minCapOrd 0 (r' + 1) cost ≤ k := fun h => hm (hiff.mpr h).2
            simp [hm, hm']
        linarith only [hsum_eq]
      · simp only [h3, ↓reduceIte, add_zero, Nat.one_mod, decide_true]
        have h0_1 : (if 1 ≤ k / cost then
            if minCapOrd 0 1 cost ≤ k then
              rosserWeightedDeg b0 b1 d0 d1 true (k - 1 * cost) rest +
              ((1 * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 true (k - 1 * cost) rest
            else 0 else 0) = 0 := by
          have : ¬ minCapOrd 0 1 cost ≤ k := by rw [minCapOrd_0_eq]; lia
          simp [this]
        have h0_s : (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
            (if minCapOrd 0 (r' + 1) cost ≤ k then
              rosserWeightedDeg b0 b1 d0 d1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest +
              (((r' + 1) * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 1)) (k - (r' + 1) * cost) rest
             else 0)) = 0 :=
          Finset.sum_eq_zero fun r' _ => by
            have hnot : ¬ minCapOrd 0 (r' + 1) cost ≤ k := by
              rw [minCapOrd_0_eq]
              have := Nat.mul_le_mul_right cost (show 3 ≤ 2 * ((r' + 1 - 1) / 2) + 3 by lia)
              lia
            simp [hnot]
        rw [h0_1, h0_s]; ring
    · -- Deg, side = true
      rw [rosserWeightedDeg, hih.2.2.2 k, hih.2.2.1 (k - cost), hih.1 (k - cost),
        hpascal (k / cost) (fun r => if minCapOrd 1 r cost ≤ k then
          rosserWeightedDeg b0 b1 d0 d1 (decide (r % 2 = 0)) (k - r * cost) rest +
          ((r * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r % 2 = 0)) (k - r * cost) rest else 0)]
      by_cases hck : cost ≤ k
      · have h1le : 1 ≤ k / cost := (Nat.le_div_iff_mul_le hcost).mpr (by lia)
        have hmc1 : minCapOrd 1 1 cost ≤ k := by rw [minCapOrd_1_one]; exact hck
        simp only [hck, h1le, hmc1, ↓reduceIte, Nat.one_mod, one_mul, hkc_div k hck,
          show decide (1 = 0) = false by decide]
        rw [mul_add, Finset.mul_sum]
        have hsum_eq :
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 0 r' cost ≤ k - cost then
                rosserWeightedDeg b0 b1 d0 d1 (decide (r' % 2 = 1)) (k - cost - r' * cost) rest +
                ((r' * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide (r' % 2 = 1)) (k - cost - r' * cost) rest
               else 0)) +
            (∑ r' ∈ Finset.Icc 1 (k / cost - 1), (cost : ℝ) * ((Nat.choose n r' : ℝ) *
              (if minCapOrd 0 r' cost ≤ k - cost then
                rosserWeightedCount b0 b1 (decide (r' % 2 = 1)) (k - cost - r' * cost) rest
               else 0))) =
            ∑ r' ∈ Finset.Icc 1 (k / cost - 1), (Nat.choose n r' : ℝ) *
              (if minCapOrd 1 (r' + 1) cost ≤ k then
                rosserWeightedDeg b0 b1 d0 d1 (decide ((r' + 1) % 2 = 0)) (k - (r' + 1) * cost) rest +
                (((r' + 1) * cost : ℕ) : ℝ) * rosserWeightedCount b0 b1 (decide ((r' + 1) % 2 = 0)) (k - (r' + 1) * cost) rest
               else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have hr'1 : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
          have hiff := minCapOrd_step_1 hr'1 hcost (k := k)
          have hsub : k - cost - r' * cost = k - (r' + 1) * cost := by
            rw [Nat.sub_sub, show cost + r' * cost = (r' + 1) * cost by ring]
          have hpar : decide (r' % 2 = 1) = decide ((r' + 1) % 2 = 0) := by
            by_cases h : r' % 2 = 1 <;> simp [h] <;> lia
          by_cases hm : minCapOrd 0 r' cost ≤ k - cost
          · simp only [hm, hiff.mp ⟨hck, hm⟩, hsub, hpar, ↓reduceIte]
            push_cast; ring
          · have hm' : ¬ minCapOrd 1 (r' + 1) cost ≤ k := fun h => hm (hiff.mpr h).2
            simp [hm, hm']
        linarith only [hsum_eq]
      · have hdiv0 : k / cost = 0 := Nat.div_eq_of_lt (by lia)
        simp [hck, hdiv0]

private theorem updCountRow18_getD (coeff : SciHi18) (kStart shift : ℕ)
    (cur old : List SciHi18) (hsh : shift ≤ kStart) (hlen : cur.length = old.length) :
    (updCountRow18 coeff kStart shift cur old).length = cur.length ∧
    ∀ k < cur.length,
      (updCountRow18 coeff kStart shift cur old).getD k SciHi18.zero =
        if kStart ≤ k then SciHi18.add (cur.getD k SciHi18.zero) (SciHi18.mul coeff (old.getD (k - shift) SciHi18.zero))
        else cur.getD k SciHi18.zero := by
  unfold updCountRow18
  by_cases hskip : kStart ≥ cur.length
  · simp only [hskip, ↓reduceIte, true_and]
    intro k hk
    have hnot : ¬ kStart ≤ k := by lia
    simp [hnot]
  · simp only [hskip, ↓reduceIte]
    have hgo : ∀ (k0 : ℕ) (curL oldS : List SciHi18),
        curL = cur.drop k0 →
        oldS = old.drop (if k0 ≤ kStart then kStart - shift else k0 - shift) →
        (updCountRow18.go coeff kStart k0 curL oldS).length = curL.length ∧
        ∀ t < curL.length,
          (updCountRow18.go coeff kStart k0 curL oldS).getD t SciHi18.zero =
            if kStart ≤ k0 + t then
              SciHi18.add (cur.getD (k0 + t) SciHi18.zero) (SciHi18.mul coeff (old.getD (k0 + t - shift) SciHi18.zero))
            else cur.getD (k0 + t) SciHi18.zero := by
      intro k0 curL
      induction curL generalizing k0 with
      | nil => intro _ _ _; exact ⟨rfl, fun _ ht => by simp at ht⟩
      | cons c cs ih =>
        intro oldS hcurL holdS
        unfold updCountRow18.go
        have hk0_lt : k0 < cur.length := by
          have := congrArg List.length hcurL; simp only [List.length_cons, List.length_drop] at this; lia
        have hc_eq : c = cur.getD k0 SciHi18.zero := by
          have h1 : (cur.drop k0)[0]? = some c := by rw [← hcurL]; rfl
          rw [List.getElem?_drop, Nat.add_zero] at h1
          rw [List.getD_eq_getElem?_getD, h1]; rfl
        have hcs_eq : cs = cur.drop (k0 + 1) := by
          have := congrArg List.tail hcurL; simpa [List.tail_drop] using this
        by_cases hks : kStart ≤ k0
        · simp only [hks, ↓reduceIte]
          have hdrop_eq : oldS = old.drop (k0 - shift) := by
            by_cases heq : k0 = kStart
            · subst heq; simpa using holdS
            · have hlt : ¬ k0 ≤ kStart := by lia
              simpa [hlt] using holdS
          cases oldS with
          | nil =>
            exfalso
            have := congrArg List.length hdrop_eq
            simp only [List.length_nil, List.length_drop] at this; lia
          | cons o os =>
            have ho_eq : o = old.getD (k0 - shift) SciHi18.zero := by
              have h1 : (old.drop (k0 - shift))[0]? = some o := by rw [← hdrop_eq]; rfl
              rw [List.getElem?_drop, Nat.add_zero] at h1
              rw [List.getD_eq_getElem?_getD, h1]; rfl
            have hos_eq : os = old.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
              have hnot : ¬ k0 + 1 ≤ kStart := by lia
              simp only [hnot, ↓reduceIte]
              have htail := congrArg List.tail hdrop_eq
              simp only [List.tail_cons, List.tail_drop] at htail
              rw [show k0 - shift + 1 = k0 + 1 - shift by lia] at htail
              exact htail
            have hrec := ih (k0 + 1) os hcs_eq hos_eq
            refine ⟨by simp [hrec.1], fun t ht => ?_⟩
            cases t with
            | zero => simp [hc_eq, ho_eq, hks]
            | succ t' =>
              simp only [List.getD_cons_succ]
              have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
              rw [hidx]; exact hrec.2 t' (by simp at ht; lia)
        · simp only [hks, ↓reduceIte]
          have hos_eq : oldS = old.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
            have hle1 : k0 ≤ kStart := by lia
            have hle2 : k0 + 1 ≤ kStart := by lia
            simpa [hle1, hle2] using holdS
          have hrec := ih (k0 + 1) oldS hcs_eq hos_eq
          refine ⟨by simp [hrec.1], fun t ht => ?_⟩
          cases t with
          | zero => simp [hc_eq, hks]
          | succ t' =>
            simp only [List.getD_cons_succ]
            have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
            rw [hidx]; exact hrec.2 t' (by simp at ht; lia)
    simpa using hgo 0 cur (old.drop (kStart - shift)) (by simp) (by simp)

set_option maxHeartbeats 800000 in
/-- **Plain Support-Count DP Soundness (`runCountDp18_sound`)**:
    for all `stepInv > 0`, `zBin`, `cap`, and valid `bins18` on `1 .. zBin`,
    `(runCountDp18 bins18 zBin cap).1/.2` upper-bound `rosserSupportCount false/true k (allPrimesOfBins stepInv zBin)`
    for EVERY `k ≤ cap`! -/
theorem runCountDp18_sound {stepInv zBin cap : ℕ} {bins18 : ℕ → PrimeBin18}
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    let res := runCountDp18 bins18 zBin cap
    res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv zBin) : ℝ)
      (res.1.getD k SciHi18.zero)) ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv zBin) : ℝ)
      (res.2.getD k SciHi18.zero)) := by
  have hgo : ∀ (rem start : ℕ) (st : List SciHi18 × List SciHi18),
      1 ≤ start → start + rem = zBin + 1 →
      st.1.length = cap + 1 → st.2.length = cap + 1 →
      (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv (start - 1)) : ℝ)
        (st.1.getD k SciHi18.zero)) →
      (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv (start - 1)) : ℝ)
        (st.2.getD k SciHi18.zero)) →
      let out := runCountDp18.go bins18 rem start st
      out.1.length = cap + 1 ∧ out.2.length = cap + 1 ∧
      (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv zBin) : ℝ)
        (out.1.getD k SciHi18.zero)) ∧
      (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv zBin) : ℝ)
        (out.2.getD k SciHi18.zero)) := by
    intro rem
    induction rem with
    | zero =>
      intro start st _ hst hlen1 hlen2 h1 h2
      have hsub : start - 1 = zBin := by lia
      rw [hsub] at h1 h2
      exact ⟨hlen1, hlen2, h1, h2⟩
    | succ rem' ih =>
      intro start st hst1 hst hlen1 hlen2 hinv1 hinv2
      unfold runCountDp18.go
      have hst_le : start ≤ zBin := by lia
      have hst_pos : 0 < start := by lia
      have hbv := hb start hst1 hst_le
      set b := bins18 start
      set L := binPrimeList stepInv start
      have hL_len : L.length = (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)).card := by
        unfold L binPrimeList; rw [List.length_map, Finset.length_sort]
      have hall_eq : allPrimesOfBins stepInv start = L ++ allPrimesOfBins stepInv (start - 1) := by
        cases start with | zero => lia | succ _ => rfl
      have hblk := rosserWeighted_block_eq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        hst_pos L (allPrimesOfBins stepInv (start - 1)) (fun q hq => (mem_binPrimeList_iff.mp hq).2)
      unfold addCountBin18
      have hne0 : (start == 0) = false := beq_false_of_ne hst_pos.ne'
      have hneE : st.1.isEmpty = false := by cases hs : st.1 <;> simp [hs] at hlen1 ⊢
      simp only [hne0, hneE, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlen1, Nat.add_sub_cancel]
      set rMax := cap / start
      by_cases hr0 : rMax = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        refine ih (start + 1) st (by lia) (by lia) hlen1 hlen2 ?_ ?_
        · intro k hk
          simp only [Nat.add_sub_cancel, hall_eq, ← rosserWeightedCount_one_eq_supportCount, hblk.1 k]
          have hkd : k / start = 0 := Nat.eq_zero_of_le_zero (by have := Nat.div_le_div_right (c := start) hk; lia)
          simpa [hkd, rosserWeightedCount_one_eq_supportCount] using hinv1 k hk
        · intro k hk
          simp only [Nat.add_sub_cancel, hall_eq, ← rosserWeightedCount_one_eq_supportCount, hblk.2.1 k]
          have hkd : k / start = 0 := Nat.eq_zero_of_le_zero (by have := Nat.div_le_div_right (c := start) hk; lia)
          simpa [hkd, rosserWeightedCount_one_eq_supportCount] using hinv2 k hk
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
        set coeffs := binCountCoeffs18 b rMax
        -- Length of `coeffs` is `≤ rMax`, and if `coeffs.length < r ≤ rMax` then `Nat.choose L.length r = 0`!
        have hclen : coeffs.length ≤ rMax ∧
            (∀ i < coeffs.length, SciHi18.MemUpper ((Nat.choose L.length (i + 1) : ℕ) : ℝ) (coeffs.getD i SciHi18.zero)) ∧
            (∀ r, coeffs.length < r → r ≤ rMax → Nat.choose L.length r = 0) := by
          have hmem : ∀ r, 1 ≤ r → r ≤ rMax →
              SciHi18.MemUpper ((Nat.choose L.length r : ℕ) : ℝ) (coeffs.getD (r - 1) SciHi18.zero) := fun r hr1 hr2 => by
            rw [hL_len]; exact binCountCoeffs18_sound hbv r hr1 hr2
          have hlen_le : coeffs.length ≤ rMax := binCountCoeffs18_length_le b rMax
          refine ⟨hlen_le, fun i hi => by simpa using hmem (i + 1) (by lia) (by lia), fun r hgt hr2 => ?_⟩
          have hm := hmem r (by lia) hr2
          rw [List.getD_eq_default _ _ (by lia)] at hm
          have h0 : ((Nat.choose L.length r : ℕ) : ℝ) ≤ 0 := by simpa [SciHi18.val, SciHi18.zero] using hm.2
          exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
        set Lc := coeffs.length
        have hloop : ∀ (r0 : ℕ) (cs : List SciHi18) (cur : List SciHi18 × List SciHi18),
            1 ≤ r0 → r0 + cs.length = Lc + 1 →
            (∀ i < cs.length, SciHi18.MemUpper ((Nat.choose L.length (r0 + i) : ℕ) : ℝ) (cs.getD i SciHi18.zero)) →
            cur.1.length = cap + 1 → cur.2.length = cap + 1 →
            (∀ k ≤ cap, SciHi18.MemUpper
              ((rosserSupportCount false k (allPrimesOfBins stepInv (start - 1)) : ℝ) +
                ∑ r ∈ Finset.Ico 1 r0, (Nat.choose L.length r : ℝ) *
                  (if minCapOrd 0 r start ≤ k then (rosserSupportCount (decide (r % 2 = 1)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0))
              (cur.1.getD k SciHi18.zero)) →
            (∀ k ≤ cap, SciHi18.MemUpper
              ((rosserSupportCount true k (allPrimesOfBins stepInv (start - 1)) : ℝ) +
                ∑ r ∈ Finset.Ico 1 r0, (Nat.choose L.length r : ℝ) *
                  (if minCapOrd 1 r start ≤ k then (rosserSupportCount (decide (r % 2 = 0)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0))
              (cur.2.getD k SciHi18.zero)) →
            let out := addCountBin18.loopR st start r0 cs cur
            out.1.length = cap + 1 ∧ out.2.length = cap + 1 ∧
            (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv start) : ℝ)
              (out.1.getD k SciHi18.zero)) ∧
            (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv start) : ℝ)
              (out.2.getD k SciHi18.zero)) := by
          intro r0 cs
          induction cs generalizing r0 with
          | nil =>
            intro cur _ hr0 _ hc1 hc2 h1 h2
            have hr_eq : r0 = Lc + 1 := by simp at hr0; lia
            refine ⟨hc1, hc2, fun k hk => ?_, fun k hk => ?_⟩
            · have hk_le : k / start ≤ rMax := Nat.div_le_div_right hk
              obtain ⟨hm, hv⟩ := h1 k hk
              refine ⟨hm, le_trans ?_ hv⟩
              rw [hall_eq, ← rosserWeightedCount_one_eq_supportCount, hblk.1 k]
              simp only [rosserWeightedCount_one_eq_supportCount]
              have hsum_le :
                  (∑ r ∈ Finset.Icc 1 (k / start), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 0 r start ≤ k then (rosserSupportCount (decide (r % 2 = 1)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0)) ≤
                  ∑ r ∈ Finset.Ico 1 r0, (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 0 r start ≤ k then (rosserSupportCount (decide (r % 2 = 1)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) := by
                have hsplit : ∑ r ∈ Finset.Icc 1 (k / start), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 0 r start ≤ k then (rosserSupportCount (decide (r % 2 = 1)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) =
                    ∑ r ∈ Finset.Icc 1 (min (k / start) Lc), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 0 r start ≤ k then (rosserSupportCount (decide (r % 2 = 1)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) := by
                  symm
                  refine Finset.sum_subset (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; lia) fun r hr hnot => ?_
                  simp only [Finset.mem_Icc] at hr hnot
                  rw [hclen.2.2 r (by lia) (by lia)]; simp
                rw [hsplit]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; lia)
                  fun r _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
              linarith
            · have hk_le : k / start ≤ rMax := Nat.div_le_div_right hk
              obtain ⟨hm, hv⟩ := h2 k hk
              refine ⟨hm, le_trans ?_ hv⟩
              rw [hall_eq, ← rosserWeightedCount_one_eq_supportCount, hblk.2.1 k]
              simp only [rosserWeightedCount_one_eq_supportCount]
              have hsum_le :
                  (∑ r ∈ Finset.Icc 1 (k / start), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 1 r start ≤ k then (rosserSupportCount (decide (r % 2 = 0)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0)) ≤
                  ∑ r ∈ Finset.Ico 1 r0, (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 1 r start ≤ k then (rosserSupportCount (decide (r % 2 = 0)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) := by
                have hsplit : ∑ r ∈ Finset.Icc 1 (k / start), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 1 r start ≤ k then (rosserSupportCount (decide (r % 2 = 0)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) =
                    ∑ r ∈ Finset.Icc 1 (min (k / start) Lc), (Nat.choose L.length r : ℝ) *
                    (if minCapOrd 1 r start ≤ k then (rosserSupportCount (decide (r % 2 = 0)) (k - r * start) (allPrimesOfBins stepInv (start - 1)) : ℝ) else 0) := by
                  symm
                  refine Finset.sum_subset (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; lia) fun r hr hnot => ?_
                  simp only [Finset.mem_Icc] at hr hnot
                  rw [hclen.2.2 r (by lia) (by lia)]; simp
                rw [hsplit]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; lia)
                  fun r _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
              linarith
          | cons ch rest ihc =>
            intro cur hr0 hrlen hcs hc1 hc2 h1 h2
            unfold addCountBin18.loopR
            have hch_mem : SciHi18.MemUpper ((Nat.choose L.length r0 : ℕ) : ℝ) ch := by
              have := hcs 0 (by simp); simpa using this
            set sh := r0 * start
            set old0 := if r0 % 2 == 1 then st.2 else st.1
            set old1 := if r0 % 2 == 1 then st.1 else st.2
            have hold0_len : cur.1.length = old0.length := by dsimp [old0]; split_ifs <;> lia
            have hold1_len : cur.2.length = old1.length := by dsimp [old1]; split_ifs <;> lia
            have hup0 := updCountRow18_getD ch (minCapOrd 0 r0 start) sh cur.1 old0 (minCapOrd_ge_mul 0 r0 start hr0) hold0_len
            have hup1 := updCountRow18_getD ch (minCapOrd 1 r0 start) sh cur.2 old1 (minCapOrd_ge_mul 1 r0 start hr0) hold1_len
            have hIco_succ : Finset.Ico 1 (r0 + 1) = insert r0 (Finset.Ico 1 r0) := by
              ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
            refine ihc (r0 + 1) _ (by lia) (by simp at hrlen; lia)
              (fun i hi => by have := hcs (i + 1) (by simp; lia); simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
              (by simpa [hc1] using hup0.1) (by simpa [hc2] using hup1.1) ?_ ?_
            · intro k hk
              rw [hup0.2 k (by lia), hIco_succ, Finset.sum_insert (by simp)]
              by_cases hmk : minCapOrd 0 r0 start ≤ k
              · simp only [hmk, ↓reduceIte]
                have hold_mem : SciHi18.MemUpper
                    (rosserSupportCount (decide (r0 % 2 = 1)) (k - sh) (allPrimesOfBins stepInv (start - 1)) : ℝ)
                    (old0.getD (k - sh) SciHi18.zero) := by
                  by_cases hp : r0 % 2 = 1
                  · simpa [old0, hp] using hinv2 (k - sh) ((Nat.sub_le k sh).trans hk)
                  · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
                    simpa [old0, hp, hpf] using hinv1 (k - sh) ((Nat.sub_le k sh).trans hk)
                have hmul := SciHi18.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) hch_mem hold_mem
                have hsum := SciHi18.add_mem
                  (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)))
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h1 k hk) hmul
                simpa [sh, add_assoc, add_comm, add_left_comm] using hsum
              · simp only [hmk, ↓reduceIte, mul_zero, zero_add]; exact h1 k hk
            · intro k hk
              rw [hup1.2 k (by lia), hIco_succ, Finset.sum_insert (by simp)]
              by_cases hmk : minCapOrd 1 r0 start ≤ k
              · simp only [hmk, ↓reduceIte]
                have hold_mem : SciHi18.MemUpper
                    (rosserSupportCount (decide (r0 % 2 = 0)) (k - sh) (allPrimesOfBins stepInv (start - 1)) : ℝ)
                    (old1.getD (k - sh) SciHi18.zero) := by
                  by_cases hp : r0 % 2 = 1
                  · have hp0 : ¬ r0 % 2 = 0 := by lia
                    simpa [old1, hp, hp0] using hinv1 (k - sh) ((Nat.sub_le k sh).trans hk)
                  · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
                    have hp0 : r0 % 2 = 0 := by lia
                    simpa [old1, hpf, hp0] using hinv2 (k - sh) ((Nat.sub_le k sh).trans hk)
                have hmul := SciHi18.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) hch_mem hold_mem
                have hsum := SciHi18.add_mem
                  (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)))
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h2 k hk) hmul
                simpa [sh, add_assoc, add_comm, add_left_comm] using hsum
              · simp only [hmk, ↓reduceIte, mul_zero, zero_add]; exact h2 k hk
        have hout := hloop 1 coeffs st le_rfl (by lia)
          (fun i hi => by simpa [Nat.add_comm] using hclen.2.1 i hi) hlen1 hlen2
          (by simpa using hinv1) (by simpa using hinv2)
        exact ih (start + 1) _ (by lia) (by lia) hout.1 hout.2.1
          (by simpa [Nat.add_sub_cancel] using hout.2.2.1)
          (by simpa [Nat.add_sub_cancel] using hout.2.2.2)
  have hinit1 : ∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv 0) : ℝ)
      ((List.replicate (cap + 1) SciHi18.one).getD k SciHi18.zero) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp; lia)]
    simpa [allPrimesOfBins, rosserSupportCount] using SciHi18.one_mem
  have hinit2 : ∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv 0) : ℝ)
      ((List.replicate (cap + 1) SciHi18.one).getD k SciHi18.zero) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp; lia)]
    simpa [allPrimesOfBins, rosserSupportCount] using SciHi18.one_mem
  exact hgo zBin 1 (List.replicate (cap + 1) SciHi18.one, List.replicate (cap + 1) SciHi18.one)
    le_rfl (by lia) (by simp) (by simp) hinit1 hinit2

/-- Canonical tail prime list for bins `headBins + 1 .. zBin` (`allPrimesOfBins stepInv zBin = tail ++ head`). -/
noncomputable def tailPrimesOfBins (stepInv headBins : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 =>
    if j + 1 ≤ headBins then []
    else binPrimeList stepInv (j + 1) ++ tailPrimesOfBins stepInv headBins j

theorem allPrimesOfBins_eq_tail_append_head (stepInv headBins zBin : ℕ) (h : headBins ≤ zBin) :
    allPrimesOfBins stepInv zBin =
      tailPrimesOfBins stepInv headBins zBin ++ allPrimesOfBins stepInv headBins := by
  induction zBin with
  | zero =>
    have h0 : headBins = 0 := by lia
    subst h0; simp [tailPrimesOfBins]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [tailPrimesOfBins]
    · have hnot : ¬ k + 1 ≤ headBins := by lia
      simp only [allPrimesOfBins, tailPrimesOfBins, hnot, ↓reduceIte, List.append_assoc, ih (by lia)]

private theorem updWeightedRow18_getD (coeff : SciHi18) (kStart shift : ℕ) (trackDeg : Bool)
    (curB curD oldB oldD : List SciHi18) (hsh : shift ≤ kStart)
    (hl1 : curB.length = curD.length) (hl2 : curB.length = oldB.length) (hl3 : curB.length = oldD.length) :
    let res := updWeightedRow18 coeff kStart shift trackDeg curB curD oldB oldD
    res.1.length = curB.length ∧ res.2.length = curB.length ∧
    ∀ k < curB.length,
      res.1.getD k SciHi18.zero =
        (if kStart ≤ k then SciHi18.add (curB.getD k SciHi18.zero) (SciHi18.mul coeff (oldB.getD (k - shift) SciHi18.zero))
         else curB.getD k SciHi18.zero) ∧
      res.2.getD k SciHi18.zero =
        (if kStart ≤ k ∧ trackDeg = true then
           SciHi18.add (curD.getD k SciHi18.zero)
             (SciHi18.mul coeff (SciHi18.add (oldD.getD (k - shift) SciHi18.zero)
               (SciHi18.mulNat shift (oldB.getD (k - shift) SciHi18.zero))))
         else curD.getD k SciHi18.zero) := by
  unfold updWeightedRow18
  by_cases hskip : kStart ≥ curB.length
  · simp only [hskip, ↓reduceIte, true_and]
    refine ⟨hl1.symm, fun k hk => ?_⟩
    have hnot : ¬ kStart ≤ k := by lia
    simp [hnot]
  · simp only [hskip, ↓reduceIte]
    have hgo : ∀ (k0 : ℕ) (cB cD oB oD : List SciHi18),
        cB = curB.drop k0 → cD = curD.drop k0 →
        oB = oldB.drop (if k0 ≤ kStart then kStart - shift else k0 - shift) →
        oD = oldD.drop (if k0 ≤ kStart then kStart - shift else k0 - shift) →
        let out := updWeightedRow18.go coeff kStart shift trackDeg k0 cB cD oB oD
        out.1.length = cB.length ∧ out.2.length = cB.length ∧
        ∀ t < cB.length,
          out.1.getD t SciHi18.zero =
            (if kStart ≤ k0 + t then
              SciHi18.add (curB.getD (k0 + t) SciHi18.zero) (SciHi18.mul coeff (oldB.getD (k0 + t - shift) SciHi18.zero))
             else curB.getD (k0 + t) SciHi18.zero) ∧
          out.2.getD t SciHi18.zero =
            (if kStart ≤ k0 + t ∧ trackDeg = true then
              SciHi18.add (curD.getD (k0 + t) SciHi18.zero)
                (SciHi18.mul coeff (SciHi18.add (oldD.getD (k0 + t - shift) SciHi18.zero)
                  (SciHi18.mulNat shift (oldB.getD (k0 + t - shift) SciHi18.zero))))
             else curD.getD (k0 + t) SciHi18.zero) := by
      intro k0 cB
      induction cB generalizing k0 with
      | nil => intro cD oB oD _ _ _ _; exact ⟨rfl, rfl, fun _ ht => by simp at ht⟩
      | cons b bs ih =>
        intro cD oB oD hcB hcD hoB hoD
        have hk0_lt : k0 < curB.length := by
          have := congrArg List.length hcB; simp only [List.length_cons, List.length_drop] at this; lia
        cases cD with
        | nil =>
          exfalso; have := congrArg List.length hcD; simp only [List.length_nil, List.length_drop] at this; lia
        | cons d ds =>
          unfold updWeightedRow18.go
          have hb_eq : b = curB.getD k0 SciHi18.zero := by
            have h1 : (curB.drop k0)[0]? = some b := by rw [← hcB]; rfl
            rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
          have hd_eq : d = curD.getD k0 SciHi18.zero := by
            have h1 : (curD.drop k0)[0]? = some d := by rw [← hcD]; rfl
            rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
          have hbs_eq : bs = curB.drop (k0 + 1) := by have := congrArg List.tail hcB; simpa [List.tail_drop] using this
          have hds_eq : ds = curD.drop (k0 + 1) := by have := congrArg List.tail hcD; simpa [List.tail_drop] using this
          by_cases hks : kStart ≤ k0
          · simp only [hks, ↓reduceIte]
            have hoB_eq : oB = oldB.drop (k0 - shift) := by
              by_cases heq : k0 = kStart
              · subst heq; simpa using hoB
              · simpa [show ¬ k0 ≤ kStart by lia] using hoB
            have hoD_eq : oD = oldD.drop (k0 - shift) := by
              by_cases heq : k0 = kStart
              · subst heq; simpa using hoD
              · simpa [show ¬ k0 ≤ kStart by lia] using hoD
            cases oB with
            | nil =>
              exfalso; have := congrArg List.length hoB_eq; simp only [List.length_nil, List.length_drop] at this; lia
            | cons ob obs =>
              cases oD with
              | nil =>
                exfalso; have := congrArg List.length hoD_eq; simp only [List.length_nil, List.length_drop] at this; lia
              | cons od ods =>
                have hob_eq : ob = oldB.getD (k0 - shift) SciHi18.zero := by
                  have h1 : (oldB.drop (k0 - shift))[0]? = some ob := by rw [← hoB_eq]; rfl
                  rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
                have hod_eq : od = oldD.getD (k0 - shift) SciHi18.zero := by
                  have h1 : (oldD.drop (k0 - shift))[0]? = some od := by rw [← hoD_eq]; rfl
                  rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
                have hobs_eq : obs = oldB.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
                  simp only [show ¬ k0 + 1 ≤ kStart by lia, ↓reduceIte]
                  have htail := congrArg List.tail hoB_eq
                  simp only [List.tail_cons, List.tail_drop] at htail
                  rw [show k0 - shift + 1 = k0 + 1 - shift by lia] at htail; exact htail
                have hods_eq : ods = oldD.drop (if k0 + 1 ≤ kStart then kStart - shift else k0 + 1 - shift) := by
                  simp only [show ¬ k0 + 1 ≤ kStart by lia, ↓reduceIte]
                  have htail := congrArg List.tail hoD_eq
                  simp only [List.tail_cons, List.tail_drop] at htail
                  rw [show k0 - shift + 1 = k0 + 1 - shift by lia] at htail; exact htail
                have hrec := ih (k0 + 1) ds obs ods hbs_eq hds_eq hobs_eq hods_eq
                refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun t ht => ?_⟩
                cases t with
                | zero =>
                  cases trackDeg <;> simp [hb_eq, hd_eq, hob_eq, hod_eq, hks]
                | succ t' =>
                  simp only [List.getD_cons_succ]
                  have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
                  rw [hidx]; exact hrec.2.2 t' (by simp at ht; lia)
          · simp only [hks, ↓reduceIte]
            have hle1 : k0 ≤ kStart := by lia
            have hle2 : k0 + 1 ≤ kStart := by lia
            have hrec := ih (k0 + 1) ds oB oD hbs_eq hds_eq
              (by simpa [hle1, hle2] using hoB) (by simpa [hle1, hle2] using hoD)
            refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun t ht => ?_⟩
            cases t with
            | zero => simp [hb_eq, hd_eq, hks]
            | succ t' =>
              simp only [List.getD_cons_succ]
              have hidx : k0 + (t' + 1) = (k0 + 1) + t' := by lia
              rw [hidx]; exact hrec.2.2 t' (by simp at ht; lia)
    simpa using hgo 0 curB curD (oldB.drop (kStart - shift)) (oldD.drop (kStart - shift))
      (by simp) (by simp) (by simp) (by simp)

/-- Soundness of `seedFromHeadProfile`: pads/clamps a certified head-profile table to `cap + 1` entries. -/
theorem seedFromHeadProfile_sound (prof : List (ℤ × ℤ)) (profExp : ℤ) (cap : ℕ)
    (b d : ℕ → ℝ) (hb_nn : ∀ k, 0 ≤ b k) (hd_nn : ∀ k, 0 ≤ d k)
    (hprof : ∀ k ≤ cap,
      ∃ pr : ℤ × ℤ, pr = (if k < prof.length then prof.getD k (0, 0) else prof.getLastD (0, 0)) ∧
        0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
        b k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ profExp ∧
        d k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ profExp)
    (hne : prof ≠ []) :
    let res := seedFromHeadProfile prof profExp cap
    res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
    (∀ k ≤ cap, SciHi18.MemUpper (b k) (res.1.getD k SciHi18.zero)) ∧
    (∀ k ≤ cap, SciHi18.MemUpper (d k) (res.2.getD k SciHi18.zero)) := by
  cases prof with
  | nil => exact absurd rfl hne
  | cons first rest =>
    unfold seedFromHeadProfile
    have hgo : ∀ (rem idx : ℕ) (cur : List (ℤ × ℤ)) (last : ℤ × ℤ),
        idx + rem = cap + 1 →
        cur = (first :: rest).drop idx →
        (cur = [] → last = (first :: rest).getLastD (0, 0)) →
        let out := seedFromHeadProfile.go profExp rem cur last
        out.1.length = rem ∧ out.2.length = rem ∧
        ∀ t < rem,
          SciHi18.MemUpper (b (idx + t)) (out.1.getD t SciHi18.zero) ∧
          SciHi18.MemUpper (d (idx + t)) (out.2.getD t SciHi18.zero) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _; exact ⟨rfl, rfl, fun _ ht => by simp at ht⟩
      | succ rem' ih =>
        intro idx cur last hsum hcur hlast
        cases cur with
        | nil =>
          unfold seedFromHeadProfile.go
          have hge : (first :: rest).length ≤ idx := by
            have := congrArg List.length hcur; simp only [List.length_nil, List.length_drop] at this; lia
          have hlast_eq : last = (first :: rest).getLastD (0, 0) := hlast rfl
          have hrec := ih (idx + 1) [] last (by lia)
            (by symm; rw [List.drop_eq_nil_iff]; lia) (fun _ => hlast_eq)
          refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun t ht => ?_⟩
          cases t with
          | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero]
            obtain ⟨pr, hpr, hp1, hp2, hbp, hdp⟩ := hprof idx (by lia)
            have hnot : ¬ idx < (first :: rest).length := by lia
            simp only [hnot, ↓reduceIte, ← hlast_eq] at hpr
            rcases hpr with rfl
            exact ⟨SciHi18.normPos_mem (hb_nn idx) pr.1 profExp hbp,
                   SciHi18.normPos_mem (hd_nn idx) pr.2 profExp hdp⟩
          | succ t' =>
            simp only [List.getD_cons_succ]
            have hidx : idx + (t' + 1) = (idx + 1) + t' := by lia
            rw [hidx]; exact hrec.2.2 t' (by lia)
        | cons hd tl =>
          unfold seedFromHeadProfile.go
          have hlt : idx < (first :: rest).length := by
            have := congrArg List.length hcur
            simp only [List.length_drop] at this
            simp only [List.length_cons] at this ⊢
            lia
          have hhd_eq : hd = (first :: rest).getD idx (0, 0) := by
            have h1 : ((first :: rest).drop idx)[0]? = some hd := by rw [← hcur]; rfl
            rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
          have htl_eq : tl = (first :: rest).drop (idx + 1) := by
            have := congrArg List.tail hcur; simpa [List.tail_drop] using this
          have htl_last : tl = [] → hd = (first :: rest).getLastD (0, 0) := fun hnil => by
            have hlen_eq : idx + 1 = (first :: rest).length := by
              have := congrArg List.length htl_eq
              rw [hnil] at this
              simp only [List.length_nil, List.length_drop] at this
              simp only [List.length_cons] at hlt this ⊢
              lia
            have hglD : ∀ (a : ℤ × ℤ) (l : List (ℤ × ℤ)),
                (a :: l).getLastD (0, 0) = (a :: l).getLast (List.cons_ne_nil _ _) := by
              intro a l; induction l generalizing a with
              | nil => rfl
              | cons b bs ihg => exact ihg b
            rw [hhd_eq, List.getD_eq_getElem _ _ hlt, hglD first rest, List.getLast_eq_getElem]
            congr 1; lia
          have hrec := ih (idx + 1) tl hd (by lia) htl_eq htl_last
          refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun t ht => ?_⟩
          cases t with
          | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero]
            obtain ⟨pr, hpr, hp1, hp2, hbp, hdp⟩ := hprof idx (by lia)
            simp only [hlt, ↓reduceIte, ← hhd_eq] at hpr
            rcases hpr with rfl
            exact ⟨SciHi18.normPos_mem (hb_nn idx) pr.1 profExp hbp,
                   SciHi18.normPos_mem (hd_nn idx) pr.2 profExp hdp⟩
          | succ t' =>
            simp only [List.getD_cons_succ]
            have hidx : idx + (t' + 1) = (idx + 1) + t' := by lia
            rw [hidx]; exact hrec.2.2 t' (by lia)
    have h0 := hgo (cap + 1) 0 (first :: rest) first (Nat.zero_add _) (by simp) (fun h => absurd h (List.cons_ne_nil _ _))
    exact ⟨h0.1, h0.2.1, fun k hk => by simpa using (h0.2.2 k (by lia)).1, fun k hk => by simpa using (h0.2.2 k (by lia)).2⟩

set_option maxHeartbeats 400000 in
private lemma addWeightedBin18_loopR_sound
    (curB curD : List SciHi18 × List SciHi18) (start cap rMax Lc : ℕ) (trackDeg : Bool)
    (w : ℕ → ℝ) (fB0 fB1 fD0 fD1 : ℕ → ℝ)
    (hw_nn : ∀ r, 0 ≤ w r)
    (hf_nn : (∀ k, 0 ≤ fB0 k) ∧ (∀ k, 0 ≤ fB1 k) ∧ (∀ k, 0 ≤ fD0 k) ∧ (∀ k, 0 ≤ fD1 k))
    (hrMax : rMax = cap / start) (_hLc : Lc ≤ rMax)
    (hw_zero : ∀ r, Lc < r → r ≤ rMax → w r = 0)
    (hlb1 : curB.1.length = cap + 1) (hlb2 : curB.2.length = cap + 1)
    (hld1 : curD.1.length = cap + 1) (hld2 : curD.2.length = cap + 1)
    (hinvB1 : ∀ k ≤ cap, SciHi18.MemUpper (fB0 k) (curB.1.getD k SciHi18.zero))
    (hinvB2 : ∀ k ≤ cap, SciHi18.MemUpper (fB1 k) (curB.2.getD k SciHi18.zero))
    (hinvD : trackDeg = true →
      (∀ k ≤ cap, SciHi18.MemUpper (fD0 k) (curD.1.getD k SciHi18.zero)) ∧
      (∀ k ≤ cap, SciHi18.MemUpper (fD1 k) (curD.2.getD k SciHi18.zero))) :
    ∀ (r0 : ℕ) (cs : List SciHi18) (cB cD : List SciHi18 × List SciHi18),
      1 ≤ r0 → r0 + cs.length = Lc + 1 →
      (∀ i < cs.length, SciHi18.MemUpper (w (r0 + i)) (cs.getD i SciHi18.zero)) →
      cB.1.length = cap + 1 → cB.2.length = cap + 1 →
      cD.1.length = cap + 1 → cD.2.length = cap + 1 →
      (∀ k ≤ cap, SciHi18.MemUpper
        (fB0 k + ∑ r ∈ Finset.Ico 1 r0, w r *
          (if minCapOrd 0 r start ≤ k then (if r % 2 = 1 then fB1 else fB0) (k - r * start) else 0))
        (cB.1.getD k SciHi18.zero)) →
      (∀ k ≤ cap, SciHi18.MemUpper
        (fB1 k + ∑ r ∈ Finset.Ico 1 r0, w r *
          (if minCapOrd 1 r start ≤ k then (if r % 2 = 0 then fB1 else fB0) (k - r * start) else 0))
        (cB.2.getD k SciHi18.zero)) →
      (trackDeg = true →
        (∀ k ≤ cap, SciHi18.MemUpper
          (fD0 k + ∑ r ∈ Finset.Ico 1 r0, w r *
            (if minCapOrd 0 r start ≤ k then
              (if r % 2 = 1 then fD1 else fD0) (k - r * start) +
              ((r * start : ℕ) : ℝ) * (if r % 2 = 1 then fB1 else fB0) (k - r * start)
             else 0))
          (cD.1.getD k SciHi18.zero)) ∧
        (∀ k ≤ cap, SciHi18.MemUpper
          (fD1 k + ∑ r ∈ Finset.Ico 1 r0, w r *
            (if minCapOrd 1 r start ≤ k then
              (if r % 2 = 0 then fD1 else fD0) (k - r * start) +
              ((r * start : ℕ) : ℝ) * (if r % 2 = 0 then fB1 else fB0) (k - r * start)
             else 0))
          (cD.2.getD k SciHi18.zero))) →
      let out := addWeightedBin18.loopR curB curD start trackDeg r0 cs cB cD
      out.1.1.length = cap + 1 ∧ out.1.2.length = cap + 1 ∧
      out.2.1.length = cap + 1 ∧ out.2.2.length = cap + 1 ∧
      (∀ k ≤ cap, SciHi18.MemUpper
        (fB0 k + ∑ r ∈ Finset.Icc 1 (k / start), w r *
          (if minCapOrd 0 r start ≤ k then (if r % 2 = 1 then fB1 else fB0) (k - r * start) else 0))
        (out.1.1.getD k SciHi18.zero)) ∧
      (∀ k ≤ cap, SciHi18.MemUpper
        (fB1 k + ∑ r ∈ Finset.Icc 1 (k / start), w r *
          (if minCapOrd 1 r start ≤ k then (if r % 2 = 0 then fB1 else fB0) (k - r * start) else 0))
        (out.1.2.getD k SciHi18.zero)) ∧
      (trackDeg = true →
        (∀ k ≤ cap, SciHi18.MemUpper
          (fD0 k + ∑ r ∈ Finset.Icc 1 (k / start), w r *
            (if minCapOrd 0 r start ≤ k then
              (if r % 2 = 1 then fD1 else fD0) (k - r * start) +
              ((r * start : ℕ) : ℝ) * (if r % 2 = 1 then fB1 else fB0) (k - r * start)
             else 0))
          (out.2.1.getD k SciHi18.zero)) ∧
        (∀ k ≤ cap, SciHi18.MemUpper
          (fD1 k + ∑ r ∈ Finset.Icc 1 (k / start), w r *
            (if minCapOrd 1 r start ≤ k then
              (if r % 2 = 0 then fD1 else fD0) (k - r * start) +
              ((r * start : ℕ) : ℝ) * (if r % 2 = 0 then fB1 else fB0) (k - r * start)
             else 0))
          (out.2.2.getD k SciHi18.zero))) := by
  intro r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro cB cD _ hr0 _ hcb1 hcb2 hcd1 hcd2 hb1_i hb2_i hd_i
    have hr_eq : r0 = Lc + 1 := by simp only [List.length_nil, Nat.add_zero] at hr0; exact hr0
    have htrim_sum : ∀ (k : ℕ) (_ : k ≤ cap) (F : ℕ → ℝ), (∀ r, 0 ≤ F r) →
        (∑ r ∈ Finset.Icc 1 (k / start), w r * F r) ≤ ∑ r ∈ Finset.Ico 1 r0, w r * F r := by
      intro k hk F hFnn
      have hk_le : k / start ≤ rMax := hrMax ▸ Nat.div_le_div_right hk
      have hsp : ∑ r ∈ Finset.Icc 1 (k / start), w r * F r =
          ∑ r ∈ Finset.Icc 1 (min (k / start) Lc), w r * F r := by
        symm
        refine Finset.sum_subset (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; lia) fun r hr hnot => ?_
        simp only [Finset.mem_Icc] at hr hnot
        rw [hw_zero r (by lia) (by lia), zero_mul]
      rw [hsp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; lia)
        fun r _ _ => mul_nonneg (hw_nn r) (hFnn r)
    refine ⟨hcb1, hcb2, hcd1, hcd2, fun k hk => ?_, fun k hk => ?_, fun htr => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
    · obtain ⟨hm, hv⟩ := hb1_i k hk
      refine ⟨hm, le_trans ?_ hv⟩
      have := htrim_sum k hk (fun r => if minCapOrd 0 r start ≤ k then (if r % 2 = 1 then fB1 else fB0) (k - r * start) else 0)
        fun r => by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _; exact le_rfl]
      linarith only [this]
    · obtain ⟨hm, hv⟩ := hb2_i k hk
      refine ⟨hm, le_trans ?_ hv⟩
      have := htrim_sum k hk (fun r => if minCapOrd 1 r start ≤ k then (if r % 2 = 0 then fB1 else fB0) (k - r * start) else 0)
        fun r => by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _; exact le_rfl]
      linarith only [this]
    · obtain ⟨hm, hv⟩ := (hd_i htr).1 k hk
      refine ⟨hm, le_trans ?_ hv⟩
      have := htrim_sum k hk (fun r => if minCapOrd 0 r start ≤ k then
          (if r % 2 = 1 then fD1 else fD0) (k - r * start) + ((r * start : ℕ) : ℝ) * (if r % 2 = 1 then fB1 else fB0) (k - r * start)
        else 0) fun r => by
        by_cases hmk : minCapOrd 0 r start ≤ k
        · simp only [hmk, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
            (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
        · simp only [hmk, ↓reduceIte, le_rfl]
      linarith only [this]
    · obtain ⟨hm, hv⟩ := (hd_i htr).2 k hk
      refine ⟨hm, le_trans ?_ hv⟩
      have := htrim_sum k hk (fun r => if minCapOrd 1 r start ≤ k then
          (if r % 2 = 0 then fD1 else fD0) (k - r * start) + ((r * start : ℕ) : ℝ) * (if r % 2 = 0 then fB1 else fB0) (k - r * start)
        else 0) fun r => by
        by_cases hmk : minCapOrd 1 r start ≤ k
        · simp only [hmk, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
            (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
        · simp only [hmk, ↓reduceIte, le_rfl]
      linarith only [this]
  | cons ch rest ihc =>
    intro cB cD hr0 hrlen hcs hcb1 hcb2 hcd1 hcd2 hb1_i hb2_i hd_i
    have hch_mem : SciHi18.MemUpper (w r0) ch := by
      have h := hcs 0 (by simp); simpa only [List.getD_cons_zero, Nat.add_zero] using h
    set sh := r0 * start
    set oldB0 := if r0 % 2 == 1 then curB.2 else curB.1
    set oldD0 := if r0 % 2 == 1 then curD.2 else curD.1
    set oldB1 := if r0 % 2 == 1 then curB.1 else curB.2
    set oldD1 := if r0 % 2 == 1 then curD.1 else curD.2
    obtain ⟨u0, hu0⟩ : ∃ x, x = updWeightedRow18 ch (minCapOrd 0 r0 start) sh trackDeg cB.1 cD.1 oldB0 oldD0 := ⟨_, rfl⟩
    obtain ⟨u1, hu1⟩ : ∃ x, x = updWeightedRow18 ch (minCapOrd 1 r0 start) sh trackDeg cB.2 cD.2 oldB1 oldD1 := ⟨_, rfl⟩
    have hloop_step : addWeightedBin18.loopR curB curD start trackDeg r0 (ch :: rest) cB cD =
        addWeightedBin18.loopR curB curD start trackDeg (r0 + 1) rest (u0.1, u1.1) (u0.2, u1.2) := by
      rw [hu0, hu1]; conv_lhs => unfold addWeightedBin18.loopR
    dsimp only; rw [hloop_step]
    have hup0 : u0.1.length = cB.1.length ∧ u0.2.length = cB.1.length ∧
        ∀ k < cB.1.length,
          u0.1.getD k SciHi18.zero =
            (if minCapOrd 0 r0 start ≤ k then SciHi18.add (cB.1.getD k SciHi18.zero) (SciHi18.mul ch (oldB0.getD (k - sh) SciHi18.zero))
             else cB.1.getD k SciHi18.zero) ∧
          u0.2.getD k SciHi18.zero =
            (if minCapOrd 0 r0 start ≤ k ∧ trackDeg = true then
               SciHi18.add (cD.1.getD k SciHi18.zero)
                 (SciHi18.mul ch (SciHi18.add (oldD0.getD (k - sh) SciHi18.zero)
                   (SciHi18.mulNat sh (oldB0.getD (k - sh) SciHi18.zero))))
             else cD.1.getD k SciHi18.zero) := by
      rw [hu0]
      exact updWeightedRow18_getD ch (minCapOrd 0 r0 start) sh trackDeg cB.1 cD.1 oldB0 oldD0
        (minCapOrd_ge_mul 0 r0 start hr0) (hcb1.trans hcd1.symm)
        (by dsimp [oldB0]; split_ifs <;> [exact hcb1.trans hlb2.symm; exact hcb1.trans hlb1.symm])
        (by dsimp [oldD0]; split_ifs <;> [exact hcb1.trans hld2.symm; exact hcb1.trans hld1.symm])
    have hup1 : u1.1.length = cB.2.length ∧ u1.2.length = cB.2.length ∧
        ∀ k < cB.2.length,
          u1.1.getD k SciHi18.zero =
            (if minCapOrd 1 r0 start ≤ k then SciHi18.add (cB.2.getD k SciHi18.zero) (SciHi18.mul ch (oldB1.getD (k - sh) SciHi18.zero))
             else cB.2.getD k SciHi18.zero) ∧
          u1.2.getD k SciHi18.zero =
            (if minCapOrd 1 r0 start ≤ k ∧ trackDeg = true then
               SciHi18.add (cD.2.getD k SciHi18.zero)
                 (SciHi18.mul ch (SciHi18.add (oldD1.getD (k - sh) SciHi18.zero)
                   (SciHi18.mulNat sh (oldB1.getD (k - sh) SciHi18.zero))))
             else cD.2.getD k SciHi18.zero) := by
      rw [hu1]
      exact updWeightedRow18_getD ch (minCapOrd 1 r0 start) sh trackDeg cB.2 cD.2 oldB1 oldD1
        (minCapOrd_ge_mul 1 r0 start hr0) (hcb2.trans hcd2.symm)
        (by dsimp [oldB1]; split_ifs <;> [exact hcb2.trans hlb1.symm; exact hcb2.trans hlb2.symm])
        (by dsimp [oldD1]; split_ifs <;> [exact hcb2.trans hld1.symm; exact hcb2.trans hld2.symm])
    clear hu0 hu1 hloop_step
    have hIco_succ : Finset.Ico 1 (r0 + 1) = insert r0 (Finset.Ico 1 r0) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have holdB0_mem : ∀ k ≤ cap, SciHi18.MemUpper ((if r0 % 2 = 1 then fB1 else fB0) (k - sh)) (oldB0.getD (k - sh) SciHi18.zero) := fun k hk => by
      by_cases hp : r0 % 2 = 1
      · simp only [oldB0, hp, ↓reduceIte]; exact hinvB2 (k - sh) ((Nat.sub_le k sh).trans hk)
      · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
        simp only [oldB0, hp, hpf, Bool.false_eq_true, ↓reduceIte]; exact hinvB1 (k - sh) ((Nat.sub_le k sh).trans hk)
    have holdB1_mem : ∀ k ≤ cap, SciHi18.MemUpper ((if r0 % 2 = 0 then fB1 else fB0) (k - sh)) (oldB1.getD (k - sh) SciHi18.zero) := fun k hk => by
      by_cases hp : r0 % 2 = 1
      · have hne0 : r0 % 2 ≠ 0 := by rw [hp]; decide
        have hpb : (r0 % 2 == 1) = true := beq_iff_eq.mpr hp
        simp only [oldB1, hne0, hpb, ↓reduceIte]
        exact hinvB1 (k - sh) ((Nat.sub_le k sh).trans hk)
      · have heq0 : r0 % 2 = 0 := (Nat.mod_two_eq_zero_or_one r0).resolve_right hp
        simp only [oldB1, heq0, ↓reduceIte]
        exact hinvB2 (k - sh) ((Nat.sub_le k sh).trans hk)
    refine ihc (r0 + 1) (u0.1, u1.1) (u0.2, u1.2) (Nat.le_succ_of_le hr0)
      (by rw [List.length_cons] at hrlen; exact (Nat.add_right_comm r0 1 rest.length).trans hrlen)
      (fun i hi => by
        have h := hcs (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getD_cons_succ] at h
        rw [Nat.add_right_comm r0 1 i]; exact h)
      (hup0.1.trans hcb1) (hup1.1.trans hcb2) (hup0.2.1.trans hcb1) (hup1.2.1.trans hcb2) ?_ ?_ ?_
    · intro k hk
      rw [(hup0.2.2 k (hcb1 ▸ Nat.lt_succ_of_le hk)).1, hIco_succ, Finset.sum_insert (by simp)]
      by_cases hmk : minCapOrd 0 r0 start ≤ k
      · simp only [hmk, ↓reduceIte]
        have hmul := SciHi18.mul_mem (hw_nn r0) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]) hch_mem (holdB0_mem k hk)
        have hadd := SciHi18.add_mem
          (add_nonneg (hf_nn.1 k) (Finset.sum_nonneg fun _ _ => mul_nonneg (hw_nn _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _; exact le_rfl])))
          (mul_nonneg (hw_nn r0) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
          (hb1_i k hk) hmul
        convert hadd using 1; dsimp only [sh]; ring
      · simp only [hmk, ↓reduceIte, mul_zero, zero_add]; exact hb1_i k hk
    · intro k hk
      rw [(hup1.2.2 k (hcb2 ▸ Nat.lt_succ_of_le hk)).1, hIco_succ, Finset.sum_insert (by simp)]
      by_cases hmk : minCapOrd 1 r0 start ≤ k
      · simp only [hmk, ↓reduceIte]
        have hmul := SciHi18.mul_mem (hw_nn r0) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]) hch_mem (holdB1_mem k hk)
        have hadd := SciHi18.add_mem
          (add_nonneg (hf_nn.2.1 k) (Finset.sum_nonneg fun _ _ => mul_nonneg (hw_nn _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _; exact le_rfl])))
          (mul_nonneg (hw_nn r0) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
          (hb2_i k hk) hmul
        convert hadd using 1; dsimp only [sh]; ring
      · simp only [hmk, ↓reduceIte, mul_zero, zero_add]; exact hb2_i k hk
    · intro htr
      obtain ⟨hd1, hd2⟩ := hd_i htr
      obtain ⟨hinvD1, hinvD2⟩ := hinvD htr
      have holdD0_mem : ∀ k ≤ cap, SciHi18.MemUpper ((if r0 % 2 = 1 then fD1 else fD0) (k - sh)) (oldD0.getD (k - sh) SciHi18.zero) := fun k hk => by
        by_cases hp : r0 % 2 = 1
        · simp only [oldD0, hp, ↓reduceIte]; exact hinvD2 (k - sh) ((Nat.sub_le k sh).trans hk)
        · have hpf : (r0 % 2 == 1) = false := beq_false_of_ne hp
          simp only [oldD0, hp, hpf, Bool.false_eq_true, ↓reduceIte]; exact hinvD1 (k - sh) ((Nat.sub_le k sh).trans hk)
      have holdD1_mem : ∀ k ≤ cap, SciHi18.MemUpper ((if r0 % 2 = 0 then fD1 else fD0) (k - sh)) (oldD1.getD (k - sh) SciHi18.zero) := fun k hk => by
        by_cases hp : r0 % 2 = 1
        · have hne0 : r0 % 2 ≠ 0 := by rw [hp]; decide
          have hpb : (r0 % 2 == 1) = true := beq_iff_eq.mpr hp
          simp only [oldD1, hne0, hpb, ↓reduceIte]
          exact hinvD1 (k - sh) ((Nat.sub_le k sh).trans hk)
        · have heq0 : r0 % 2 = 0 := (Nat.mod_two_eq_zero_or_one r0).resolve_right hp
          simp only [oldD1, heq0, ↓reduceIte]
          exact hinvD2 (k - sh) ((Nat.sub_le k sh).trans hk)
      constructor
      · intro k hk
        rw [(hup0.2.2 k (hcb1 ▸ Nat.lt_succ_of_le hk)).2, hIco_succ, Finset.sum_insert (by simp)]
        by_cases hmk : minCapOrd 0 r0 start ≤ k
        · simp only [hmk, htr, and_self, ↓reduceIte]
          have hsh_m := SciHi18.mulNat_mem sh (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]) (holdB0_mem k hk)
          have hinner_nn : 0 ≤ (if r0 % 2 = 1 then fD1 else fD0) (k - sh) +
              (sh : ℝ) * (if r0 % 2 = 1 then fB1 else fB0) (k - sh) :=
            add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
              (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
          have hinner := SciHi18.add_mem (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
            (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
            (holdD0_mem k hk) hsh_m
          have hmul := SciHi18.mul_mem (hw_nn r0) hinner_nn hch_mem hinner
          have hadd := SciHi18.add_mem
            (add_nonneg (hf_nn.2.2.1 k) (Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (by
              by_cases hmk' : minCapOrd 0 r start ≤ k
              · simp only [hmk', ↓reduceIte]
                exact add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
                  (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
              · simp only [hmk', ↓reduceIte, le_rfl])))
            (mul_nonneg (hw_nn r0) hinner_nn) (hd1 k hk) hmul
          convert hadd using 1; dsimp only [sh]; ring
        · simp only [hmk, false_and, ↓reduceIte, mul_zero, zero_add]; exact hd1 k hk
      · intro k hk
        rw [(hup1.2.2 k (hcb2 ▸ Nat.lt_succ_of_le hk)).2, hIco_succ, Finset.sum_insert (by simp)]
        by_cases hmk : minCapOrd 1 r0 start ≤ k
        · simp only [hmk, htr, and_self, ↓reduceIte]
          have hsh_m := SciHi18.mulNat_mem sh (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]) (holdB1_mem k hk)
          have hinner_nn : 0 ≤ (if r0 % 2 = 0 then fD1 else fD0) (k - sh) +
              (sh : ℝ) * (if r0 % 2 = 0 then fB1 else fB0) (k - sh) :=
            add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
              (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
          have hinner := SciHi18.add_mem (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
            (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
            (holdD1_mem k hk) hsh_m
          have hmul := SciHi18.mul_mem (hw_nn r0) hinner_nn hch_mem hinner
          have hadd := SciHi18.add_mem
            (add_nonneg (hf_nn.2.2.2 k) (Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (by
              by_cases hmk' : minCapOrd 1 r start ≤ k
              · simp only [hmk', ↓reduceIte]
                exact add_nonneg (by split_ifs <;> [exact hf_nn.2.2.2 _; exact hf_nn.2.2.1 _])
                  (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hf_nn.2.1 _; exact hf_nn.1 _]))
              · simp only [hmk', ↓reduceIte, le_rfl])))
            (mul_nonneg (hw_nn r0) hinner_nn) (hd2 k hk) hmul
          convert hadd using 1; dsimp only [sh]; ring
        · simp only [hmk, false_and, ↓reduceIte, mul_zero, zero_add]; exact hd2 k hk

set_option maxHeartbeats 800000 in
/-- **Folded-Head Weighted Count & Degree DP Soundness (`runFoldedDp18_sound`)**:
    propagates any certified head-profile bounds `(b0, b1, d0, d1)` across tail bins `headBins + 1 .. zBin`! -/
theorem runFoldedDp18_sound {stepInv headBins zBin cap : ℕ} {bins18 : ℕ → PrimeBin18}
    {headProf0 headProf1 : List (ℤ × ℤ)} {profExp : ℤ} {trackDeg : Bool}
    (hb0 b1 d0 d1 : ℕ → ℝ)
    (hnn : (∀ k, 0 ≤ hb0 k) ∧ (∀ k, 0 ≤ b1 k) ∧ (∀ k, 0 ≤ d0 k) ∧ (∀ k, 0 ≤ d1 k))
    (hhb : headBins ≤ zBin)
    (hbins : ∀ j, headBins + 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j))
    (hseed0 : headProf0 ≠ [] ∧ ∀ k ≤ cap,
      ∃ pr : ℤ × ℤ, pr = (if k < headProf0.length then headProf0.getD k (0, 0) else headProf0.getLastD (0, 0)) ∧
        0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧ hb0 k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ profExp ∧ d0 k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ profExp)
    (hseed1 : headProf1 ≠ [] ∧ ∀ k ≤ cap,
      ∃ pr : ℤ × ℤ, pr = (if k < headProf1.length then headProf1.getD k (0, 0) else headProf1.getLastD (0, 0)) ∧
        0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧ b1 k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ profExp ∧ d1 k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ profExp) :
    let tail := tailPrimesOfBins stepInv headBins zBin
    let res := runFoldedDp18 bins18 headBins zBin cap headProf0 headProf1 profExp trackDeg
    (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 false k tail) (res.1.1.getD k SciHi18.zero)) ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 true k tail) (res.1.2.getD k SciHi18.zero)) ∧
    (trackDeg = true →
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 false k tail) (res.2.1.getD k SciHi18.zero)) ∧
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 true k tail) (res.2.2.getD k SciHi18.zero))) := by
  unfold runFoldedDp18
  simp only [hhb, ↓reduceIte]
  have hs0 := seedFromHeadProfile_sound headProf0 profExp cap hb0 d0 hnn.1 hnn.2.2.1 hseed0.2 hseed0.1
  have hs1 := seedFromHeadProfile_sound headProf1 profExp cap b1 d1 hnn.2.1 hnn.2.2.2 hseed1.2 hseed1.1
  have hgo : ∀ (rem start : ℕ) (curB curD : List SciHi18 × List SciHi18),
      headBins + 1 ≤ start → start + rem = zBin + 1 →
      curB.1.length = cap + 1 → curB.2.length = cap + 1 →
      curD.1.length = cap + 1 → curD.2.length = cap + 1 →
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 false k (tailPrimesOfBins stepInv headBins (start - 1)))
        (curB.1.getD k SciHi18.zero)) →
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 true k (tailPrimesOfBins stepInv headBins (start - 1)))
        (curB.2.getD k SciHi18.zero)) →
      (trackDeg = true →
        (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 false k (tailPrimesOfBins stepInv headBins (start - 1)))
          (curD.1.getD k SciHi18.zero)) ∧
        (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 true k (tailPrimesOfBins stepInv headBins (start - 1)))
          (curD.2.getD k SciHi18.zero))) →
      let out := runFoldedDp18.go bins18 trackDeg rem start curB curD
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 false k (tailPrimesOfBins stepInv headBins zBin))
        (out.1.1.getD k SciHi18.zero)) ∧
      (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedCount hb0 b1 true k (tailPrimesOfBins stepInv headBins zBin))
        (out.1.2.getD k SciHi18.zero)) ∧
      (trackDeg = true →
        (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 false k (tailPrimesOfBins stepInv headBins zBin))
          (out.2.1.getD k SciHi18.zero)) ∧
        (∀ k ≤ cap, SciHi18.MemUpper (rosserWeightedDeg hb0 b1 d0 d1 true k (tailPrimesOfBins stepInv headBins zBin))
          (out.2.2.getD k SciHi18.zero))) := by
    intro rem
    induction rem with
    | zero =>
      intro start curB curD _ hst _ _ _ _ hb_1 hb_2 hd_12
      have hsub : start - 1 = zBin := by lia
      rw [hsub] at hb_1 hb_2 hd_12
      exact ⟨hb_1, hb_2, hd_12⟩
    | succ rem' ih =>
      intro start curB curD hst1 hst hlb1 hlb2 hld1 hld2 hinvB1 hinvB2 hinvD
      unfold runFoldedDp18.go
      have hst_le : start ≤ zBin := by lia
      have hst_pos : 0 < start := by lia
      have hbv := hbins start hst1 hst_le
      set b := bins18 start
      set L := binPrimeList stepInv start
      have hL_len : L.length = (oddPrimesInBin (binLo stepInv start) (binHi stepInv start)).card := by
        unfold L binPrimeList; rw [List.length_map, Finset.length_sort]
      have htail_eq : tailPrimesOfBins stepInv headBins start =
          L ++ tailPrimesOfBins stepInv headBins (start - 1) := by
        cases start with
        | zero => lia
        | succ s' =>
          have hnot : ¬ s' + 1 ≤ headBins := by lia
          simp [tailPrimesOfBins, hnot, L]
      have hblk := rosserWeighted_block_eq hb0 b1 d0 d1 hst_pos L
        (tailPrimesOfBins stepInv headBins (start - 1)) (fun q hq => (mem_binPrimeList_iff.mp hq).2)
      unfold addWeightedBin18
      have hne0 : (start == 0) = false := beq_false_of_ne hst_pos.ne'
      have hneE : curB.1.isEmpty = false := by cases hs : curB.1 <;> simp [hs] at hlb1 ⊢
      simp only [hne0, hneE, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlb1, Nat.add_sub_cancel]
      set rMax := cap / start
      by_cases hr0 : rMax = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        refine ih (start + 1) curB curD (by lia) (by lia) hlb1 hlb2 hld1 hld2 ?_ ?_ ?_
        · intro k hk
          have hkd : k / start = 0 := Nat.eq_zero_of_le_zero (by have := Nat.div_le_div_right (c := start) hk; lia)
          simpa [Nat.add_sub_cancel, htail_eq, hblk.1 k, hkd] using hinvB1 k hk
        · intro k hk
          have hkd : k / start = 0 := Nat.eq_zero_of_le_zero (by have := Nat.div_le_div_right (c := start) hk; lia)
          simpa [Nat.add_sub_cancel, htail_eq, hblk.2.1 k, hkd] using hinvB2 k hk
        · intro htr
          obtain ⟨hd1, hd2⟩ := hinvD htr
          constructor <;> intro k hk <;>
          · have hkd : k / start = 0 := Nat.eq_zero_of_le_zero (by have := Nat.div_le_div_right (c := start) hk; lia)
            first
            | simpa [Nat.add_sub_cancel, htail_eq, hblk.2.2.1 k, hkd] using hd1 k hk
            | simpa [Nat.add_sub_cancel, htail_eq, hblk.2.2.2 k, hkd] using hd2 k hk
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
        set coeffs := binCountCoeffs18 b rMax
        have hclen : coeffs.length ≤ rMax ∧
            (∀ i < coeffs.length, SciHi18.MemUpper ((Nat.choose L.length (i + 1) : ℕ) : ℝ) (coeffs.getD i SciHi18.zero)) ∧
            (∀ r, coeffs.length < r → r ≤ rMax → Nat.choose L.length r = 0) := by
          have hmem : ∀ r, 1 ≤ r → r ≤ rMax →
              SciHi18.MemUpper ((Nat.choose L.length r : ℕ) : ℝ) (coeffs.getD (r - 1) SciHi18.zero) := fun r hr1 hr2 => by
            rw [hL_len]; exact binCountCoeffs18_sound hbv r hr1 hr2
          have hlen_le : coeffs.length ≤ rMax := binCountCoeffs18_length_le b rMax
          refine ⟨hlen_le, fun i hi => by simpa using hmem (i + 1) (by lia) (by lia), fun r hgt hr2 => ?_⟩
          have hm := hmem r (by lia) hr2
          rw [List.getD_eq_default _ _ (by lia)] at hm
          have h0 : ((Nat.choose L.length r : ℕ) : ℝ) ≤ 0 := by simpa [SciHi18.val, SciHi18.zero] using hm.2
          exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
        set prevT := tailPrimesOfBins stepInv headBins (start - 1)
        have hout := addWeightedBin18_loopR_sound curB curD start cap rMax coeffs.length trackDeg
          (fun r => (Nat.choose L.length r : ℝ))
          (fun k => rosserWeightedCount hb0 b1 false k prevT)
          (fun k => rosserWeightedCount hb0 b1 true k prevT)
          (fun k => rosserWeightedDeg hb0 b1 d0 d1 false k prevT)
          (fun k => rosserWeightedDeg hb0 b1 d0 d1 true k prevT)
          (fun r => Nat.cast_nonneg _)
          ⟨fun _ => rosserWeightedCount_nonneg hnn.1 hnn.2.1 _ _ _,
           fun _ => rosserWeightedCount_nonneg hnn.1 hnn.2.1 _ _ _,
           fun _ => rosserWeightedDeg_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2 _ _ _,
           fun _ => rosserWeightedDeg_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2 _ _ _⟩
          rfl hclen.1 (fun r h1 h2 => by rw [hclen.2.2 r h1 h2]; rfl)
          hlb1 hlb2 hld1 hld2 hinvB1 hinvB2 hinvD
          1 coeffs curB curD le_rfl (by lia)
          (fun i hi => by rw [Nat.add_comm 1 i]; exact hclen.2.1 i hi)
          hlb1 hlb2 hld1 hld2
          (fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact hinvB1 k hk)
          (fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact hinvB2 k hk)
          (fun htr => ⟨fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact (hinvD htr).1 k hk,
                       fun k hk => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact (hinvD htr).2 k hk⟩)
        have hdec1 : ∀ (r m : ℕ),
            ((if r % 2 = 1 then fun k => rosserWeightedCount hb0 b1 true k prevT
              else fun k => rosserWeightedCount hb0 b1 false k prevT) m) =
            rosserWeightedCount hb0 b1 (decide (r % 2 = 1)) m prevT := fun r m => by
          by_cases hp : r % 2 = 1 <;> simp [hp]
        have hdec2 : ∀ (r m : ℕ),
            ((if r % 2 = 0 then fun k => rosserWeightedCount hb0 b1 true k prevT
              else fun k => rosserWeightedCount hb0 b1 false k prevT) m) =
            rosserWeightedCount hb0 b1 (decide (r % 2 = 0)) m prevT := fun r m => by
          by_cases hp : r % 2 = 0 <;> simp [hp]
        have hdecD1 : ∀ (r m : ℕ),
            ((if r % 2 = 1 then fun k => rosserWeightedDeg hb0 b1 d0 d1 true k prevT
              else fun k => rosserWeightedDeg hb0 b1 d0 d1 false k prevT) m) =
            rosserWeightedDeg hb0 b1 d0 d1 (decide (r % 2 = 1)) m prevT := fun r m => by
          by_cases hp : r % 2 = 1 <;> simp [hp]
        have hdecD2 : ∀ (r m : ℕ),
            ((if r % 2 = 0 then fun k => rosserWeightedDeg hb0 b1 d0 d1 true k prevT
              else fun k => rosserWeightedDeg hb0 b1 d0 d1 false k prevT) m) =
            rosserWeightedDeg hb0 b1 d0 d1 (decide (r % 2 = 0)) m prevT := fun r m => by
          by_cases hp : r % 2 = 0 <;> simp [hp]
        refine ih (start + 1) _ _ (by lia) (by lia) hout.1 hout.2.1 hout.2.2.1 hout.2.2.2.1 ?_ ?_ ?_
        · intro k hk
          simp only [Nat.add_sub_cancel, htail_eq, hblk.1 k]
          simpa only [hdec1] using hout.2.2.2.2.1 k hk
        · intro k hk
          simp only [Nat.add_sub_cancel, htail_eq, hblk.2.1 k]
          simpa only [hdec2] using hout.2.2.2.2.2.1 k hk
        · intro htr
          obtain ⟨hd1, hd2⟩ := hout.2.2.2.2.2.2 htr
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · simp only [Nat.add_sub_cancel, htail_eq, hblk.2.2.1 k]
            simpa only [hdec1, hdecD1] using hd1 k hk
          · simp only [Nat.add_sub_cancel, htail_eq, hblk.2.2.2 k]
            simpa only [hdec2, hdecD2] using hd2 k hk
  have htail0 : tailPrimesOfBins stepInv headBins headBins = [] := by
    cases headBins <;> simp [tailPrimesOfBins]
  exact hgo (zBin - headBins) (headBins + 1)
    ((seedFromHeadProfile headProf0 profExp cap).1, (seedFromHeadProfile headProf1 profExp cap).1)
    ((seedFromHeadProfile headProf0 profExp cap).2, (seedFromHeadProfile headProf1 profExp cap).2)
    le_rfl (by lia) hs0.1 hs1.1 hs0.2.1 hs1.2.1
    (fun k hk => by simp only [Nat.add_sub_cancel, htail0, rosserWeightedCount]; exact hs0.2.2.1 k hk)
    (fun k hk => by simp only [Nat.add_sub_cancel, htail0, rosserWeightedCount]; exact hs1.2.2.1 k hk)
    (fun _ => ⟨fun k hk => by simp only [Nat.add_sub_cancel, htail0, rosserWeightedDeg]; exact hs0.2.2.2 k hk,
               fun k hk => by simp only [Nat.add_sub_cancel, htail0, rosserWeightedDeg]; exact hs1.2.2.2 k hk⟩)

end BuchstabSwitchingK2.FiniteSlabs
