import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Full Ordinary Certificate Audit & Analytic Progression Bridge (`OrdinaryCertAudit.lean`)

Zero-`sorry`, zero-custom-axiom end-to-end bridge connecting:
1. Pure-`Init` executable witness checkers (`OrdinaryCertCheck`) + `PrimeGridSoundness.PrimeGridValid`
   + `PrimeBin18Valid` + `OrdinaryCertSound` DP soundness -> **`build_primeGridHyp`**
   (`OrdinaryBudget.PrimeGridHyp`).
2. `hGRH : CitedPremises.UpstreamGRHPremise` + `OrdinaryProgressionBounds` explicit-formula
   character bounds + signed primitive-conductor regrouping + `OrdinaryBudget` deletion contractions
   -> **`build_progressionBoundHyp`** (`OrdinaryBudget.ProgressionBoundHyp`).

All exported theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.SmoothExplicitFormula

/-! ## Section 1: Elementary Tail, Table-Checker, and Monotonicity Bridges -/

/-- Telescoping upper bound for unsieved large-prime inverse-square sums:
    `∑_{q ∈ largePrimesReal N X} 1 / q^2 ≤ 1 / (X - 1)` for every `X > 1`. -/
theorem largePrimes_inv_sq_sum_le {N : ℕ} {X : ℝ} (hX : 1 < X) :
    (∑ q ∈ largePrimesReal N X, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (X - 1) := by
  have hX0 : 0 ≤ X := by linarith
  set a : ℕ := Nat.floor X + 1
  have ha2 : 2 ≤ a := by
    have : 1 ≤ Nat.floor X := (Nat.le_floor_iff hX0).mpr (by norm_num; linarith)
    lia
  set b : ℕ := max N a
  have hab : a ≤ b := le_max_right N a
  have hsub : largePrimesReal N X ⊆ Finset.Ico a b := by
    intro q hq
    simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range] at hq
    simp only [Finset.mem_Ico]
    have hfl : Nat.floor X < q := (Nat.floor_lt hX0).mpr hq.2.2.2
    exact ⟨by lia, lt_of_lt_of_le hq.1 (le_max_left N a)⟩
  have h1 : (∑ q ∈ largePrimesReal N X, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : (∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ico a b, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := le_trans ha2 (Finset.mem_Ico.mp hn).1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hnm1.ne', hn_pos.ne']; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hn_pos hnm1) (by nlinarith)
  have htele : ∀ m : ℕ, a ≤ m →
      (∑ n ∈ Finset.Ico a m, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ))) =
        1 / ((a : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ico_succ_top hak, ih]
      have hk1 : (k + 1 : ℕ) - 1 = k := Nat.add_sub_cancel k 1
      have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
      rw [hcast]; ring
  have h3 : (∑ n ∈ Finset.Ico a b, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ))) ≤ 1 / ((a : ℝ) - 1) := by
    rw [htele b hab]
    have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha2.trans hab)
    have hpos : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  have h4 : 1 / ((a : ℝ) - 1) ≤ 1 / (X - 1) := by
    have ha_sub : (a : ℝ) - 1 = (Nat.floor X : ℝ) := by dsimp [a]; push_cast; ring
    rw [ha_sub]
    have hlt : X - 1 < (Nat.floor X : ℝ) := by linarith [Nat.lt_floor_add_one X]
    exact one_div_le_one_div_of_le (by linarith) hlt.le
  exact h1.trans (h2.trans (h3.trans h4))

/-- Soundness of `sumBinSquareMass`: bounds `∑ 1/q^2` over medium primes in bins `jStart..jEnd`. -/
theorem sumBinSquareMass_sound {grid : SharedPrimeGrid} {maxBin jStart jEnd N : ℕ}
    (heven : Even N) (hv : PrimeGridValid grid maxBin)
    (h1 : 1 ≤ jStart) (h12 : jStart ≤ jEnd) (h2 : jEnd ≤ maxBin)
    (hnn : 0 ≤ sumBinSquareMass grid.bins jStart jEnd) :
    (∑ q ∈ mediumPrimesReal N
        (Real.exp (((jStart - 1 : ℕ) : ℝ) / (grid.stepInv : ℝ)))
        (Real.exp ((jEnd : ℝ) / (grid.stepInv : ℝ))),
      (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      (sumBinSquareMass grid.bins jStart jEnd : ℝ) / (SCALE : ℝ) := by
  have hgo : ∀ (fuel j : ℕ) (acc : ℤ),
      jStart ≤ j → jEnd + 1 - j ≤ fuel → 0 ≤ acc →
      0 ≤ sumBinSquareMass.go grid.bins jEnd fuel j acc →
      (∑ k ∈ Finset.Icc j jEnd,
        match grid.bins.get k with | some box => box.squareMassHi | none => 0) + acc =
        sumBinSquareMass.go grid.bins jEnd fuel j acc := by
    intro fuel
    induction fuel with
    | zero =>
      intro j acc _ hfuel _ _
      have hgt : jEnd < j := by lia
      have hemp : Finset.Icc j jEnd = ∅ := Finset.Icc_eq_empty (by lia)
      simp [sumBinSquareMass.go, hemp]
    | succ f ih =>
      intro j acc hj hfuel hacc hres
      unfold sumBinSquareMass.go at hres ⊢
      by_cases hgt : j > jEnd
      · simp only [hgt, ↓reduceIte] at hres ⊢
        have hemp : Finset.Icc j jEnd = ∅ := Finset.Icc_eq_empty (by lia)
        simp [hemp]
      · simp only [hgt, ↓reduceIte] at hres ⊢
        obtain ⟨box, hget, _⟩ := hv.2 j (h1.trans hj) (by lia)
        rw [hget] at hres ⊢
        by_cases hlt0 : box.squareMassHi < 0
        · have hb : bltInt box.squareMassHi 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt0
          simp only [hb, ↓reduceIte] at hres; lia
        · have hb : bltInt box.squareMassHi 0 = false := by rw [bltInt_eq]; exact decide_eq_false hlt0
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          have hIcc : Finset.Icc j jEnd = insert j (Finset.Icc (j + 1) jEnd) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
          rw [hIcc, Finset.sum_insert (by simp), hget]
          have hrec := ih (j + 1) (acc + box.squareMassHi) (by lia) (by lia) (by lia) hres
          linarith
  have hsum_eq : (∑ k ∈ Finset.Icc jStart jEnd,
      match grid.bins.get k with | some box => box.squareMassHi | none => 0) =
      sumBinSquareMass grid.bins jStart jEnd := by
    have := hgo (jEnd + 1 - jStart + 1) jStart 0 le_rfl (by lia) le_rfl hnn
    simpa [sumBinSquareMass] using this
  rw [sum_mediumPrimes_eq_sum_bins hv.1 (by lia : jStart - 1 ≤ jEnd)]
  have hsub_eq : jStart - 1 + 1 = jStart := by lia
  rw [hsub_eq, show Finset.Ico jStart (jEnd + 1) = Finset.Icc jStart jEnd by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia]
  rw [← hsum_eq, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  have hsub_bin : primeBinSet N grid.stepInv j ⊆
      oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    intro q hq
    simp only [primeBinSet, Finset.mem_filter] at hq
    rw [mem_oddPrimesInBin_iff]
    have hq_ne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
    exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
  have h1_le : (∑ q ∈ primeBinSet N grid.stepInv j, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
      oddPrimeBinInvSqMass (binLo grid.stepInv j) (binHi grid.stepInv j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_bin fun _ _ _ => by positivity
  exact h1_le.trans ((oddPrimeBinInvSqMass_le_squareMass _ _).trans hbv.squareMass_valid)

/-- Soundness of `checkDpTabForCfg`: extracts every certified `.plain` and `.folded` row check
    for `dpCfgId` at any `rowIdx` stored in `dpTab`. -/
theorem checkDpTabForCfg_sound {dpCfgId : ℕ} {gapUp18 : List ℤ} {cntUp18 : List SciHi18}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18} {hasPlain hasFold hasPrim : Bool}
    {dpTab : DpRowTab}
    (h : checkDpTabForCfg dpCfgId gapUp18 cntUp18 foldUpB0 foldUpD0 foldUpBP foldUpDP
      hasPlain hasFold hasPrim dpTab = true)
    {rowIdx : ℕ} {row : OrdDpRow} (hget : dpTab.get rowIdx = some row) :
    (fun r => match r with
    | .plain id k gapHi countSci =>
      id = dpCfgId →
        hasPlain = true ∧ 0 ≤ gapUp18.getD k (-1) ∧
        ceilDiv (gapUp18.getD k (-1)) OrdS18 ≤ gapHi ∧
        (cntUp18.getD k SciHi18.zero).leSciHi countSci = true
    | .folded id k md gapHi fCountSci fDegSci =>
      id = dpCfgId →
        hasFold = true ∧ 0 ≤ gapUp18.getD k (-1) ∧
        ceilDiv (gapUp18.getD k (-1)) OrdS18 ≤ gapHi ∧
        (md = 2 → hasPrim = true ∧
          (foldUpBP.getD k SciHi18.zero).leSciHi fCountSci = true ∧
          (foldUpDP.getD k SciHi18.zero).leSciHi fDegSci = true) ∧
        (md = 1 →
          (foldUpB0.getD k SciHi18.zero).leSciHi fCountSci = true ∧
          (foldUpD0.getD k SciHi18.zero).leSciHi fDegSci = true) ∧
        (md ≠ 2 → md ≠ 1 →
          (foldUpB0.getD k SciHi18.zero).leSciHi fCountSci = true)
    | .pruned _ _ _ => True) row := by
  induction dpTab generalizing rowIdx with
  | empty => simp [DpRowTab.get] at hget
  | node r ev od ihEv ihOd =>
    unfold checkDpTabForCfg at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hok, hEv⟩, hOd⟩
    cases rowIdx with
    | zero =>
      simp only [DpRowTab.get, Option.some.injEq] at hget
      subst hget
      cases r with
      | plain id k gapHi countSci =>
        intro hid; subst hid
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
        cases hasPlain with
        | false => simp at hok
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
            decide_eq_true_eq] at hok
          exact ⟨rfl, hok.1.1, hok.1.2, hok.2⟩
      | folded id k md gapHi fCountSci fDegSci =>
        intro hid; subst hid
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
        cases hasFold with
        | false => simp at hok
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h2 : md = 2
          · subst h2
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
              decide_eq_true_eq] at hok
            exact ⟨rfl, hok.1.1.1.1, hok.1.1.1.2, fun _ => ⟨hok.1.1.2, hok.1.2, hok.2⟩,
              fun h => by lia, fun h _ => absurd rfl h⟩
          · by_cases h1 : md = 1
            · subst h1
              simp only [beq_false_of_ne h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hok
              exact ⟨rfl, hok.1.1.1, hok.1.1.2, fun h => by lia, fun _ => ⟨hok.1.2, hok.2⟩,
                fun _ h => absurd rfl h⟩
            · simp only [beq_false_of_ne h2, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hok
              exact ⟨rfl, hok.1.1, hok.1.2, fun h => absurd h h2, fun h => absurd h h1, fun _ _ => hok.2⟩
      | pruned _ _ _ => trivial
    | succ k' =>
      simp only [DpRowTab.get] at hget
      by_cases hev : (k' % 2 == 0) = true
      · simp only [hev, ↓reduceIte] at hget; exact ihEv hEv hget
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hget; exact ihOd hOd hget

private lemma tokenListLen_eq_foldl (toks : List ℕ) :
    ∀ acc : ℕ, toks.foldl (fun a tok => a + tok % 512) acc = acc + tokenListLen toks := by
  induction toks with
  | nil => intro acc; simp [tokenListLen]
  | cons tok rest ih =>
    intro acc
    simp only [List.foldl_cons, tokenListLen, ih (acc + tok % 512)]
    lia

private lemma checkRunLoopPruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (rem j₀ rowIdx₀ step j rowIdx : ℕ),
      checkRunLoopPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower rem j₀ rowIdx₀ step = true →
      InRunLoop rem j₀ rowIdx₀ step j rowIdx →
      checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ ⟨t, ht, _⟩; lia
  | succ r ih =>
    intro j₀ rowIdx₀ step j rowIdx hchk ⟨t, ht, hj, hrow⟩
    unfold checkRunLoopPruned at hchk
    simp only [Bool.and_eq_true] at hchk
    cases t with
    | zero => simpa [hj, hrow] using hchk.1
    | succ t' =>
      refine ih (j₀ + 1) (rowIdx₀ + step) step j rowIdx hchk.2 ⟨t', by lia, by lia, ?_⟩
      rw [hrow]; ring

private lemma checkTokenListPruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (j₀ : ℕ) (toks : List ℕ) (j rowIdx : ℕ),
      checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ toks = true →
      InTokenList j₀ toks j rowIdx →
      checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro j₀ toks
  induction toks generalizing j₀ with
  | nil => intro _ _ _ h; exact False.elim h
  | cons tok rest ih =>
    intro j rowIdx hchk hin
    unfold checkTokenListPruned at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hin with h1 | h2
    · exact checkRunLoopPruned_sound _ _ _ _ j rowIdx hchk.1 h1
    · exact ih (j₀ + tok % 512) j rowIdx hchk.2 h2

private lemma checkWitRunTreePruned_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes pPower : ℕ} :
    ∀ (j₀ : ℕ) (tr : WitRunTree) (jEnd : ℕ),
      checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ tr = some jEnd →
      jEnd = j₀ + witRunTreeLen tr ∧
      ∀ j rowIdx, InWitRunTree j₀ tr j rowIdx →
        checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  intro j₀ tr
  induction tr generalizing j₀ with
  | empty =>
    intro jEnd h
    simp only [checkWitRunTreePruned, Option.some.injEq] at h
    exact ⟨by simp [witRunTreeLen, h], fun _ _ hin => False.elim hin⟩
  | leaf toks =>
    intro jEnd h
    unfold checkWitRunTreePruned at h
    by_cases htok : checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ toks = true
    · simp only [htok, ↓reduceIte, Option.some.injEq] at h
      refine ⟨by rw [← h, tokenListLen_eq_foldl]; simp [witRunTreeLen], fun j rowIdx hin => ?_⟩
      exact checkTokenListPruned_sound j₀ toks j rowIdx htok hin
    · simp only [htok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | branch l r ihl ihr =>
    intro jEnd h
    unfold checkWitRunTreePruned at h
    cases hl : checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j₀ l with
    | none => simp [hl] at h
    | some jMid =>
      simp only [hl] at h
      obtain ⟨hmid, hlin⟩ := ihl j₀ jMid hl
      obtain ⟨hend, hrin⟩ := ihr jMid jEnd h
      refine ⟨by simp [witRunTreeLen, hend, hmid, Nat.add_assoc], fun j rowIdx hin => ?_⟩
      rcases hin with h1 | h2
      · exact hlin j rowIdx h1
      · exact hrin j rowIdx (hmid ▸ h2)

/-- Soundness of `checkCellPrunedRows`: every `(pPower, j, rowIdx)` occurring in `c.firstWits` or
    `c.squareWits` satisfies `checkPrunedRowAt ... = true`. -/
theorem checkCellPrunedRows_sound {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {treeMaxLog18 : ℕ → ℤ} {c : FiniteCellCert} {expectedNumPrimes : ℕ}
    (h : checkCellPrunedRows grids dpTab treeMaxLog18 c expectedNumPrimes = true)
    {pPower j rowIdx : ℕ} (huse : CellUsesRow c pPower j rowIdx) :
    checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx = true := by
  unfold checkCellPrunedRows at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
  rcases huse with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · exact (checkWitRunTreePruned_sound _ _ _ h1).2 j rowIdx hin
  · exact (checkWitRunTreePruned_sound _ _ _ h2).2 j rowIdx hin

/-- Exact monotonicity of `x ↦ betaZeroBoundReal x x` on `[0, ∞)` via `Real.add_one_le_exp`! -/
theorem betaZeroBoundReal_mono {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    betaZeroBoundReal x x ≤ betaZeroBoundReal M M := by
  unfold betaZeroBoundReal
  refine max_le (le_max_left _ _) ?_
  by_cases hx1 : x ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · push Not at hx1
    refine le_trans ?_ (le_max_right _ _)
    have hdiff_nn : 0 ≤ (M - x) / 2 := by linarith
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp_x : Real.exp (-x / 2) ≤ 2 / 3 := by
      have h1 : Real.exp (-x / 2) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        rw [Real.exp_neg]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp_half
        linarith
      exact h1.trans h2
    have hsub_exp : Real.exp (-x / 2) - Real.exp (-M / 2) ≤ Real.exp (-x / 2) * ((M - x) / 2) := by
      have hfac : Real.exp (-M / 2) = Real.exp (-x / 2) * Real.exp (-((M - x) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlow : 1 - (M - x) / 2 ≤ Real.exp (-((M - x) / 2)) := by
        linarith [Real.add_one_le_exp (-((M - x) / 2))]
      rw [hfac]
      have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-x / 2)).le
      linarith
    have hprod : Real.exp (-x / 2) * ((M - x) / 2) ≤ (2 / 3 : ℝ) * ((M - x) / 2) :=
      mul_le_mul_of_nonneg_right hexp_x hdiff_nn
    linarith

/-- Every prime listed in `ordFoldBlock stepInv foldPrime` is prime and `≥ 3`, and its length is
    at most `7` (for `foldPrime = 19`) or `14` (for `foldPrime = 47`). -/
theorem ordFoldBlock_props (stepInv foldPrime : ℕ) :
    (∀ q ∈ (ordFoldBlock stepInv foldPrime).2, q.1.Prime ∧ 3 ≤ q.1) ∧
    ((ordFoldBlock stepInv foldPrime).2.map Prod.fst).Nodup ∧
    (foldPrime = 19 → (ordFoldBlock stepInv foldPrime).2.length ≤ 7) ∧
    (foldPrime = 47 → (ordFoldBlock stepInv foldPrime).2.length ≤ 14) := by
  have h19 : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19] : List ℕ), p.Prime ∧ 3 ≤ p := by decide +kernel
  have h47 : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), p.Prime ∧ 3 ≤ p := by
    decide +kernel
  unfold ordFoldBlock
  split_ifs with c1 c2 c3 c4
  · refine ⟨fun q hq => h19 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun _ => by decide, fun h => by simp at c1; lia⟩
  · refine ⟨fun q hq => h47 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun h => by simp at c2; lia, fun _ => by decide⟩
  · refine ⟨fun q hq => h19 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun _ => by decide, fun h => by simp at c3; lia⟩
  · refine ⟨fun q hq => h47 q.1 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto),
      by decide, fun h => by simp at c4; lia, fun _ => by decide⟩
  · exact ⟨fun _ h => by simp at h, by simp, fun _ => by simp, fun _ => by simp⟩

/-! ## Section 2: Constructive `OrdinaryBudget.PrimeGridHyp` Builder (`build_primeGridHyp`) -/

private lemma ceilDiv_S18_scale_le {v gapHi : ℤ} (h : ceilDiv v OrdS18 ≤ gapHi) :
    (v : ℝ) / (S28 : ℝ) ≤ (gapHi : ℝ) / (SCALE : ℝ) := by
  have hcd : (v : ℝ) ≤ (ceilDiv v OrdS18 : ℝ) * (OrdS18 : ℝ) := by
    exact_mod_cast self_le_ceilDiv_mul v S18_pos
  have hle : (ceilDiv v OrdS18 : ℝ) ≤ (gapHi : ℝ) := by exact_mod_cast h
  have hmul : (S28 : ℝ) = (SCALE : ℝ) * (OrdS18 : ℝ) := by exact_mod_cast S28_eq_SCALE_mul_S18
  rw [hmul, div_le_div_iff₀ (mul_pos SCALE_real_pos S18_real_pos) SCALE_real_pos]
  have h1 : (v : ℝ) ≤ (gapHi : ℝ) * (OrdS18 : ℝ) := hcd.trans (mul_le_mul_of_nonneg_right hle S18_real_pos.le)
  exact (mul_le_mul_of_nonneg_right h1 SCALE_real_pos.le).trans_eq (by ring)

/-- Existence core for `build_primeGridHyp` (kept in `Prop` so projections of `build_primeGridHyp`
    reduce in 1 step without unfolding tactic proof terms). -/
private theorem build_primeGridHyp_exists
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N maxBin cap : ℕ}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18}
    {hasFold hasPrim : Bool} {fCntLo18 fDegLo18 : SciHi18}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp : checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
      foldUpB0 foldUpD0 foldUpBP foldUpDP true hasFold hasPrim dpTab = true)
    (hscal : checkCellOrdScalars grid bins18 c
      ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
      fCntLo18 fDegLo18 = true)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true) :
    ∃ h : PrimeGridHyp grids grid dpTab c N,
      h.allPrimes = allPrimesOfBins c.stepInv c.zBin ∧
      h.volReal = (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ) ∧
      h.foldBlockLen = (if c.ordFoldPrime = 0 then 0 else if c.ordFoldPrime = 19 then 7 else if c.ordFoldPrime = 47 then 14 else 0) ∧
      h.foldCoprimeMod = (if c.ordFoldPrime = 0 then 1 else ∏ p ∈ (((ordFoldBlock c.stepInv c.ordFoldPrime).2).map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p) ∧
      h.treeOf = (fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree) ∧
      h.treePrime = (fun i => oddPrimes52.getD i 3) := by
  -- Unpack `checkCellOrdScalars`
  have hsi : 0 < c.stepInv := hstep_eq ▸ hgrid.1
  unfold checkCellOrdScalars at hscal
  set v18 : ℤ := computeVolLo18 bins18 c.zBin
  have hguard : ¬ (bleInt v18 0 || c.aDen == 0 || c.bDen == 0 || c.stepInv == 0) = true := by
    intro hg; simp only [hg, ↓reduceIte, Bool.false_eq_true] at hscal
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hscal
  simp only [Bool.or_eq_true, bleInt_eq, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
  have hv18_pos : 0 < v18 := by lia
  have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero hguard.1.1.2
  have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hguard.1.2
  have hvNat_eq : (v18.toNat : ℝ) = (v18 : ℝ) := by
    have : (v18.toNat : ℤ) = v18 := Int.toNat_of_nonneg hv18_pos.le
    exact_mod_cast this
  have hs18Nat_eq : (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) := by
    have : (OrdS18.toNat : ℤ) = OrdS18 := Int.toNat_of_nonneg S18_pos.le
    exact_mod_cast this
  have hv18R_pos : (0 : ℝ) < (v18 : ℝ) := by exact_mod_cast hv18_pos
  have haDenR_pos : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen_pos
  have hbDenR_pos : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr hbDen_pos
  have hsiR_pos : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  simp only [Bool.and_eq_true] at hscal
  rcases hscal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hunitOk⟩, hfoldDelOk⟩, htreeChainOk⟩, htreeDelOk⟩, _⟩, htailOk⟩, hendOk⟩, hlGapOk⟩, hlCntOk⟩
  -- DP soundness
  have hgapDP := runGapDp18_sound hsi h2z hbins18
  have hcntDP := runCountDp18_sound (stepInv := c.stepInv) (cap := cap) hbins18
  -- Fold block definitions
  let blkLen : ℕ :=
    if c.ordFoldPrime = 0 then 0
    else if c.ordFoldPrime = 19 then 7
    else if c.ordFoldPrime = 47 then 14
    else 0
  let foldBlock := (ordFoldBlock c.stepInv c.ordFoldPrime).2
  let foldK : ℕ :=
    if c.ordFoldPrime = 0 then 1
    else ∏ p ∈ (foldBlock.map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
  have hfoldBlock_props := ordFoldBlock_props c.stepInv c.ordFoldPrime
  have hfoldK_ne : foldK ≠ 0 := by
    dsimp only [foldK]
    split_ifs
    · exact Nat.one_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp' := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
      rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
      exact (hfoldBlock_props.1 q hq).1.ne_zero
  have hfoldK_card : c.ordFoldPrime ≠ 0 → foldK.primeFactors.card ≤ blkLen := by
    intro hne
    have hne_b : (c.ordFoldPrime == 0) = false := beq_false_of_ne hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfoldDelOk
    have h19_or_47 : c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47 := by
      by_cases h19 : c.ordFoldPrime = 19
      · exact Or.inl h19
      · by_cases h47 : c.ordFoldPrime = 47
        · exact Or.inr h47
        · exfalso
          have : (if (c.ordFoldPrime == 0) = true then 0
            else if (c.ordFoldPrime == 19) = true then 7
            else if (c.ordFoldPrime == 47) = true then 14 else 0) = 0 := by
            simp [beq_false_of_ne hne, beq_false_of_ne h19, beq_false_of_ne h47]
          have hpos := hfoldDelOk.1
          lia
    have hsub : foldK.primeFactors ⊆ (foldBlock.map Prod.fst).toFinset := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hdvd : p ∣ ∏ q ∈ (foldBlock.map Prod.fst).toFinset.filter (fun q => ¬ q ∣ N), q := by
        simpa [foldK, hne] using hp.2.1
      rcases Prime.exists_mem_finset_dvd hp.1.prime hdvd with ⟨q, hq, hpq⟩
      have hq_mem := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
      rcases List.mem_map.mp hq_mem with ⟨r, hr, rfl⟩
      have heq : p = r.1 := (Nat.prime_dvd_prime_iff_eq hp.1 (hfoldBlock_props.1 r hr).1).mp hpq
      exact List.mem_toFinset.mpr (heq ▸ hq_mem)
    have hcard_le : foldK.primeFactors.card ≤ foldBlock.length :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
    rcases h19_or_47 with h19 | h47
    · have hblk7 : blkLen = 7 := by dsimp [blkLen]; simp [h19]
      rw [hblk7]; exact hcard_le.trans (hfoldBlock_props.2.2.1 h19)
    · have hblk14 : blkLen = 14 := by dsimp [blkLen]; simp [h47]
      rw [hblk14]; exact hcard_le.trans (hfoldBlock_props.2.2.2 h47)
  -- Mode constants equality helper
  have hmode_norm : ∀ m : WeightMode,
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).1 : ℝ) = modeNormConst m := by
    intro m; cases m <;> norm_num [modeNormConst]
  have hmode_max : ∀ m : WeightMode,
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).2.1 : ℝ) /
      ((match m with | .quad => (6, 1, 4) | .linear => (2, 1, 1) : ℕ × ℕ × ℕ).2.2 : ℝ) = modeWeightMax m := by
    intro m; cases m <;> norm_num [modeWeightMax]
  -- Assemble `PrimeGridHyp`
  refine ⟨
    { allPrimes := allPrimesOfBins c.stepInv c.zBin
      hSorted := allPrimesOfBins_sorted c.stepInv c.zBin
      hPrimes3 := fun _ hq => allPrimesOfBins_primes3 hq
      hPrimesLe := fun _ hq => allPrimesOfBins_le_exp hq
      hPrimeCost := fun _ hq => allPrimesOfBins_cost_le hq
      hNodup := allPrimesOfBins_nodup c.stepInv c.zBin
      hMaxCost := allPrimesOfBins_maxCost c.stepInv c.zBin
      hCover := allPrimesOfBins_cover hsi heven
      volReal := (v18 : ℝ) / (OrdS18 : ℝ)
      hVolPos := div_pos hv18R_pos S18_real_pos
      hVolLo := computeVolLo18_le_sieveVolume hsi heven hbins18
      hUnit := ?_
      foldBlockLen := blkLen
      foldCoprimeMod := foldK
      hFoldCoprimeNe := hfoldK_ne
      hFoldCoprimeCard := hfoldK_card
      hFoldDelUnit := ?_
      hTreeChainUnit := ?_
      hTreeDelUnit := ?_
      hTail := ?_
      hEndpoint := ?_
      hBinCount := ?_
      hBinMass1 := ?_
      hBinMass2 := ?_
      hLowerGap := ?_
      hLowerCount := ?_
      hPlainRow := ?_
      hFoldedGap := ?_
      treeOf := fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree
      treePrime := fun i => oddPrimes52.getD i 3
      hPrunedNumPrimes := ?_
      hTreeEntry := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- `hUnit`
    have hu := checkRatExpNegLeSci_sound hunitOk
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at hu; dsimp only at hu; simp only [modeNormConst];
       convert hu using 1; rw [hexp]; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hFoldDelUnit`
    intro hne
    have hne_b : (c.ordFoldPrime == 0) = false := beq_false_of_ne hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hfoldDelOk
    have hf := checkRatExpNegLeSci_sound hfoldDelOk.2
    have hblk_eq : (if (c.ordFoldPrime == 19) = true then 7
        else if (c.ordFoldPrime == 47) = true then 14 else 0) = blkLen := by
      dsimp [blkLen]; by_cases h19 : c.ordFoldPrime = 19 <;> by_cases h47 : c.ordFoldPrime = 47 <;>
        simp [hne, h19, h47]
    cases hm : c.mode <;>
      (rw [hm] at hf; dsimp only at hf; rw [hblk_eq] at hf; simp only [modeWeightMax, modeNormConst];
       convert hf using 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hTreeChainUnit`
    have htc := checkRatExpNegLeSci_sound htreeChainOk
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at htc; dsimp only at htc; simp only [modeWeightMax];
       convert htc using 1; rw [hexp]; push_cast; field_simp [hbDenR_pos.ne'])
  · -- `hTreeDelUnit`
    have htd := checkRatExpNegLeSci_sound htreeDelOk
    cases hm : c.mode <;>
      (rw [hm] at htd; dsimp only at htd; simp only [modeWeightMax, modeNormConst];
       convert htd using 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne'])
  · -- `hTail`
    set cut := c.ordCap / 2
    by_cases hcut : cut ≥ 13 * c.stepInv
    · simp only [hcut, ↓reduceIte] at htailOk
      have hsc := (checkRatInvExpSubOneLeScale_sound htailOk).2
      have hX_gt1 : 1 < Real.exp ((cut : ℝ) / (c.stepInv : ℝ)) := by
        rw [Real.one_lt_exp_iff]
        have hpos : (0 : ℝ) < (cut : ℝ) := by exact_mod_cast (show 0 < cut by lia)
        exact div_pos hpos hsiR_pos
      have hsum := largePrimes_inv_sq_sum_le (N := N) hX_gt1
      have hcoef_eq : ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ))) =
          ((c.bNum * OrdS18.toNat : ℕ) : ℝ) / ((2 * c.bDen * v18.toNat : ℕ) : ℝ) := by
        push_cast; rw [hs18Nat_eq, hvNat_eq]; field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne']
      rw [hcoef_eq]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hsc
    · simp only [hcut, ↓reduceIte] at htailOk
      set jHi := 14 * c.stepInv
      set sqHead := sumBinSquareMass grid.bins (cut + 1) jHi
      have hsq_nn : 0 ≤ sqHead := by
        by_contra hlt; push Not at hlt
        have hb : bltInt sqHead 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
        simp only [hb, ↓reduceIte, Bool.false_eq_true] at htailOk
      have hb_f : bltInt sqHead 0 = false := by rw [bltInt_eq]; exact decide_eq_false (not_lt.mpr hsq_nn)
      simp only [hb_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq,
        decide_eq_true_eq] at htailOk
      rcases htailOk with ⟨hremOk, hble⟩
      have hrem := (checkRatInvExpSubOneLeScale_sound hremOk).2
      have hcut_lt : cut < jHi := by lia
      have h14_gt1 : 1 < Real.exp ((14 : ℕ) / (1 : ℕ) : ℝ) := by
        rw [Real.one_lt_exp_iff]; norm_num
      have h14_eq : Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)) = Real.exp ((14 : ℕ) / (1 : ℕ) : ℝ) := by
        apply congrArg Real.exp
        rw [show (jHi : ℝ) = 14 * (c.stepInv : ℝ) by dsimp [jHi]; push_cast; rfl]
        simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
        field_simp [hsiR_pos.ne']
      -- Split `largePrimesReal N (exp(cut/stepInv))` at `exp(14)`
      have hsplit : largePrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) =
          mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))) ∪
          largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))) := by
        ext q
        simp only [largePrimesReal, mediumPrimesReal, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        have hmono : Real.exp ((cut : ℝ) / (c.stepInv : ℝ)) ≤ Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hcut_lt.le) hsiR_pos.le)
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hle : (q : ℝ) ≤ Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))
          · exact Or.inl ⟨h1, h2, h3, h4, hle⟩
          · exact Or.inr ⟨h1, h2, h3, not_le.mp hle⟩
        · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨h1, h2, h3, h4⟩
          · exact ⟨h1, h2, h3, lt_of_le_of_lt hmono h4⟩
      have hdisj : Disjoint
          (mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ))) (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))))
          (largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ)))) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [mediumPrimesReal, largePrimesReal, Finset.mem_filter] at hq1 hq2
        linarith [hq1.2.2.2.2, hq2.2.2.2]
      rw [hsplit, Finset.sum_union hdisj]
      have hmed_bd : (∑ q ∈ mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ)))
          (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ (sqHead : ℝ) / (SCALE : ℝ) := by
        have h1 := sumBinSquareMass_sound (grid := grid) (jStart := cut + 1) (jEnd := jHi)
          heven hgrid (by lia) (by lia) (hmaxBin14 (by lia)) hsq_nn
        simpa [hstep_eq, Nat.add_sub_cancel, sqHead] using h1
      have hlrg_bd : (∑ q ∈ largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
          ((8316 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [h14_eq]
        exact (largePrimes_inv_sq_sum_le h14_gt1).trans (by simpa using hrem)
      have hsum_tot : (∑ q ∈ mediumPrimesReal N (Real.exp ((cut : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) +
          (∑ q ∈ largePrimesReal N (Real.exp ((jHi : ℝ) / (c.stepInv : ℝ))), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
          ((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [Int.cast_add, add_div]; linarith
      have hbleR : (c.bNum : ℝ) * ((sqHead + 8316 : ℤ) : ℝ) * (OrdS18 : ℝ) ≤
          2 * (c.bDen : ℝ) * (v18 : ℝ) * (c.tailHi : ℝ) := by
        have hcast : (((c.bNum : ℤ) * (sqHead + 8316) * OrdS18 : ℤ) : ℝ) ≤
            ((2 * (c.bDen : ℤ) * v18 * c.tailHi : ℤ) : ℝ) := Int.cast_le.mpr hble
        push_cast at hcast ⊢; linarith
      have hcoef_nn : 0 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ))) :=
        div_nonneg (div_nonneg (Nat.cast_nonneg _) hbDenR_pos.le) (mul_nonneg (by norm_num) (div_nonneg hv18R_pos.le S18_real_pos.le))
      have hden_pos : (0 : ℝ) < 2 * (c.bDen : ℝ) * (v18 : ℝ) * (SCALE : ℝ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hbDenR_pos) hv18R_pos) SCALE_real_pos
      calc (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) * _
          ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) *
              (((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ)) := mul_le_mul_of_nonneg_left hsum_tot hcoef_nn
        _ ≤ (c.tailHi : ℝ) / (SCALE : ℝ) := by
          rw [show (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * ((v18 : ℝ) / (OrdS18 : ℝ)))) *
              (((sqHead + 8316 : ℤ) : ℝ) / (SCALE : ℝ)) =
              ((c.bNum : ℝ) * ((sqHead + 8316 : ℤ) : ℝ) * (OrdS18 : ℝ)) /
              (2 * (c.bDen : ℝ) * (v18 : ℝ) * (SCALE : ℝ)) by
            field_simp [hbDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne', SCALE_real_pos.ne']]
          rw [div_le_div_iff₀ hden_pos SCALE_real_pos]
          nlinarith [SCALE_real_pos]
  · -- `hEndpoint`
    have he := (checkRatExpNegLeScale_sound hendOk).2
    have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
      push_cast; field_simp [haDenR_pos.ne']
    cases hm : c.mode <;>
      (rw [hm] at he; dsimp only at he; simp only [modeWeightMax, modeNormConst];
       rw [hexp] at he;
       refine le_trans (le_of_eq ?_) he;
       congr 1; push_cast; rw [hs18Nat_eq, hvNat_eq];
       field_simp [haDenR_pos.ne', hv18R_pos.ne', S18_real_pos.ne']; ring)
  · -- `hBinCount`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    exact ⟨hbv.count_valid.1, le_trans (by exact_mod_cast Finset.card_le_card hsub) hbv.count_valid.2⟩
  · -- `hBinMass1`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    have hrew : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient q : ℝ)) =
        ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / ((q : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have hm := mem_oddPrimesInBin_iff.mp hq
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
      exact div_nonneg zero_le_one (by linarith)).trans hbv.mass_valid
  · -- `hBinMass2`
    intro j box hj1 hj2 hget
    have hbv := hgrid.get_valid hj1 (hj2.trans hmaxBin) hget
    have hsub : primeBinSet N c.stepInv j ⊆ oddPrimesInBin (binLo grid.stepInv j) (binHi grid.stepInv j) := by
      intro q hq
      simp only [primeBinSet, Finset.mem_filter] at hq
      rw [mem_oddPrimesInBin_iff, hstep_eq]
      have hne2 : q ≠ 2 := fun h2q => hq.2.2.1 (h2q ▸ even_iff_two_dvd.mp heven)
      exact ⟨hq.2.2.2.1, hq.2.2.2.2, hq.2.1, by have := hq.2.1.two_le; lia⟩
    have hrew : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ 2) : ℝ)) =
        ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [Nat.totient_prime_pow hqP (by decide : 0 < 2)]
      simp only [Nat.reduceSub, pow_one, Nat.cast_mul, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have hm := mem_oddPrimesInBin_iff.mp hq
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
      exact div_nonneg zero_le_one (by nlinarith)).trans hbv.squareMass_valid
  · -- `hLowerGap`
    simp only [bleInt_eq, decide_eq_true_eq] at hlGapOk
    exact (hgapDP.2.2.2 c.lowerCap hloCap).2.trans (ceilDiv_S18_scale_le hlGapOk.2)
  · -- `hLowerCount`
    intro hlm0
    simp only [hlm0, beq_self_eq_true, ↓reduceIte] at hlCntOk
    exact SciHi18.memUpper_to_sciHi (hcntDP.2.2.2 c.lowerCap hloCap) hlCntOk
  · -- `hPlainRow`
    intro rowIdx dpId k gapHi countSci hget hdpId
    have hrow := checkDpTabForCfg_sound hdp hget hdpId
    have hk_le : k ≤ cap := by
      by_contra hgt; push Not at hgt
      have hge : (runGapDp18 bins18 c.zBin cap).1.length ≤ k := by rw [hgapDP.1]; lia
      rw [List.getD_eq_default _ _ hge] at hrow
      linarith [hrow.2.1]
    exact ⟨(hgapDP.2.2.1 k hk_le).2.trans (ceilDiv_S18_scale_le hrow.2.2.1),
      SciHi18.memUpper_to_sciHi (hcntDP.2.2.1 k hk_le) hrow.2.2.2⟩
  · -- `hFoldedGap`
    intro rowIdx dpId k md gapHi fCountSci fDegSci hget hdpId
    have hrow := checkDpTabForCfg_sound hdp hget hdpId
    have hk_le : k ≤ cap := by
      by_contra hgt; push Not at hgt
      have hge : (runGapDp18 bins18 c.zBin cap).1.length ≤ k := by rw [hgapDP.1]; lia
      rw [List.getD_eq_default _ _ hge] at hrow
      linarith [hrow.2.1]
    exact (hgapDP.2.2.1 k hk_le).2.trans (ceilDiv_S18_scale_le hrow.2.2.1)
  · -- `hPrunedNumPrimes`
    intro pPower j rowIdx md treeIdx totNoExtraHi tm huse hgetRow hgetTm
    have hpr := checkCellPrunedRows_sound hpruned huse
    unfold checkPrunedRowAt at hpr
    simp only [hgetRow, hgetTm] at hpr
    by_contra hne
    have hne_b : (tm.numPrimes != (allPrimesOfBins c.stepInv c.zBin).length) = true := by
      simp [hne]
    simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at hpr
  · -- `hTreeEntry`
    intro treeIdx tm hgetTm _ hnp_eq
    have hlt := htreeBound treeIdx tm hgetTm
    obtain ⟨tm', hget', hchk⟩ := checkTreeMetaTab_get htreeTab hlt
    rw [hgetTm] at hget'; injection hget' with htm_eq; subst htm_eq
    have he := checkTreeMetaEntry_sound hchk
    have hgetD : treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩ = treeEntries[treeIdx] :=
      List.getD_eq_getElem _ _ hlt
    have hm52 : (allPrimesOfBins c.stepInv c.zBin).length ≤ 52 := hnp_eq ▸ he.2.2.1
    have hpig := allPrimesOfBins_eq_oddPrimes52 hsi hm52
    rw [hgetD]
    refine ⟨he.2.2.2.2.1, he.2.2.2.2.2.1, ?_, ?_, ?_, ?_, he.2.2.2.2.2.2.1⟩
    · intro i hi; exact oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le hi he.2.2.1)
    · intro i hi; exact hpig.1 i (hnp_eq ▸ hi)
    · intro i hi j hj hne
      exact oddPrimes52_getD_inj (lt_of_lt_of_le hi he.2.2.1) (lt_of_lt_of_le hj he.2.2.1) hne
    · intro r hrP hrnd
      have hrOdd : Odd r := hrP.odd_of_ne_two fun h2 => hrnd (h2 ▸ even_iff_two_dvd.mp heven)
      simpa only [hnp_eq] using hpig.2 r hrP hrOdd

/-- **Constructive `OrdinaryBudget.PrimeGridHyp` Builder (`build_primeGridHyp`)**:
    builds the complete tightened `PrimeGridHyp` directly from `PrimeGridValid`,
    `PrimeBin18Valid`, `checkTreeMetaTab`, `checkDpTabForCfg`, `checkCellOrdScalars`, and
    `checkCellPrunedRows`, exposing all 6 data fields directly at the head constructor for
    instant `whnf` projection. -/
noncomputable def build_primeGridHyp
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N maxBin cap : ℕ}
    {foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18}
    {hasFold hasPrim : Bool} {fCntLo18 fDegLo18 : SciHi18}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp : checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
      foldUpB0 foldUpD0 foldUpBP foldUpDP true hasFold hasPrim dpTab = true)
    (hscal : checkCellOrdScalars grid bins18 c
      ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
      fCntLo18 fDegLo18 = true)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true) :
    PrimeGridHyp grids grid dpTab c N :=
  { allPrimes := allPrimesOfBins c.stepInv c.zBin
    hSorted := allPrimesOfBins_sorted c.stepInv c.zBin
    hPrimes3 := fun _ hq => allPrimesOfBins_primes3 hq
    hPrimesLe := fun _ hq => allPrimesOfBins_le_exp hq
    hPrimeCost := fun _ hq => allPrimesOfBins_cost_le hq
    hNodup := allPrimesOfBins_nodup c.stepInv c.zBin
    hMaxCost := allPrimesOfBins_maxCost c.stepInv c.zBin
    hCover := allPrimesOfBins_cover (hstep_eq ▸ hgrid.1) heven
    volReal := (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ)
    hVolPos := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hVolLo := computeVolLo18_le_sieveVolume (hstep_eq ▸ hgrid.1) heven hbins18
    hUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    foldBlockLen := if c.ordFoldPrime = 0 then 0 else if c.ordFoldPrime = 19 then 7 else if c.ordFoldPrime = 47 then 14 else 0
    foldCoprimeMod := if c.ordFoldPrime = 0 then 1 else ∏ p ∈ (((ordFoldBlock c.stepInv c.ordFoldPrime).2).map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
    hFoldCoprimeNe := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldCoprimeCard := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldDelUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeChainUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeDelUnit := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTail := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hEndpoint := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinCount := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinMass1 := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hBinMass2 := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hLowerGap := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hLowerCount := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hPlainRow := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hFoldedGap := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    treeOf := fun idx => (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree
    treePrime := fun i => oddPrimes52.getD i 3
    hPrunedNumPrimes := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption
    hTreeEntry := by rcases build_primeGridHyp_exists heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18 htreeTab htreeBound hdp hscal hpruned with ⟨h, h1, h2, h3, h4, h5, h6⟩; cases h; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; assumption }

/-! ## Section 3: Kernel Bridge & Signed Primitive-Conductor Character Regrouping -/

section
open scoped Classical

/-- Smoothing kernel corresponding to `WeightMode` (matching `OrdinaryProgressionBounds`). -/
noncomputable def modeKernel (mode : WeightMode) : ℝ → ℝ :=
  match mode with
  | .quad => ordQuadKernel
  | .linear => cesaroKernel

lemma modeKernel_one (mode : WeightMode) : modeKernel mode 1 = 0 := by
  cases mode <;> norm_num [modeKernel, ordQuadKernel, cesaroKernel]

lemma modeKernel_eq_modeWeight (mode : WeightMode) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    modeKernel mode u = modeWeight mode u := by
  cases mode with
  | quad => simp [modeKernel, ordQuadKernel, modeWeight, hu0, hu1]
  | linear => simp [modeKernel, cesaroKernel, modeWeight, hu0.le, hu1]

/-- Exact bridge from `OrdinaryBudget.progressionSumCoprime` to `OrdinaryProgressionBounds.smoothedPsiAPCoprime`
    for BOTH `.quad` and `.linear` and ANY coprime modulus `K`. -/
theorem progressionSumCoprime_eq_smoothedPsiAPCoprime (mode : WeightMode) (N K d : ℕ) :
    progressionSumCoprime mode N K d = smoothedPsiAPCoprime (modeKernel mode) (N : ℝ) K d N := by
  unfold progressionSumCoprime smoothedPsiAPCoprime vonMangoldtWeight
  rw [Nat.floor_natCast, Finset.sum_filter]
  have hdvd_iff : ∀ n : ℕ, n ≤ N → (n % d = N % d ↔ d ∣ N - n) := fun n hn => by
    constructor
    · intro hmod
      have hle_div : n / d ≤ N / d := Nat.div_le_div_right hn
      refine ⟨N / d - n / d, ?_⟩
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.div_add_mod n d
      have hmul : d * (N / d - n / d) = d * (N / d) - d * (n / d) := Nat.mul_sub_left_distrib d _ _
      lia
    · rintro ⟨k, hk⟩
      have hN : N = n + d * k := by lia
      rw [hN, Nat.add_mul_mod_self_left]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hN_not : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    have h0_not : 0 ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hN_not, hrange, Finset.sum_insert h0_not]
    have hN_term : (if Nat.Coprime N K ∧ N % d = N % d then
        ArithmeticFunction.vonMangoldt N * modeKernel mode ((N : ℝ) / (N : ℝ)) else 0) = 0 := by
      have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN0)
      simp [hdiv, modeKernel_one]
    have h0_term : (if Nat.Coprime 0 K ∧ d ∣ N - 0 then
        ArithmeticFunction.vonMangoldt 0 * modeWeight mode (((0 : ℕ) : ℝ) / (N : ℝ)) else 0) = 0 := by
      simp
    rw [hN_term, h0_term, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN1⟩
    have hn_le : n ≤ N := by lia
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hu0 : 0 < (n : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (by lia)) hNpos
    have hu1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hn_le)
    rw [modeKernel_eq_modeWeight mode hu0 hu1]
    by_cases hc : Nat.Coprime n K ∧ d ∣ N - n
    · have hc' : Nat.Coprime n K ∧ n % d = N % d := ⟨hc.1, (hdvd_iff n hn_le).mpr hc.2⟩
      simp [hc, hc']
    · have hc' : ¬ (Nat.Coprime n K ∧ n % d = N % d) := fun h => hc ⟨h.1, (hdvd_iff n hn_le).mp h.2⟩
      simp [hc, hc']

theorem progressionRemCoprime_eq_smoothedPsiAPCoprime (mode : WeightMode) (N K d : ℕ) :
    progressionRemCoprime mode N K d =
      smoothedPsiAPCoprime (modeKernel mode) (N : ℝ) K d N -
        modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ) := by
  unfold progressionRemCoprime
  rw [progressionSumCoprime_eq_smoothedPsiAPCoprime]

theorem progressionRem_eq_coprime_one (mode : WeightMode) (N d : ℕ) :
    progressionRem mode N d = progressionRemCoprime mode N 1 d := by
  unfold progressionRem progressionRemCoprime progressionSum progressionSumCoprime
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n; simp

/-- Monotonicity of `betaZeroBoundReal` under upper-argument shift `x₀ ≤ x ≤ x₁ + Δ`. -/
theorem betaZeroBoundReal_add_le {x x₀ x₁ Δ : ℝ} (hlo : x₀ ≤ x) (hhi : x ≤ x₁ + Δ) (hΔ : 0 ≤ Δ) :
    betaZeroBoundReal x x ≤ betaZeroBoundReal x₁ x₀ + (50 / 193 : ℝ) * Δ := by
  unfold betaZeroBoundReal
  apply max_le
  · have h1 : (3 / 5 : ℝ) ≤ max (3 / 5) ((50 / 193) * x₁ - 115 / 386 + (3 / 5) * Real.exp (-x₀ / 2)) :=
      le_max_left _ _
    linarith
  · have hexp : Real.exp (-x / 2) ≤ Real.exp (-x₀ / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (50 / 193 : ℝ) * x₁ - 115 / 386 + (3 / 5 : ℝ) * Real.exp (-x₀ / 2) ≤
        max (3 / 5) ((50 / 193) * x₁ - 115 / 386 + (3 / 5) * Real.exp (-x₀ / 2)) := le_max_right _ _
    linarith

private lemma norm_char_inv_eq_one_of_coprime {d r : ℕ} (χ : DirichletCharacter ℂ d)
    (hcop : Nat.Coprime r d) : ‖(χ (r : ZMod d))⁻¹‖ = 1 := by
  have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmul : χ (r : ZMod d) * χ v = 1 := by rw [← map_mul, hv, map_one]
  have h1 : ‖χ (r : ZMod d)‖ * ‖χ v‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hle1 : ‖χ (r : ZMod d)‖ ≤ 1 := χ.norm_le_one _
  have hle2 : ‖χ v‖ ≤ 1 := χ.norm_le_one _
  have heq : ‖χ (r : ZMod d)‖ = 1 := by nlinarith [norm_nonneg (χ (r : ZMod d)), norm_nonneg (χ v)]
  rw [norm_inv, heq, inv_one]

/-- `smoothedPsiCharCoprime` is invariant under `DirichletCharacter.changeLevel` whenever
    coprimality with `K` makes coprimality with `d` and `D` equivalent! -/
theorem smoothedPsiCharCoprime_changeLevel (Φ : ℝ → ℝ) (x : ℝ) {K d D : ℕ}
    [NeZero D] (hd : d ∣ D) (χ : DirichletCharacter ℂ d)
    (hcop_iff : ∀ n : ℕ, Nat.Coprime n K → (Nat.Coprime n d ↔ Nat.Coprime n D)) :
    smoothedPsiCharCoprime Φ x K (DirichletCharacter.changeLevel hd χ) =
      smoothedPsiCharCoprime Φ x K χ := by
  unfold smoothedPsiCharCoprime
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with hK
  · congr 2
    by_cases hD : Nat.Coprime n D
    · have hIso : IsCoprime (n : ℤ) (D : ℤ) := Nat.isCoprime_iff_coprime.mpr hD
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) hd hIso
      simpa only [Int.cast_natCast] using h
    · have hd_ncop : ¬ Nat.Coprime n d := fun hc => hD ((hcop_iff n hK).mp hc)
      have hD_z : ¬ IsCoprime (n : ℤ) (D : ℤ) := fun hc => hD (Nat.isCoprime_iff_coprime.mp hc)
      have hd_z : ¬ IsCoprime (n : ℤ) (d : ℤ) := fun hc => hd_ncop (Nat.isCoprime_iff_coprime.mp hc)
      have h1 := ((DirichletCharacter.changeLevel hd χ).apply_eq_zero_iff (a := (n : ℤ))).mpr hD_z
      have h2 := (χ.apply_eq_zero_iff (a := (n : ℤ))).mpr hd_z
      simp only [Int.cast_natCast] at h1 h2
      rw [h1, h2]
  · rfl

lemma prod_primes_ne_zero {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  exact fun p hp => (hs p hp).ne_zero

lemma prod_primes_odd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) : Odd (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp := hs p (Finset.mem_insert_self p s)
    exact (hpp.1.odd_of_ne_two (by lia)).mul (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

lemma coprime_prod_primes_iff {m : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.Coprime m (∏ p ∈ s, p) ↔ ∀ p ∈ s, ¬ p ∣ m := by
  rw [Nat.coprime_prod_right_iff]
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · exact ((hs p hp).coprime_iff_not_dvd.mp (h p hp).symm)
  · exact ((hs p hp).coprime_iff_not_dvd.mpr (h p hp)).symm

lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpP : p.Prime := hs p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [coprime_prod_primes_iff fun q hq => hs q (Finset.mem_insert_of_mem hq)]
      intro q hq hqp
      have hqP := hs q (Finset.mem_insert_of_mem hq)
      have heq := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
      exact hp (heq ▸ hq)
    rw [Nat.totient_mul hcop, Nat.totient_prime hpP, ih fun q hq => hs q (Finset.mem_insert_of_mem hq)]

lemma prod_primes_dvd_of_subset {c E : Finset ℕ} (hc : c ⊆ E) :
    (∏ p ∈ c, p) ∣ (∏ p ∈ E, p) := by
  rw [← Finset.prod_sdiff hc]
  exact dvd_mul_left _ _

/-- Subset of primes in `E` dividing the conductor of `ψ`. -/
noncomputable def condPrimes (E : Finset ℕ) {D : ℕ} (ψ : DirichletCharacter ℂ D) : Finset ℕ :=
  E.filter (fun p => p ∣ ψ.conductor)

/-- Exact characterization of the image of `DirichletCharacter.changeLevel` from `B * ∏_{p ∈ c} p`
    to `B * ∏_{p ∈ E} p`: a character `ψ` lies in the image iff `condPrimes E ψ ⊆ c`! -/
theorem mem_range_changeLevel_iff {B : ℕ} [NeZero B] {E c : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ ¬ p ∣ B) (hc : c ⊆ E)
    (h_dvd : B * ∏ p ∈ c, p ∣ B * ∏ p ∈ E, p)
    (ψ : DirichletCharacter ℂ (B * ∏ p ∈ E, p)) :
    (∃ χ : DirichletCharacter ℂ (B * ∏ p ∈ c, p), DirichletCharacter.changeLevel h_dvd χ = ψ) ↔
      condPrimes E ψ ⊆ c := by
  have hD_ne : B * ∏ p ∈ E, p ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p hp).1)
  have : NeZero (B * ∏ p ∈ E, p) := ⟨hD_ne⟩
  constructor
  · rintro ⟨χ, rfl⟩ p hp
    simp only [condPrimes, Finset.mem_filter] at hp
    rw [DirichletCharacter.conductor_changeLevel] at hp
    have hdvd : p ∣ B * ∏ q ∈ c, q := hp.2.trans χ.conductor_dvd_level
    have hcopB : Nat.Coprime p B := (hE p hp.1).1.coprime_iff_not_dvd.mpr (hE p hp.1).2
    have hdvd_c : p ∣ ∏ q ∈ c, q := hcopB.dvd_of_dvd_mul_left hdvd
    rcases Prime.exists_mem_finset_dvd (hE p hp.1).1.prime hdvd_c with ⟨q, hq, hpq⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hE p hp.1).1 (hE q (hc hq)).1).mp hpq
    exact heq ▸ hq
  · intro hsub
    have hcond_dvd : ψ.conductor ∣ B * ∏ p ∈ c, p := by
      have hfac : B * ∏ p ∈ E, p = (B * ∏ p ∈ c, p) * ∏ p ∈ E \ c, p := by
        rw [mul_assoc, mul_comm (∏ p ∈ c, p), Finset.prod_sdiff hc]
      have hdvd_all : ψ.conductor ∣ (B * ∏ p ∈ c, p) * ∏ p ∈ E \ c, p :=
        hfac ▸ ψ.conductor_dvd_level
      have hcop : Nat.Coprime ψ.conductor (∏ p ∈ E \ c, p) := by
        rw [coprime_prod_primes_iff fun p hp => (hE p (Finset.mem_sdiff.mp hp).1).1]
        intro p hp hp_dvd
        rcases Finset.mem_sdiff.mp hp with ⟨hpE, hpnc⟩
        exact hpnc (hsub (Finset.mem_filter.mpr ⟨hpE, hp_dvd⟩))
      exact hcop.dvd_of_dvd_mul_right hdvd_all
    have hmem : B * ∏ p ∈ c, p ∈ ψ.conductorSet :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ h_dvd).mpr hcond_dvd
    rcases hmem with ⟨h', χ, hEq⟩
    exact ⟨χ, hEq.symm⟩

/-- Exact cardinality of characters mod `B * ∏_{p ∈ E} p` whose conductor primes in `E` equal `u`:
    `|{ψ | condPrimes E ψ = u}| = φ(B) * ∏_{p ∈ u} (p - 2)`! -/
theorem card_condPrimes_eq {B : ℕ} [NeZero B] {E : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B) :
    let D := B * ∏ p ∈ E, p
    ∀ u ⊆ E,
      (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u)).card =
        Nat.totient B * ∏ p ∈ u, (p - 2) := by
  intro D
  have hD_ne : D ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p hp).1)
  have : NeZero D := ⟨hD_ne⟩
  suffices h : ∀ (n : ℕ) (u : Finset ℕ), u.card = n → u ⊆ E →
      (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u)).card =
        Nat.totient B * ∏ p ∈ u, (p - 2) by
    intro u hu; exact h u.card u rfl hu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hcard huE
    set d_u := B * ∏ p ∈ u, p
    have hdu_ne : d_u ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p (huE hp)).1)
    have : NeZero d_u := ⟨hdu_ne⟩
    have hdu_dvd : d_u ∣ D := mul_dvd_mul_left B (prod_primes_dvd_of_subset huE)
    -- Step 1: `∑_{v ⊆ u} |S(v)| = |{ψ | condPrimes E ψ ⊆ u}| = φ(d_u) = φ(B) * ∏_{p ∈ u} (p - 1)`
    have hbi : (u.powerset.biUnion fun v =>
        Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = v)) =
        Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ ⊆ u) := by
      ext ψ
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hvu, heq⟩ => heq ▸ hvu, fun hsub => ⟨condPrimes E ψ, hsub, rfl⟩⟩
    have hsum_card : ∑ v ∈ u.powerset,
        (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = v)).card =
        (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ ⊆ u)).card := by
      rw [← hbi, Finset.card_biUnion]
      intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ψ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have himg_eq : Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ ⊆ u) =
        Finset.univ.image (DirichletCharacter.changeLevel hdu_dvd) := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact (mem_range_changeLevel_iff (fun p hp => ⟨(hE p hp).1, (hE p hp).2.2⟩) huE hdu_dvd ψ).symm
    have hsub_card : (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ ⊆ u)).card =
        Nat.totient B * ∏ p ∈ u, (p - 1) := by
      rw [himg_eq, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hdu_dvd),
        Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      have hcopB : Nat.Coprime B (∏ p ∈ u, p) :=
        (coprime_prod_primes_iff fun p hp => (hE p (huE hp)).1).mpr fun p hp => (hE p (huE hp)).2.2
      rw [Nat.totient_mul hcopB, totient_prod_primes fun p hp => (hE p (huE hp)).1]
    -- Step 2: `∏_{p ∈ u} (p - 1) = ∑_{v ⊆ u} ∏_{p ∈ v} (p - 2)`
    have hbinom : ∏ p ∈ u, (p - 1) = ∑ v ∈ u.powerset, ∏ p ∈ v, (p - 2) := by
      have hrew : ∏ p ∈ u, (p - 1) = ∏ p ∈ u, ((p - 2) + 1) :=
        Finset.prod_congr rfl fun p hp => by have := (hE p (huE hp)).2.1; lia
      rw [hrew, Finset.prod_add]
      refine Finset.sum_congr rfl fun v _ => by simp
    have htot_eq : ∑ v ∈ u.powerset,
        (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = v)).card =
        ∑ v ∈ u.powerset, Nat.totient B * ∏ p ∈ v, (p - 2) := by
      rw [hsum_card, hsub_card, hbinom, Finset.mul_sum]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self u),
        ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self u)] at htot_eq
    have herase_eq : ∑ v ∈ u.powerset.erase u,
        (Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = v)).card =
        ∑ v ∈ u.powerset.erase u, Nat.totient B * ∏ p ∈ v, (p - 2) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases Finset.mem_erase.mp hv with ⟨hne, hvu⟩
      have hsub : v ⊆ u := Finset.mem_powerset.mp hvu
      have hlt : v.card < n := hcard ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact ih v.card hlt v rfl (hsub.trans huE)
    rw [herase_eq] at htot_eq
    exact Nat.add_left_cancel htot_eq

/-- **Master Signed Conductor-Regrouping Triangle Inequality (`abs_conductor_regroup_le`)**:
    regroups `∑_{c ⊆ E} coeff(c) * φ(∏_{p ∈ c} p) * progressionRemCoprime mode N K (B * ∏_{p ∈ c} p)`
    EXACTLY by primitive conductor prime-subset `u = condPrimes E ψ ⊆ E`, yielding the exact
    `upperConductorCoeff coeff E u` cancellation! -/
theorem abs_conductor_regroup_le (mode : WeightMode) {N K B : ℕ} [NeZero B]
    (hNB : Nat.Coprime N B) {E : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B ∧ ¬ p ∣ N ∧ p ∣ K)
    (coeff : Finset ℕ → ℝ) :
    let D := B * ∏ p ∈ E, p
    let E_char : DirichletCharacter ℂ D → ℂ := fun ψ =>
      smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K ψ -
        (if ψ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)
    |∑ c ∈ E.powerset, coeff c * (∏ p ∈ c, ((p : ℝ) - 1)) *
        progressionRemCoprime mode N K (B * ∏ p ∈ c, p)| ≤
      ∑ u ∈ E.powerset, |upperConductorCoeff coeff E u| *
        ((1 / (Nat.totient B : ℝ)) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
            ‖E_char ψ‖) := by
  intro D E_char
  have hD_ne : D ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p hp).1)
  have : NeZero D := ⟨hD_ne⟩
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hphiB_pos : (0 : ℝ) < (Nat.totient B : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hB_pos)
  have hphiB_neC : (Nat.totient B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hB_pos).ne'
  have hND : Nat.Coprime N D :=
    hNB.mul_right ((coprime_prod_primes_iff fun p hp => (hE p hp).1).mpr fun p hp => (hE p hp).2.2.2.1)
  -- Per-subset character expansion pushed up to level `D`
  have hterm : ∀ c ∈ E.powerset,
      ((coeff c * (∏ p ∈ c, ((p : ℝ) - 1)) * progressionRemCoprime mode N K (B * ∏ p ∈ c, p) : ℝ) : ℂ) =
        (1 / (Nat.totient B : ℂ)) * ((coeff c : ℂ) *
          ∑ ψ : DirichletCharacter ℂ D,
            if condPrimes E ψ ⊆ c then (ψ (N : ZMod D))⁻¹ * E_char ψ else 0) := by
    intro c hcP
    have hc : c ⊆ E := Finset.mem_powerset.mp hcP
    set d_c := B * ∏ p ∈ c, p
    have hdc_ne : d_c ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p (hc hp)).1)
    have : NeZero d_c := ⟨hdc_ne⟩
    have hdc_dvd : d_c ∣ D := mul_dvd_mul_left B (prod_primes_dvd_of_subset hc)
    have hcopB_c : Nat.Coprime B (∏ p ∈ c, p) :=
      (coprime_prod_primes_iff fun p hp => (hE p (hc hp)).1).mpr fun p hp => (hE p (hc hp)).2.2.1
    have hNdc : Nat.Coprime N d_c :=
      hNB.mul_right ((coprime_prod_primes_iff fun p hp => (hE p (hc hp)).1).mpr fun p hp => (hE p (hc hp)).2.2.2.1)
    have hphi_dc : Nat.totient d_c = Nat.totient B * ∏ p ∈ c, (p - 1) := by
      rw [Nat.totient_mul hcopB_c, totient_prod_primes fun p hp => (hE p (hc hp)).1]
    have hprod_cast : ((∏ p ∈ c, (p - 1) : ℕ) : ℝ) = ∏ p ∈ c, ((p : ℝ) - 1) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have h3 := (hE p (hc hp)).2.1
      rw [Nat.cast_sub (by lia), Nat.cast_one]
    have hprod_neC : ((∏ p ∈ c, ((p : ℝ) - 1) : ℝ) : ℂ) ≠ 0 := by
      rw [← hprod_cast, Complex.ofReal_natCast, Nat.cast_ne_zero]
      rw [Finset.prod_ne_zero_iff]
      intro p hp; have := (hE p (hc hp)).2.1; lia
    have horth := smoothedPsiAPCoprime_eq_sum_characters (d := d_c) hNdc (modeKernel mode) (N : ℝ) K
    have hNunit : IsUnit (N : ZMod d_c) := (ZMod.isUnit_iff_coprime N d_c).mpr hNdc
    have hrem_c : ((progressionRemCoprime mode N K d_c : ℝ) : ℂ) =
        (1 / (Nat.totient d_c : ℂ)) *
          ∑ χ : DirichletCharacter ℂ d_c, (χ (N : ZMod d_c))⁻¹ *
            (smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
              if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0) := by
      rw [progressionRemCoprime_eq_smoothedPsiAPCoprime]
      push_cast
      rw [horth]
      have hsplit : ∑ χ : DirichletCharacter ℂ d_c, (χ (N : ZMod d_c))⁻¹ *
            (smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
              if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0) =
          (∑ χ : DirichletCharacter ℂ d_c, (χ (N : ZMod d_c))⁻¹ *
            smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ) - (modeVolumeX mode (N : ℝ) : ℂ) := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_eq_single 1]
        · simp [MulChar.one_apply hNunit]
        · intro χ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      rw [hsplit]; ring
    -- Lift `∑ χ mod d_c` to `∑ ψ mod D, if condPrimes E ψ ⊆ c` via `changeLevel hdc_dvd`
    have hcop_iff : ∀ n : ℕ, Nat.Coprime n K → (Nat.Coprime n d_c ↔ Nat.Coprime n D) := fun n hnK => by
      have hnE : Nat.Coprime n (∏ p ∈ E, p) :=
        (coprime_prod_primes_iff fun p hp => (hE p hp).1).mpr fun p hp hpn => by
          have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p hp).2.2.2.2
          exact (hE p hp).1.ne_one (Nat.dvd_one.mp h1)
      have hnc : Nat.Coprime n (∏ p ∈ c, p) :=
        (coprime_prod_primes_iff fun p hp => (hE p (hc hp)).1).mpr fun p hp hpn => by
          have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p (hc hp)).2.2.2.2
          exact (hE p (hc hp)).1.ne_one (Nat.dvd_one.mp h1)
      exact ⟨fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnE,
             fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnc⟩
    have hlift : ∑ χ : DirichletCharacter ℂ d_c, (χ (N : ZMod d_c))⁻¹ *
          (smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
            if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0) =
        ∑ ψ : DirichletCharacter ℂ D,
          if condPrimes E ψ ⊆ c then (ψ (N : ZMod D))⁻¹ * E_char ψ else 0 := by
      rw [← Finset.sum_filter]
      have himg : Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ ⊆ c) =
          Finset.univ.image (DirichletCharacter.changeLevel hdc_dvd) := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact (mem_range_changeLevel_iff (fun p hp => ⟨(hE p hp).1, (hE p hp).2.2.1⟩) hc hdc_dvd ψ).symm
      rw [himg, Finset.sum_image (fun a _ b _ h => DirichletCharacter.changeLevel_injective hdc_dvd h)]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hval : (DirichletCharacter.changeLevel hdc_dvd χ) (N : ZMod D) = χ (N : ZMod d_c) := by
        have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) hdc_dvd
          (Nat.isCoprime_iff_coprime.mpr hND)
        simpa only [Int.cast_natCast] using h
      have hpsi := smoothedPsiCharCoprime_changeLevel (modeKernel mode) (N : ℝ) hdc_dvd χ hcop_iff
      have h1iff : DirichletCharacter.changeLevel hdc_dvd χ = 1 ↔ χ = 1 :=
        DirichletCharacter.changeLevel_eq_one_iff hdc_dvd
      dsimp only [E_char]
      rw [hval, hpsi, h1iff]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hrem_c, hlift]
    have hphi_cast : (Nat.totient d_c : ℂ) = (Nat.totient B : ℂ) * ((∏ p ∈ c, ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [hphi_dc, Nat.cast_mul, ← hprod_cast, Complex.ofReal_natCast]
    rw [hphi_cast]
    field_simp [hphiB_neC, hprod_neC]
  -- Sum over `c ∈ E.powerset`, swap sums, and group `ψ` by `u = condPrimes E ψ ∈ E.powerset`!
  have hsumC : ((∑ c ∈ E.powerset, coeff c * (∏ p ∈ c, ((p : ℝ) - 1)) *
        progressionRemCoprime mode N K (B * ∏ p ∈ c, p) : ℝ) : ℂ) =
      (1 / (Nat.totient B : ℂ)) *
        ∑ u ∈ E.powerset, (upperConductorCoeff coeff E u : ℂ) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
            (ψ (N : ZMod D))⁻¹ * E_char ψ := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ ψ : DirichletCharacter ℂ D,
        (∑ c ∈ E.powerset, (coeff c : ℂ) *
          if condPrimes E ψ ⊆ c then (ψ (N : ZMod D))⁻¹ * E_char ψ else 0) =
        (upperConductorCoeff coeff E (condPrimes E ψ) : ℂ) * ((ψ (N : ZMod D))⁻¹ * E_char ψ) := fun ψ => by
      unfold upperConductorCoeff
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise_of_maps_to (g := condPrimes E) (t := E.powerset)
      (fun ψ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    rw [(Finset.mem_filter.mp hψ).2]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsumC, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (Nat.totient B : ℝ)) *
        ‖∑ u ∈ E.powerset, (upperConductorCoeff coeff E u : ℂ) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
            (ψ (N : ZMod D))⁻¹ * E_char ψ‖
      ≤ (1 / (Nat.totient B : ℝ)) *
          ∑ u ∈ E.powerset, ‖(upperConductorCoeff coeff E u : ℂ) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
              (ψ (N : ZMod D))⁻¹ * E_char ψ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Nat.totient B : ℝ)) *
          ∑ u ∈ E.powerset, |upperConductorCoeff coeff E u| *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
              ‖E_char ψ‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)) (abs_nonneg _)
        rw [norm_mul, norm_char_inv_eq_one_of_coprime ψ hND, one_mul]
    _ = ∑ u ∈ E.powerset, |upperConductorCoeff coeff E u| *
          ((1 / (Nat.totient B : ℝ)) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
              ‖E_char ψ‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring

/-- **Average-Mode (`md = 0, 1`) Conductor-Regrouping Bound**:
    bounds each fiber `condPrimes E ψ = u` by the full character average over `d_u = B * ∏_{p ∈ u} p`,
    weighted by `∏_{p ∈ u} (p - 1)`! -/
theorem abs_conductor_regroup_avg_le (mode : WeightMode) {N K B : ℕ} [NeZero B]
    (hNB : Nat.Coprime N B) {E : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B ∧ ¬ p ∣ N ∧ p ∣ K)
    (coeff : Finset ℕ → ℝ) (F : Finset ℕ → ℝ)
    (hF : ∀ u ⊆ E, upperConductorCoeff coeff E u ≠ 0 →
      let d_u := B * ∏ p ∈ u, p
      (1 / (Nat.totient d_u : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d_u,
          ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
            (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ ≤ F u) :
    |∑ c ∈ E.powerset, coeff c * (∏ p ∈ c, ((p : ℝ) - 1)) *
        progressionRemCoprime mode N K (B * ∏ p ∈ c, p)| ≤
      fullConductorSum (upperConductorCoeff coeff E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * F u) E := by
  set D := B * ∏ p ∈ E, p
  have hD_ne : D ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p hp).1)
  have : NeZero D := ⟨hD_ne⟩
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hphiB_pos : (0 : ℝ) < (Nat.totient B : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hB_pos)
  refine (abs_conductor_regroup_le mode hNB hE coeff).trans ?_
  unfold fullConductorSum
  refine Finset.sum_le_sum fun u huP => ?_
  have hu : u ⊆ E := Finset.mem_powerset.mp huP
  by_cases hcz : upperConductorCoeff coeff E u = 0
  · simp [hcz]
  · rw [mul_comm ((∏ p ∈ u, ((p : ℝ) - 1)) * F u)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set d_u := B * ∏ p ∈ u, p
    have hdu_ne : d_u ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p (hu hp)).1)
    have : NeZero d_u := ⟨hdu_ne⟩
    have hdu_dvd : d_u ∣ D := mul_dvd_mul_left B (prod_primes_dvd_of_subset hu)
    have hcopB_u : Nat.Coprime B (∏ p ∈ u, p) :=
      (coprime_prod_primes_iff fun p hp => (hE p (hu hp)).1).mpr fun p hp => (hE p (hu hp)).2.2.1
    have hphi_du : (Nat.totient d_u : ℝ) = (Nat.totient B : ℝ) * ∏ p ∈ u, ((p : ℝ) - 1) := by
      rw [Nat.totient_mul hcopB_u, totient_prod_primes fun p hp => (hE p (hu hp)).1, Nat.cast_mul, Nat.cast_prod]
      congr 1; refine Finset.prod_congr rfl fun p hp => ?_
      have h3 := (hE p (hu hp)).2.1; rw [Nat.cast_sub (by lia), Nat.cast_one]
    have hprod_pos : (0 : ℝ) < ∏ p ∈ u, ((p : ℝ) - 1) :=
      Finset.prod_pos fun p hp => by
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hE p (hu hp)).2.1
        linarith
    have hsub_fib : Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u) ⊆
        Finset.univ.image (DirichletCharacter.changeLevel hdu_dvd) := by
      intro ψ hψ
      rw [Finset.mem_image]
      have hcond_eq : condPrimes E ψ = u := (Finset.mem_filter.mp hψ).2
      obtain ⟨χ, hχ⟩ := (mem_range_changeLevel_iff (fun p hp => ⟨(hE p hp).1, (hE p hp).2.2.1⟩) hu hdu_dvd ψ).mpr
        (by rw [hcond_eq])
      exact ⟨χ, Finset.mem_univ χ, hχ⟩
    have hcop_iff : ∀ n : ℕ, Nat.Coprime n K → (Nat.Coprime n d_u ↔ Nat.Coprime n D) := fun n hnK => by
      have hnE : Nat.Coprime n (∏ p ∈ E, p) :=
        (coprime_prod_primes_iff fun p hp => (hE p hp).1).mpr fun p hp hpn => by
          have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p hp).2.2.2.2
          exact (hE p hp).1.ne_one (Nat.dvd_one.mp h1)
      have hnu : Nat.Coprime n (∏ p ∈ u, p) :=
        (coprime_prod_primes_iff fun p hp => (hE p (hu hp)).1).mpr fun p hp hpn => by
          have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p (hu hp)).2.2.2.2
          exact (hE p (hu hp)).1.ne_one (Nat.dvd_one.mp h1)
      exact ⟨fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnE,
             fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnu⟩
    have hsum_le : (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
          ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K ψ -
            (if ψ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖) ≤
        ∑ χ : DirichletCharacter ℂ d_u,
          ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
            (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ := by
      calc _ ≤ ∑ ψ ∈ Finset.univ.image (DirichletCharacter.changeLevel hdu_dvd),
              ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K ψ -
                (if ψ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ => norm_nonneg _
        _ = ∑ χ : DirichletCharacter ℂ d_u,
              ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K (DirichletCharacter.changeLevel hdu_dvd χ) -
                (if DirichletCharacter.changeLevel hdu_dvd χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ :=
            Finset.sum_image fun a _ b _ h => DirichletCharacter.changeLevel_injective hdu_dvd h
        _ = _ := Finset.sum_congr rfl fun χ _ => by
            rw [smoothedPsiCharCoprime_changeLevel (modeKernel mode) (N : ℝ) hdu_dvd χ hcop_iff,
              DirichletCharacter.changeLevel_eq_one_iff hdu_dvd]
    have hmul_eq : (1 / (Nat.totient B : ℝ)) = (∏ p ∈ u, ((p : ℝ) - 1)) * (1 / (Nat.totient d_u : ℝ)) := by
      rw [hphi_du]; field_simp [hphiB_pos.ne', hprod_pos.ne']
    calc (1 / (Nat.totient B : ℝ)) * _
        ≤ (1 / (Nat.totient B : ℝ)) * ∑ χ : DirichletCharacter ℂ d_u,
            ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
              (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (∏ p ∈ u, ((p : ℝ) - 1)) * ((1 / (Nat.totient d_u : ℝ)) * ∑ χ : DirichletCharacter ℂ d_u,
            ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
              (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖) := by rw [hmul_eq, mul_assoc]
      _ ≤ (∏ p ∈ u, ((p : ℝ) - 1)) * F u := mul_le_mul_of_nonneg_left (hF u hu hcz) hprod_pos.le

/-- **Primitive-Mode (`md = 2`, `.quad`) Conductor-Regrouping Bound**:
    uses exact fiber cardinality `|{ψ | condPrimes E ψ = u}| = φ(B) * ∏_{p ∈ u} (p - 2)`,
    bounding `u = ∅` via the character average over `B` and each `u ≠ ∅` pointwise over
    nonprincipal `ψ` with `ψ.conductor ∣ B * ∏_{p ∈ u} p`! -/
theorem abs_conductor_regroup_prim_le (mode : WeightMode) {N K B : ℕ} [NeZero B]
    (hNB : Nat.Coprime N B) {E : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B ∧ ¬ p ∣ N ∧ p ∣ K)
    (coeff : Finset ℕ → ℝ) (F : Finset ℕ → ℝ)
    (hF0 : upperConductorCoeff coeff E ∅ ≠ 0 →
      (1 / (Nat.totient B : ℝ)) *
        ∑ χ : DirichletCharacter ℂ B,
          ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
            (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ ≤ F ∅)
    (hFu : ∀ u ⊆ E, u ≠ ∅ → upperConductorCoeff coeff E u ≠ 0 →
      ∀ χ : DirichletCharacter ℂ (B * ∏ p ∈ u, p),
        χ ≠ 1 → ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ‖ ≤ F u) :
    |∑ c ∈ E.powerset, coeff c * (∏ p ∈ c, ((p : ℝ) - 1)) *
        progressionRemCoprime mode N K (B * ∏ p ∈ c, p)| ≤
      fullConductorSum (upperConductorCoeff coeff E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * F u) E := by
  set D := B * ∏ p ∈ E, p
  have hD_ne : D ≠ 0 := mul_ne_zero (NeZero.ne B) (prod_primes_ne_zero fun p hp => (hE p hp).1)
  have : NeZero D := ⟨hD_ne⟩
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hphiB_pos : (0 : ℝ) < (Nat.totient B : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hB_pos)
  refine (abs_conductor_regroup_le mode hNB hE coeff).trans ?_
  unfold fullConductorSum
  refine Finset.sum_le_sum fun u huP => ?_
  have hu : u ⊆ E := Finset.mem_powerset.mp huP
  by_cases hcz : upperConductorCoeff coeff E u = 0
  · simp [hcz]
  · rw [mul_comm ((∏ p ∈ u, ((p : ℝ) - 2)) * F u)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hu0 : u = ∅
    · subst hu0
      simp only [Finset.prod_empty, one_mul]
      have hB_dvd : B ∣ D := dvd_mul_right B _
      have himg : Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = ∅) =
          Finset.univ.image (DirichletCharacter.changeLevel hB_dvd) := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hemp
          have hcop : Nat.Coprime ψ.conductor (∏ p ∈ E, p) := by
            rw [coprime_prod_primes_iff fun p hp => (hE p hp).1]
            intro p hp hdvd
            have hmem : p ∈ condPrimes E ψ := Finset.mem_filter.mpr ⟨hp, hdvd⟩
            rw [hemp] at hmem; simp at hmem
          have hcond_dvd : ψ.conductor ∣ B := hcop.dvd_of_dvd_mul_right ψ.conductor_dvd_level
          rcases (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hB_dvd).mpr hcond_dvd with ⟨_, χ, hEq⟩
          exact ⟨χ, hEq.symm⟩
        · rintro ⟨χ, rfl⟩
          ext p; simp only [condPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hpE hdvd
          rw [DirichletCharacter.conductor_changeLevel] at hdvd
          exact (hE p hpE).2.2.1 (hdvd.trans χ.conductor_dvd_level)
      have hcop_iff : ∀ n : ℕ, Nat.Coprime n K → (Nat.Coprime n B ↔ Nat.Coprime n D) := fun n hnK => by
        have hnE : Nat.Coprime n (∏ p ∈ E, p) :=
          (coprime_prod_primes_iff fun p hp => (hE p hp).1).mpr fun p hp hpn => by
            have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p hp).2.2.2.2
            exact (hE p hp).1.ne_one (Nat.dvd_one.mp h1)
        exact ⟨fun h => h.mul_right hnE, fun h => (Nat.coprime_mul_iff_right.mp h).1⟩
      rw [himg, Finset.sum_image (fun a _ b _ h => DirichletCharacter.changeLevel_injective hB_dvd h)]
      have hcong : ∑ χ : DirichletCharacter ℂ B,
            ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K (DirichletCharacter.changeLevel hB_dvd χ) -
              (if DirichletCharacter.changeLevel hB_dvd χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ =
          ∑ χ : DirichletCharacter ℂ B,
            ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K χ -
              (if χ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ :=
        Finset.sum_congr rfl fun χ _ => by
          rw [smoothedPsiCharCoprime_changeLevel (modeKernel mode) (N : ℝ) hB_dvd χ hcop_iff,
            DirichletCharacter.changeLevel_eq_one_iff hB_dvd]
      rw [hcong]
      exact hF0 hcz
    · have hcard := card_condPrimes_eq (B := B) (E := E) (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1, (hE p hp).2.2.1⟩) u hu
      have hdu_dvd : B * ∏ p ∈ u, p ∣ D := mul_dvd_mul_left B (prod_primes_dvd_of_subset hu)
      have hcop_iff : ∀ n : ℕ, Nat.Coprime n K → (Nat.Coprime n (B * ∏ p ∈ u, p) ↔ Nat.Coprime n D) := fun n hnK => by
        have hnE : Nat.Coprime n (∏ p ∈ E, p) :=
          (coprime_prod_primes_iff fun p hp => (hE p hp).1).mpr fun p hp hpn => by
            have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p hp).2.2.2.2
            exact (hE p hp).1.ne_one (Nat.dvd_one.mp h1)
        have hnu : Nat.Coprime n (∏ p ∈ u, p) :=
          (coprime_prod_primes_iff fun p hp => (hE p (hu hp)).1).mpr fun p hp hpn => by
            have h1 : p ∣ 1 := hnK ▸ Nat.dvd_gcd hpn (hE p (hu hp)).2.2.2.2
            exact (hE p (hu hp)).1.ne_one (Nat.dvd_one.mp h1)
        exact ⟨fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnE,
               fun h => (Nat.coprime_mul_iff_right.mp h).1.mul_right hnu⟩
      have hsum_bd : ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u),
            ‖smoothedPsiCharCoprime (modeKernel mode) (N : ℝ) K ψ -
              (if ψ = 1 then (modeVolumeX mode (N : ℝ) : ℂ) else 0)‖ ≤
          ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u)).card : ℝ) * F u := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun ψ hψ => ?_
        have hcond_eq : condPrimes E ψ = u := (Finset.mem_filter.mp hψ).2
        have hne1 : ψ ≠ 1 := by
          intro h1
          have hemp : condPrimes E ψ = ∅ := by
            ext p; simp only [condPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hpE hp_dvd
            rw [h1, DirichletCharacter.conductor_one] at hp_dvd
            exact (hE p hpE).1.ne_one (Nat.dvd_one.mp hp_dvd)
          exact hu0 (hcond_eq.symm.trans hemp)
        obtain ⟨χ, rfl⟩ := (mem_range_changeLevel_iff (fun p hp => ⟨(hE p hp).1, (hE p hp).2.2.1⟩) hu hdu_dvd ψ).mpr
          (by rw [hcond_eq])
        have hχ_ne1 : χ ≠ 1 := fun h1 => hne1 ((DirichletCharacter.changeLevel_eq_one_iff hdu_dvd).mpr h1)
        simp only [hne1, ↓reduceIte, sub_zero]
        rw [smoothedPsiCharCoprime_changeLevel (modeKernel mode) (N : ℝ) hdu_dvd χ hcop_iff]
        exact hFu u hu hu0 hcz χ hχ_ne1
      have hcardR : ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ D => condPrimes E ψ = u)).card : ℝ) =
          (Nat.totient B : ℝ) * ∏ p ∈ u, ((p : ℝ) - 2) := by
        rw [hcard, Nat.cast_mul, Nat.cast_prod]
        congr 1; refine Finset.prod_congr rfl fun p hp => ?_
        have h3 := (hE p (hu hp)).2.1; rw [Nat.cast_sub (by lia)]; push_cast; rfl
      calc (1 / (Nat.totient B : ℝ)) * _
          ≤ (1 / (Nat.totient B : ℝ)) * (((Nat.totient B : ℝ) * ∏ p ∈ u, ((p : ℝ) - 2)) * F u) := by
            rw [← hcardR]; exact mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = (∏ p ∈ u, ((p : ℝ) - 2)) * F u := by field_simp [hphiB_pos.ne']

/-! ## Section 4: Divisor-Sum Rewriting (`treeDivisorSum`, `rosserDivisorCoeff`, `evalHeadProfileAt`, Volume Deletion) -/

private lemma prod_le_one_of_mem_Icc_audit {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have ht0 : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg fun x hx => (h x (Finset.mem_insert_of_mem hx)).1
    nlinarith

/-- Volume lower bound preserving ANY subset `R` of deleted odd primes `≤ exp(zBin / stepInv)`
    dividing `N`: `volLo18 / OrdS18 ≤ V_N(Z) * ∏_{p ∈ R} (1 - 1 / (p - 1))`! -/
theorem computeVolLo18_le_sieveVolume_mul_deleted {stepInv zBin N : ℕ} {bins18 : ℕ → PrimeBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j))
    {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ (p : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ))) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) *
        ∏ p ∈ R, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  set Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
  have h1 := computeVolLo18_le_prod_survival hb
  have hdisj_bins : Set.PairwiseDisjoint (Finset.Ico 1 (zBin + 1) : Set ℕ)
      (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)) := by
    intro j1 hj1 j2 hj2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1m := mem_oddPrimesInBin_iff.mp hp1
    have h2m := mem_oddPrimesInBin_iff.mp hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : binHi stepInv j1 ≤ binLo stepInv j2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show j1 ≤ j2 - 1 by lia)) (Nat.cast_nonneg _)
      linarith [Real.exp_le_exp.mpr hle, h1m.2.1, h2m.1]
    · have hle : binHi stepInv j2 ≤ binLo stepInv j1 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show j2 ≤ j1 - 1 by lia)) (Nat.cast_nonneg _)
      linarith [Real.exp_le_exp.mpr hle, h2m.2.1, h1m.1]
  have hprod_bi : ∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) =
      ∏ p ∈ (Finset.Ico 1 (zBin + 1)).biUnion (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)),
        (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold oddPrimeBinSurvival
    rw [Finset.prod_biUnion hdisj_bins]
  set U := (Finset.Ico 1 (zBin + 1)).biUnion (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j))
  set S_N := (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  have hSN_sub : S_N ⊆ U := by
    intro p hp
    simp only [S_N, Finset.mem_filter, Finset.mem_range] at hp
    have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
    have hpZ : (p : ℝ) ≤ Z := by
      have hle : p ≤ Nat.floor Z := by lia
      exact (Nat.le_floor_iff hZ0).mp hle
    have hpOdd : Odd p := hp.2.1.odd_of_ne_two fun h2 => hp.2.2 (h2 ▸ even_iff_two_dvd.mp heven)
    have hmem := (mem_allPrimesOfBins_map_fst_iff (zBin := zBin) hsi).mpr ⟨hp.2.1, hpOdd, hpZ⟩
    rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2, hqbin⟩ := mem_allPrimesOfBins_iff.mp hq
    exact Finset.mem_biUnion.mpr ⟨q.2, Finset.mem_Ico.mpr ⟨hq1, by lia⟩, hqbin⟩
  have hR_sub : R ⊆ U := by
    intro p hp
    obtain ⟨hpP, hp3, _, hpZ⟩ := hR p hp
    have hpOdd : Odd p := hpP.odd_of_ne_two (by lia)
    have hmem := (mem_allPrimesOfBins_map_fst_iff (zBin := zBin) hsi).mpr ⟨hpP, hpOdd, hpZ⟩
    rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2, hqbin⟩ := mem_allPrimesOfBins_iff.mp hq
    exact Finset.mem_biUnion.mpr ⟨q.2, Finset.mem_Ico.mpr ⟨hq1, by lia⟩, hqbin⟩
  have hdisj_SNR : Disjoint S_N R := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.2 (hR p hp2).2.2.1
  have hU_sub : S_N ∪ R ⊆ U := Finset.union_subset hSN_sub hR_sub
  have hf_unit : ∀ p ∈ U, 0 ≤ (1 - (1 : ℝ) / ((p : ℝ) - 1)) ∧ (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hbin⟩
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_oddPrimesInBin_iff.mp hbin).2.2.2; lia)
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv0 : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hprod_le : ∏ p ∈ U, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ S_N ∪ R, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_sdiff hU_sub]
    have h1 : ∏ p ∈ U \ (S_N ∪ R), (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 :=
      prod_le_one_of_mem_Icc_audit _ _ fun p hp => hf_unit p (Finset.mem_sdiff.mp hp).1
    have h2 : 0 ≤ ∏ p ∈ S_N ∪ R, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => (hf_unit p (hU_sub hp)).1
    nlinarith
  rw [Finset.prod_union hdisj_SNR] at hprod_le
  exact h1.trans (by rw [hprod_bi]; exact hprod_le)

/-! ### Part 4A: `treeDivisorSum` to `treePrimeCoeff` Bridge -/

private theorem treeDivisorSum_eq_nodes (ps : ℕ → ℕ) (h : ℕ → ℝ) (m : ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (cur : Finset ℕ),
      limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i) →
      OddStoppingTree.checkWellFormed limitIdx T = true →
      treeDivisorSum ps (fun d => h (d * ∏ i ∈ cur, ps i)) T =
        ((treeNodesEven cur T).map fun sc => (sc.1 : ℝ) * h (∏ i ∈ sc.2, ps i)).sum := by
  intro T
  refine OddStoppingTree.rec
    (motive_1 := fun T => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i) →
      OddStoppingTree.checkWellFormed limitIdx T = true →
      treeDivisorSum ps (fun d => h (d * ∏ i ∈ cur, ps i)) T =
        ((treeNodesEven cur T).map fun sc => (sc.1 : ℝ) * h (∏ i ∈ sc.2, ps i)).sum)
    (motive_2 := fun acc => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i) →
      OddStoppingTree.checkAccepted limitIdx acc = true →
      - treeDivisorSumAccepted ps (fun d => h (d * ∏ i ∈ cur, ps i)) acc =
        ((treeNodesAcc cur acc).map fun sc => (sc.1 : ℝ) * h (∏ i ∈ sc.2, ps i)).sum)
    (motive_3 := fun pair => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i) →
      pair.1 < limitIdx → pair.2.length = pair.1 → OddStoppingTree.checkSubs 0 pair.2 = true →
      -(h (ps pair.1 * ∏ i ∈ cur, ps i) -
        treeDivisorSumSubs ps (fun d => h (ps pair.1 * d * ∏ i ∈ cur, ps i)) 0 pair.2) =
      -((1 : ℝ) * h (∏ i ∈ insert pair.1 cur, ps i)) +
        ((treeNodesSubs (insert pair.1 cur) 0 pair.2).map fun sc => (sc.1 : ℝ) * h (∏ i ∈ sc.2, ps i)).sum)
    (motive_4 := fun subs => ∀ k (curOdd : Finset ℕ), k + subs.length ≤ m → (∀ i ∈ curOdd, k + subs.length ≤ i) →
      OddStoppingTree.checkSubs k subs = true →
      treeDivisorSumSubs ps (fun d => h (d * ∏ i ∈ curOdd, ps i)) k subs =
        ((treeNodesSubs curOdd k subs).map fun sc => (sc.1 : ℝ) * h (∏ i ∈ sc.2, ps i)).sum)
    ?_ ?_ ?_ ?_ ?_ ?_ T
  · intro acc ih limitIdx cur hlim hcur hwf
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeDivisorSum, treeNodesEven, List.map_cons, List.sum_cons, Int.cast_one, one_mul, one_mul]
    rw [sub_eq_add_neg, ih limitIdx cur hlim hcur hwf.2]
  · intro limitIdx cur _ _ _; simp [treeDivisorSumAccepted, treeNodesAcc]
  · intro pair rest ihP ihR limitIdx cur hlim hcur hacc
    rcases pair with ⟨j, subs⟩
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    simp only [treeDivisorSumAccepted, treeNodesAcc, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, Int.cast_neg, Int.cast_one]
    have hP := ihP limitIdx cur hlim hcur hacc.1.1.1 hacc.1.1.2 hacc.1.2
    have hR := ihR limitIdx cur hlim hcur hacc.2
    linarith
  · intro j subs ihS limitIdx cur hlim hcur hj hlen hchk
    have hj_not : j ∉ cur := fun hm => by have := hcur j hm; lia
    have hprod : ∏ i ∈ insert j cur, ps i = ps j * ∏ i ∈ cur, ps i := Finset.prod_insert hj_not
    have hcur' : ∀ i ∈ insert j cur, 0 + subs.length ≤ i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · lia
      · have := hcur i hm; lia
    have hS := ihS 0 (insert j cur) (by lia) hcur' hchk
    have hfun : (fun d => h (ps j * d * ∏ i ∈ cur, ps i)) =
        (fun d => h (d * ∏ i ∈ insert j cur, ps i)) := by
      funext d; rw [hprod]; congr 1; ring
    rw [hfun, hS, hprod]; ring
  · intro k curOdd _ _ _; simp [treeDivisorSumSubs, treeNodesSubs]
  · intro sub rest ihSub ihRest k curOdd hkm hcur hchk
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
    simp only [treeDivisorSumSubs, treeNodesSubs, List.map_append, List.sum_append]
    have hk_not : k ∉ curOdd := fun hm => by have := hcur k hm; simp only [List.length_cons] at this; lia
    have hprod : ∏ i ∈ insert k curOdd, ps i = ps k * ∏ i ∈ curOdd, ps i := Finset.prod_insert hk_not
    have hcurSub : ∀ i ∈ insert k curOdd, k ≤ i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · exact le_rfl
      · have := hcur i hm; simp only [List.length_cons] at this; lia
    have hSub := ihSub k (insert k curOdd) (by simp only [List.length_cons] at hkm; lia) hcurSub hchk.1
    have hRest := ihRest (k + 1) curOdd (by simp only [List.length_cons] at hkm; lia)
      (fun i hi => by have := hcur i hi; simp only [List.length_cons] at this; lia) hchk.2
    have hfun : (fun d => h (ps k * d * ∏ i ∈ curOdd, ps i)) =
        (fun d => h (d * ∏ i ∈ insert k curOdd, ps i)) := by
      funext d; rw [hprod]; congr 1; ring
    rw [hfun, hSub, hRest]

private theorem treeNodesEven_subset_range (m : ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (cur : Finset ℕ),
      limitIdx ≤ m → (∀ i ∈ cur, i < m) →
      OddStoppingTree.checkWellFormed limitIdx T = true →
      ∀ sc ∈ treeNodesEven cur T, ∀ i ∈ sc.2, i < m := by
  intro T
  refine OddStoppingTree.rec
    (motive_1 := fun T => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, i < m) →
      OddStoppingTree.checkWellFormed limitIdx T = true →
      ∀ sc ∈ treeNodesEven cur T, ∀ i ∈ sc.2, i < m)
    (motive_2 := fun acc => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, i < m) →
      OddStoppingTree.checkAccepted limitIdx acc = true →
      ∀ sc ∈ treeNodesAcc cur acc, ∀ i ∈ sc.2, i < m)
    (motive_3 := fun pair => ∀ limitIdx (cur : Finset ℕ), limitIdx ≤ m → (∀ i ∈ cur, i < m) →
      pair.1 < limitIdx → pair.2.length = pair.1 → OddStoppingTree.checkSubs 0 pair.2 = true →
      ∀ sc ∈ treeNodesSubs (insert pair.1 cur) 0 pair.2, ∀ i ∈ sc.2, i < m)
    (motive_4 := fun subs => ∀ k (curOdd : Finset ℕ), k + subs.length ≤ m → (∀ i ∈ curOdd, i < m) →
      OddStoppingTree.checkSubs k subs = true →
      ∀ sc ∈ treeNodesSubs curOdd k subs, ∀ i ∈ sc.2, i < m)
    ?_ ?_ ?_ ?_ ?_ ?_ T
  · intro acc ih limitIdx cur hlim hcur hwf sc hsc
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeNodesEven, List.mem_cons] at hsc
    rcases hsc with rfl | hrest
    · exact hcur
    · exact ih limitIdx cur hlim hcur hwf.2 sc hrest
  · intro _ _ _ _ _ _ h; simp [treeNodesAcc] at h
  · intro pair rest ihP ihR limitIdx cur hlim hcur hacc sc hsc
    rcases pair with ⟨j, subs⟩
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    simp only [treeNodesAcc, List.mem_cons, List.mem_append] at hsc
    rcases hsc with rfl | (h1 | h2)
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hm <;> [lia; exact hcur i hm]
    · exact ihP limitIdx cur hlim hcur hacc.1.1.1 hacc.1.1.2 hacc.1.2 sc h1
    · exact ihR limitIdx cur hlim hcur hacc.2 sc h2
  · intro j subs ihS limitIdx cur hlim hcur hj hlen hchk sc hsc
    refine ihS 0 (insert j cur) (by lia) ?_ hchk sc hsc
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | hm <;> [lia; exact hcur i hm]
  · intro _ _ _ _ _ _ h; simp [treeNodesSubs] at h
  · intro sub rest ihSub ihRest k curOdd hkm hcur hchk sc hsc
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
    simp only [treeNodesSubs, List.mem_append] at hsc
    rcases hsc with h1 | h2
    · refine ihSub k (insert k curOdd) (by simp only [List.length_cons] at hkm; lia) ?_ hchk.1 sc h1
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hm
      · simp only [List.length_cons] at hkm; lia
      · exact hcur i hm
    · exact ihRest (k + 1) curOdd (by simp only [List.length_cons] at hkm; lia) hcur hchk.2 sc h2

/-- Exact prime-set expansion of `OrdinaryBudget.treeDivisorSum` into `treePrimeCoeff T` over
    `E_N = E \ {p ∈ E | p ∣ N}`! -/
theorem treeDivisorSum_eq_sum_treePrimeCoeff {m N : ℕ} (hm : m ≤ 52)
    (T : OddStoppingTree) (hwf : OddStoppingTree.WellFormed m T) (g : ℕ → ℝ) :
    let ps : ℕ → ℕ := fun i => oddPrimes52.getD i 3
    let E : Finset ℕ := (Finset.range m).image ps
    let E_N : Finset ℕ := E \ E.filter (fun p => p ∣ N)
    treeDivisorSum ps (fun d => if Nat.Coprime d N then g d else 0) T =
      ∑ c ∈ E_N.powerset, treePrimeCoeff T c * (∏ p ∈ c, ((p : ℝ) - 1)) * g (∏ p ∈ c, p) := by
  intro ps E E_N
  have hps_inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, ps i = ps j → i = j := by
    intro i hi j hj heq
    by_contra hne
    exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) hne heq
  have h1 := treeDivisorSum_eq_nodes ps (fun d => if Nat.Coprime d N then g d else 0) m T m ∅
    le_rfl (fun _ h => by simp at h) hwf
  simp only [Finset.prod_empty, mul_one] at h1
  rw [h1]
  have hnodes : ∀ sc ∈ treeNodesEven ∅ T, ∀ i ∈ sc.2, i < m :=
    treeNodesEven_subset_range m T m ∅ le_rfl (fun _ h => by simp at h) hwf
  -- Expand `∑ c ∈ E_N.powerset, treePrimeCoeff T c * ...` by swapping the finite sum with `List.sum`!
  unfold treePrimeCoeff
  have hswap : ∀ l : List (ℤ × Finset ℕ), (∀ sc ∈ l, ∀ i ∈ sc.2, i < m) →
      (∑ c ∈ E_N.powerset,
        (l.map fun sc => if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum *
          (∏ p ∈ c, ((p : ℝ) - 1)) * g (∏ p ∈ c, p)) =
      (l.map fun sc => (sc.1 : ℝ) * if Nat.Coprime (∏ i ∈ sc.2, ps i) N then g (∏ i ∈ sc.2, ps i) else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons sc rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      congr 1
      have hsc_m : ∀ i ∈ sc.2, i < m := hl sc List.mem_cons_self
      have hprod_eq : ∏ i ∈ sc.2, ps i = ∏ p ∈ sc.2.image ps, p :=
        (Finset.prod_image (f := id) fun a ha b hb h => hps_inj a (Finset.mem_range.mpr (hsc_m a ha))
          b (Finset.mem_range.mpr (hsc_m b hb)) h).symm
      have hphi_eq : (idxPhi sc.2 : ℝ) = ∏ p ∈ sc.2.image ps, ((p : ℝ) - 1) := by
        unfold idxPhi
        rw [Nat.cast_prod, Finset.prod_image fun a ha b hb h =>
          hps_inj a (Finset.mem_range.mpr (hsc_m a ha)) b (Finset.mem_range.mpr (hsc_m b hb)) h]
        refine Finset.prod_congr rfl fun i hi => ?_
        have h3 := (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (hsc_m i hi) hm)).2
        rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hphi_pos : (0 : ℝ) < (idxPhi sc.2 : ℝ) := by
        rw [hphi_eq]
        exact Finset.prod_pos fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (hsc_m i hi) hm)).2
          linarith
      have hcop_iff : Nat.Coprime (∏ i ∈ sc.2, ps i) N ↔ sc.2.image ps ⊆ E_N := by
        rw [hprod_eq, Nat.coprime_comm, coprime_prod_primes_iff (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (hsc_m i hi) hm)).1)]
        constructor
        · intro hnd p hp
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hsc_m i hi), rfl⟩,
            by simp [hnd (ps i) hp]⟩
        · intro hsub p hp
          have hsd := Finset.mem_sdiff.mp (hsub hp)
          simpa [hsd.1] using hsd.2
      by_cases hsub : sc.2.image ps ⊆ E_N
      · have hcop : Nat.Coprime (∏ i ∈ sc.2, ps i) N := hcop_iff.mpr hsub
        rw [Finset.sum_eq_single (sc.2.image ps)]
        · have hite : (if Nat.Coprime (∏ i ∈ sc.2, ps i) N then g (∏ i ∈ sc.2, ps i) else 0) =
              g (∏ i ∈ sc.2, ps i) := by simp [hcop]
          rw [hite]
          simp only [↓reduceIte, hprod_eq, ← hphi_eq]
          field_simp [hphi_pos.ne']
        · intro c _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr hsub) hnot
      · have hncop : ¬ Nat.Coprime (∏ i ∈ sc.2, ps i) N := fun h => hsub (hcop_iff.mp h)
        simp only [hncop, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero
        intro c hc
        have hne : sc.2.image ps ≠ c := fun heq => hsub (heq ▸ Finset.mem_powerset.mp hc)
        simp [hne]
  exact (hswap (treeNodesEven ∅ T) hnodes).symm

/-! ### Part 4B: `rosserDivisorCoeff` & Tail-plus-Head Split -/

/-- Exact prime-subset Rosser coefficient `λ^±(∏_{p ∈ c} p) / φ(∏_{p ∈ c} p)` on a head prime list. -/
noncomputable def rosserDivisorCoeff : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → ℝ
  | _, _, [], c => if c = ∅ then 1 else 0
  | false, k, (p, cost) :: rest, c =>
    rosserDivisorCoeff false k rest c -
      if cost ≤ k ∧ 3 * cost < k ∧ p ∈ c then
        (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff true (k - cost) rest (c.erase p)
      else 0
  | true, k, (p, cost) :: rest, c =>
    rosserDivisorCoeff true k rest c -
      if cost ≤ k ∧ p ∈ c then
        (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff false (k - cost) rest (c.erase p)
      else 0

theorem rosserDivisorCoeff_eq_zero_of_not_subset (head : List (ℕ × ℕ)) :
    ∀ (side : Bool) (k : ℕ) (c : Finset ℕ),
      ¬ c ⊆ (head.map Prod.fst).toFinset → rosserDivisorCoeff side k head c = 0 := by
  induction head with
  | nil =>
    intro side k c hnot
    have hne : c ≠ ∅ := fun h => hnot (h ▸ Finset.empty_subset _)
    simp [rosserDivisorCoeff, hne]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side k c hnot
    have hnot_rest : ¬ c ⊆ (rest.map Prod.fst).toFinset := fun hsub =>
      hnot (hsub.trans (by intro q hq; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]; exact Or.inr hq))
    have hnot_er : ¬ c.erase p ⊆ (rest.map Prod.fst).toFinset := fun hsub => by
      apply hnot
      intro q hq
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr (hsub (Finset.mem_erase.mpr ⟨hqp, hq⟩))
    cases side with
    | false =>
      simp only [rosserDivisorCoeff, ih false k c hnot_rest, ih true (k - cost) (c.erase p) hnot_er,
        mul_zero, ite_self, sub_self]
    | true =>
      simp only [rosserDivisorCoeff, ih true k c hnot_rest, ih false (k - cost) (c.erase p) hnot_er,
        mul_zero, ite_self, sub_self]

theorem rosserDivisorCoeff_filter_eq (P : ℕ → Bool) (head : List (ℕ × ℕ)) :
    ∀ (side : Bool) (k : ℕ) (c : Finset ℕ),
      (∀ q ∈ c, P q = true) →
      rosserDivisorCoeff side k (head.filter fun r => P r.1) c = rosserDivisorCoeff side k head c := by
  induction head with
  | nil => intro _ _ _ _; rfl
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side k c hcP
    have herP : ∀ q ∈ c.erase p, P q = true := fun q hq => hcP q (Finset.mem_of_mem_erase hq)
    by_cases hp : P p = true
    · simp only [List.filter_cons, hp, ↓reduceIte]
      cases side <;> simp only [rosserDivisorCoeff, ih _ _ c hcP, ih _ _ (c.erase p) herP]
    · have hpf : P p = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte]
      have hp_not : p ∉ c := fun hm => hp (hcP p hm)
      cases side <;> simp only [rosserDivisorCoeff, hp_not, and_false, ↓reduceIte, sub_zero, ih _ _ c hcP]

theorem rosserDivisorSum_eq_sum_coeff (head : List (ℕ × ℕ)) :
    (head.map Prod.fst).Nodup →
    (∀ q ∈ head, 3 ≤ q.1) →
    ∀ (f : ℕ → ℝ) (side : Bool) (k : ℕ),
      rosserDivisorSum f side k head =
        ∑ c ∈ (head.map Prod.fst).toFinset.powerset,
          rosserDivisorCoeff side k head c * (∏ p ∈ c, ((p : ℝ) - 1)) * f (∏ p ∈ c, p) := by
  induction head with
  | nil => intro _ _ f side k; simp [rosserDivisorSum, rosserDivisorCoeff]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro hnod h3 f side k
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hp_not_E : p ∉ (rest.map Prod.fst).toFinset := by simpa using hnod.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3 (p, cost) List.mem_cons_self
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hrest3 : ∀ q ∈ rest, 3 ≤ q.1 := fun q hq => h3 q (List.mem_cons_of_mem _ hq)
    set E' := (rest.map Prod.fst).toFinset
    have hpow_split : (insert p E').powerset =
        E'.powerset ∪ E'.powerset.image (insert p) := Finset.powerset_insert E' p
    have hdisj : Disjoint E'.powerset (E'.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc2 with ⟨c', _, rfl⟩
      exact hp_not_E (Finset.mem_powerset.mp hc1 (Finset.mem_insert_self p c'))
    have hinj : Set.InjOn (insert p) (E'.powerset : Set (Finset ℕ)) := by
      intro c1 hc1 c2 hc2 heq
      have h1 : p ∉ c1 := fun hm => hp_not_E (Finset.mem_powerset.mp hc1 hm)
      have h2 : p ∉ c2 := fun hm => hp_not_E (Finset.mem_powerset.mp hc2 hm)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
    have hRHS_split : ∀ (cond : Prop) [Decidable cond] (side' : Bool),
        (∑ c ∈ (insert p E').powerset,
          (rosserDivisorCoeff side k rest c -
            if cond ∧ p ∈ c then (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff side' (k - cost) rest (c.erase p) else 0) *
            (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q)) =
        (∑ c ∈ E'.powerset, rosserDivisorCoeff side k rest c * (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q)) -
          if cond then
            ∑ c ∈ E'.powerset, rosserDivisorCoeff side' (k - cost) rest c * (∏ q ∈ c, ((q : ℝ) - 1)) * f (p * ∏ q ∈ c, q)
          else 0 := by
      intro cond _ side'
      rw [hpow_split, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hleft : ∑ c ∈ E'.powerset,
            (rosserDivisorCoeff side k rest c -
              if cond ∧ p ∈ c then (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff side' (k - cost) rest (c.erase p) else 0) *
              (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q) =
          ∑ c ∈ E'.powerset, rosserDivisorCoeff side k rest c * (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hpn : p ∉ c := fun hm => hp_not_E (Finset.mem_powerset.mp hc hm)
        simp [hpn]
      have hright : ∑ c ∈ E'.powerset,
            (rosserDivisorCoeff side k rest (insert p c) -
              if cond ∧ p ∈ insert p c then
                (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff side' (k - cost) rest ((insert p c).erase p)
              else 0) *
              (∏ q ∈ insert p c, ((q : ℝ) - 1)) * f (∏ q ∈ insert p c, q) =
          -(if cond then
              ∑ c ∈ E'.powerset, rosserDivisorCoeff side' (k - cost) rest c * (∏ q ∈ c, ((q : ℝ) - 1)) * f (p * ∏ q ∈ c, q)
            else 0) := by
        have hsum_neg : ∑ c ∈ E'.powerset,
              (rosserDivisorCoeff side k rest (insert p c) -
                if cond ∧ p ∈ insert p c then
                  (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff side' (k - cost) rest ((insert p c).erase p)
                else 0) *
                (∏ q ∈ insert p c, ((q : ℝ) - 1)) * f (∏ q ∈ insert p c, q) =
            ∑ c ∈ E'.powerset,
              if cond then -(rosserDivisorCoeff side' (k - cost) rest c * (∏ q ∈ c, ((q : ℝ) - 1)) * f (p * ∏ q ∈ c, q))
              else 0 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hpn : p ∉ c := fun hm => hp_not_E (Finset.mem_powerset.mp hc hm)
          have hnot_sub : ¬ insert p c ⊆ E' := fun hs => hp_not_E (hs (Finset.mem_insert_self p c))
          rw [rosserDivisorCoeff_eq_zero_of_not_subset rest side k (insert p c) hnot_sub,
            Finset.erase_insert hpn, Finset.prod_insert hpn, Finset.prod_insert hpn]
          simp only [Finset.mem_insert_self, and_true]
          by_cases hcd : cond
          · simp only [hcd, ↓reduceIte]; field_simp [hp1_ne]; ring
          · simp only [hcd, ↓reduceIte, sub_self, zero_mul]
        rw [hsum_neg]
        by_cases hcd : cond
        · simp only [hcd, ↓reduceIte, Finset.sum_neg_distrib]
        · simp [hcd]
      rw [hleft, hright, sub_eq_add_neg]
    simp only [List.map_cons, List.toFinset_cons]
    cases side with
    | false =>
      simp only [rosserDivisorSum, rosserDivisorCoeff]
      have hsp := hRHS_split (cost ≤ k ∧ 3 * cost < k) true
      have heq_rhs : (∑ c ∈ (insert p E').powerset,
          (rosserDivisorCoeff false k rest c -
            if cost ≤ k ∧ 3 * cost < k ∧ p ∈ c then
              (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff true (k - cost) rest (c.erase p)
            else 0) * (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q)) =
          (∑ c ∈ (insert p E').powerset,
          (rosserDivisorCoeff false k rest c -
            if (cost ≤ k ∧ 3 * cost < k) ∧ p ∈ c then
              (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff true (k - cost) rest (c.erase p)
            else 0) * (∏ q ∈ c, ((q : ℝ) - 1)) * f (∏ q ∈ c, q)) := by
        refine Finset.sum_congr rfl fun c _ => by simp only [and_assoc]
      rw [heq_rhs, hsp, ih hnod.2 hrest3 f false k, ih hnod.2 hrest3 (fun d => f (p * d)) true (k - cost)]
    | true =>
      simp only [rosserDivisorSum, rosserDivisorCoeff]
      rw [hRHS_split (cost ≤ k) false, ih hnod.2 hrest3 f true k,
        ih hnod.2 hrest3 (fun d => f (p * d)) false (k - cost)]

/-- Any subset `c` in the support of `rosserDivisorCoeff side k head` has total bin cost `≤ k`. -/
theorem rosserDivisorCoeff_support_cost (head : List (ℕ × ℕ)) :
    (head.map Prod.fst).Nodup →
    ∀ (side : Bool) (k : ℕ) (c : Finset ℕ),
      rosserDivisorCoeff side k head c ≠ 0 →
      c ⊆ (head.map Prod.fst).toFinset ∧ (head.map fun q => if q.1 ∈ c then q.2 else 0).sum ≤ k := by
  induction head with
  | nil =>
    intro _ side k c hne
    by_cases hc : c = ∅
    · subst hc; simp
    · simp [rosserDivisorCoeff, hc] at hne
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro hnod side k c hne
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hp_not_E : p ∉ (rest.map Prod.fst).toFinset := by simpa using hnod.1
    by_cases hpc : p ∈ c
    · have hnot_rest : ¬ c ⊆ (rest.map Prod.fst).toFinset := fun hs => hp_not_E (hs hpc)
      have hzero_r := rosserDivisorCoeff_eq_zero_of_not_subset rest side k c hnot_rest
      have her_sum : (rest.map fun q => if q.1 ∈ c then q.2 else 0).sum =
          (rest.map fun q => if q.1 ∈ c.erase p then q.2 else 0).sum := by
        congr 1; refine List.map_congr_left fun q hq => ?_
        have hqp : q.1 ≠ p := fun heq => hnod.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [Finset.mem_erase, hqp]
      cases side with
      | false =>
        simp only [rosserDivisorCoeff, hzero_r, zero_sub, neg_ne_zero] at hne
        by_cases hcond : cost ≤ k ∧ 3 * cost < k
        · simp only [hcond, hpc, and_self, ↓reduceIte] at hne
          have hrc : rosserDivisorCoeff true (k - cost) rest (c.erase p) ≠ 0 := right_ne_zero_of_mul hne
          obtain ⟨hsub, hcost⟩ := ih hnod.2 true (k - cost) (c.erase p) hrc
          refine ⟨fun q hq => by
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
            by_cases hqp : q = p; · exact Or.inl hqp
            · exact Or.inr (hsub (Finset.mem_erase.mpr ⟨hqp, hq⟩)), ?_⟩
          simp only [List.map_cons, List.sum_cons, hpc, ↓reduceIte, her_sum]; lia
        · exfalso; apply hne; simp only [hpc, and_true]; simp [hcond]
      | true =>
        simp only [rosserDivisorCoeff, hzero_r, zero_sub, neg_ne_zero] at hne
        by_cases hcond : cost ≤ k
        · simp only [hcond, hpc, and_self, ↓reduceIte] at hne
          have hrc : rosserDivisorCoeff false (k - cost) rest (c.erase p) ≠ 0 := right_ne_zero_of_mul hne
          obtain ⟨hsub, hcost⟩ := ih hnod.2 false (k - cost) (c.erase p) hrc
          refine ⟨fun q hq => by
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
            by_cases hqp : q = p; · exact Or.inl hqp
            · exact Or.inr (hsub (Finset.mem_erase.mpr ⟨hqp, hq⟩)), ?_⟩
          simp only [List.map_cons, List.sum_cons, hpc, ↓reduceIte, her_sum]; lia
        · exfalso; apply hne; simp [hcond]
    · have hrc : rosserDivisorCoeff side k rest c ≠ 0 := by
        cases side <;> simp only [rosserDivisorCoeff, hpc, and_false, ↓reduceIte, sub_zero] at hne <;> exact hne
      obtain ⟨hsub, hcost⟩ := ih hnod.2 side k c hrc
      refine ⟨hsub.trans (by intro q hq; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]; exact Or.inr hq), ?_⟩
      simp only [List.map_cons, List.sum_cons, hpc, ↓reduceIte, zero_add]; exact hcost

/-- Generic tail-plus-head triangle inequality propagating any head-block remainder bound
    across `tail ++ head` into `rosserWeightedCount` and `rosserWeightedDeg`! -/
theorem abs_rosserDivisorSum_append_le
    (Valid : ℕ → ℕ → ℕ → Prop) (g : ℕ → ℝ) (hb0 b1 hd0 d1 : ℕ → ℝ) (C_const C_slope : ℝ)
    (head tail : List (ℕ × ℕ))
    (hstep : ∀ q ∈ tail, ∀ B c_t k, Valid B c_t k → q.2 ≤ k → Valid (B * q.1) (c_t + q.2) (k - q.2))
    (hbase : ∀ B c_t side k, Valid B c_t k →
      |rosserDivisorSum (fun d => g (B * d)) side k head| ≤
        C_const * (if side then b1 k else hb0 k) +
        C_slope * ((if side then d1 k else hd0 k) + (c_t : ℝ) * (if side then b1 k else hb0 k))) :
    ∀ B c_t side k, Valid B c_t k →
      |rosserDivisorSum (fun d => g (B * d)) side k (tail ++ head)| ≤
        C_const * rosserWeightedCount hb0 b1 side k tail +
        C_slope * (rosserWeightedDeg hb0 b1 hd0 d1 side k tail +
          (c_t : ℝ) * rosserWeightedCount hb0 b1 side k tail) := by
  induction tail with
  | nil =>
    intro B c_t side k hv
    cases side with
    | false => simpa only [List.nil_append, rosserWeightedCount, rosserWeightedDeg, Bool.false_eq_true, ↓reduceIte] using hbase B c_t false k hv
    | true => simpa only [List.nil_append, rosserWeightedCount, rosserWeightedDeg, ↓reduceIte] using hbase B c_t true k hv
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    have hstep_r : ∀ q ∈ rest, ∀ B c_t k, Valid B c_t k → q.2 ≤ k → Valid (B * q.1) (c_t + q.2) (k - q.2) :=
      fun q hq => hstep q (List.mem_cons_of_mem _ hq)
    intro B c_t side k hv
    have hskip := ih hstep_r B c_t side k hv
    cases side with
    | false =>
      simp only [List.cons_append, rosserDivisorSum, rosserWeightedCount, rosserWeightedDeg]
      by_cases hcond : cost ≤ k ∧ 3 * cost < k
      · simp only [hcond, and_self, ↓reduceIte]
        have htake := ih hstep_r (B * p) (c_t + cost) true (k - cost)
          (hstep (p, cost) List.mem_cons_self B c_t k hv hcond.1)
        have hfun : (fun d => g (B * (p * d))) = (fun d => g ((B * p) * d)) := by
          funext d; rw [mul_assoc]
        rw [hfun]
        have htri := abs_sub (rosserDivisorSum (fun d => g (B * d)) false k (rest ++ head))
          (rosserDivisorSum (fun d => g (B * p * d)) true (k - cost) (rest ++ head))
        push_cast at htake
        linarith
      · simp only [hcond, ↓reduceIte, sub_zero, add_zero]
        exact hskip
    | true =>
      simp only [List.cons_append, rosserDivisorSum, rosserWeightedCount, rosserWeightedDeg]
      by_cases hcond : cost ≤ k
      · simp only [hcond, ↓reduceIte]
        have htake := ih hstep_r (B * p) (c_t + cost) false (k - cost)
          (hstep (p, cost) List.mem_cons_self B c_t k hv hcond)
        have hfun : (fun d => g (B * (p * d))) = (fun d => g ((B * p) * d)) := by
          funext d; rw [mul_assoc]
        rw [hfun]
        have htri := abs_sub (rosserDivisorSum (fun d => g (B * d)) true k (rest ++ head))
          (rosserDivisorSum (fun d => g (B * p * d)) false (k - cost) (rest ++ head))
        push_cast at htake
        linarith
      · simp only [hcond, ↓reduceIte, sub_zero, add_zero]
        exact hskip

/-! ### Part 4C: Exact `allPrimesOfBins` Head-Block Identity & `evalHeadProfileAt` Soundness -/

private lemma exp_neg_ge_poly3 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have hg_mono : MonotoneOn (fun t : ℝ => -Real.exp (-t) + (1 - t + t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t) + (1 - t + t ^ 2 / 2))
          (Real.exp (-x) - (1 - x)) x := by
        have h_e : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
          (hasDerivAt_id x).neg.exp
        have h_p : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (0 - 1 + (2 * x ^ 1) / 2) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add (((hasDerivAt_pow 2 x).div_const 2))
        convert h_e.neg.add h_p using 1; ring
      rw [hd.deriv]
      rw [interior_Ici] at hx
      exact h1 x (le_of_lt hx)
  have hg0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + (1 - t + t ^ 2 / 2) := fun t ht => by
    have := hg_mono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    simpa using this
  have hf_mono : MonotoneOn (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
          (-Real.exp (-x) + (1 - x + x ^ 2 / 2)) x := by
        have h_e : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
          (hasDerivAt_id x).neg.exp
        have h_p : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
            (0 - 1 + (2 * x ^ 1) / 2 - (3 * x ^ 2) / 6) x :=
          (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub
            ((hasDerivAt_pow 3 x).div_const 6)
        convert h_e.sub h_p using 1; ring
      rw [hd.deriv]
      rw [interior_Ici] at hx
      exact hg0 x (le_of_lt hx)
  have hf := hf_mono (le_rfl : (0 : ℝ) ≤ 0) hu hu
  simpa using hf

/-- Pure-integer upper bound check for `Real.exp (num / den) < p` using 16th-power order-3 Padé/Taylor! -/
private def checkExpDivLtNat (num den p : ℕ) : Bool :=
  if den == 0 then false
  else
    let D : ℤ := 16 * (den : ℤ)
    let den3 : ℤ := 6 * D ^ 3
    let num3 : ℤ := 6 * D ^ 3 - 6 * (num : ℤ) * D ^ 2 + 3 * (num : ℤ) ^ 2 * D - (num : ℤ) ^ 3
    bltInt 0 num3 && bltInt (den3 ^ 16) ((p : ℤ) * num3 ^ 16)

private theorem checkExpDivLtNat_sound {num den p : ℕ} (h : checkExpDivLtNat num den p = true) :
    0 < den ∧ Real.exp ((num : ℝ) / (den : ℝ)) < (p : ℝ) := by
  unfold checkExpDivLtNat at h
  by_cases hd0 : den = 0
  · simp [hd0] at h
  · have hdp : 0 < den := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bltInt_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨hnum_pos, hpow_lt⟩
    refine ⟨hdp, ?_⟩
    set D : ℤ := 16 * (den : ℤ)
    set t : ℝ := (num : ℝ) / (D : ℝ)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hD_pos.le
    have hpoly_eq : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 =
        (((6 * D ^ 3 - 6 * (num : ℤ) * D ^ 2 + 3 * (num : ℤ) ^ 2 * D - (num : ℤ) ^ 3 : ℤ) : ℝ)) /
          (((6 * D ^ 3 : ℤ) : ℝ)) := by
      dsimp [t]; push_cast; field_simp [hD_pos.ne']; ring
    have hden3_pos : (0 : ℝ) < ((6 * D ^ 3 : ℤ) : ℝ) := by push_cast; positivity
    have hnum3_pos : (0 : ℝ) < ((6 * D ^ 3 - 6 * (num : ℤ) * D ^ 2 + 3 * (num : ℤ) ^ 2 * D - (num : ℤ) ^ 3 : ℤ) : ℝ) := by
      exact_mod_cast hnum_pos
    have hpoly_pos : 0 < 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
      rw [hpoly_eq]; exact div_pos hnum3_pos hden3_pos
    have hexp_t : Real.exp t ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6)⁻¹ := by
      rw [← inv_inv (Real.exp t), ← Real.exp_neg]
      exact inv_anti₀ hpoly_pos (exp_neg_ge_poly3 ht0)
    have hexp16 : Real.exp ((num : ℝ) / (den : ℝ)) = (Real.exp t) ^ 16 := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [t, D]; push_cast; field_simp [Nat.cast_ne_zero.mpr hd0]
    have hpow_le : (Real.exp t) ^ 16 ≤ ((1 - t + t ^ 2 / 2 - t ^ 3 / 6)⁻¹) ^ 16 :=
      pow_le_pow_left₀ (Real.exp_pos t).le hexp_t 16
    have hpow_ltR : (((6 * D ^ 3 : ℤ) : ℝ) ^ 16) <
        (p : ℝ) * (((6 * D ^ 3 - 6 * (num : ℤ) * D ^ 2 + 3 * (num : ℤ) ^ 2 * D - (num : ℤ) ^ 3 : ℤ) : ℝ) ^ 16) := by
      exact_mod_cast hpow_lt
    have hinv_lt : ((1 - t + t ^ 2 / 2 - t ^ 3 / 6)⁻¹) ^ 16 < (p : ℝ) := by
      rw [hpoly_eq, inv_div, div_pow, div_lt_iff₀ (pow_pos hnum3_pos 16)]
      linarith
    rw [hexp16]
    exact lt_of_le_of_lt hpow_le hinv_lt

/-- Pure-integer lower bound check for `p ≤ Real.exp (num / den)` via `expPosLo20` (`e < 30`)! -/
private def checkNatLeExpDivTight (p num den : ℕ) : Bool :=
  if den == 0 then false
  else
    let ⟨m, e⟩ := expPosLo20 num den
    if bleInt m 0 then false
    else if bleInt 0 e then !bleInt 30 e && bleInt (p : ℤ) (m * pow10Int e.toNat)
    else let negE := (-e).toNat; !(negE > 30) && bleInt ((p : ℤ) * pow10Int negE) m

private theorem checkNatLeExpDiv_lt30 {p num den : ℕ}
    (h : checkNatLeExpDivTight p num den = true) :
    (p : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold checkNatLeExpDivTight at h
  by_cases hd0 : den = 0
  · simp [hd0] at h
  · have hdp : 0 < den := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte] at h
    have hexp := expPosLo20_sound num hdp
    generalize expPosLo20 num den = me at hexp h
    rcases me with ⟨m, e⟩
    rcases hexp with ⟨hm_pos, hexp_le⟩
    have hm_f : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hm_pos)
    simp only [hm_f, Bool.false_eq_true, ↓reduceIte] at h
    refine le_trans ?_ hexp_le
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    by_cases he0 : 0 ≤ e
    · have he_t : bleInt 0 e = true := by rw [bleInt_eq]; exact decide_eq_true he0
      simp only [he_t, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at h
      have heN : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he0
      have hR : (p : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e.toNat := by
        have := (Int.cast_le (R := ℝ)).mpr h.2; simpa [pow10Int_real] using this
      rwa [← zpow_natCast, heN] at hR
    · have he_f : bleInt 0 e = false := by rw [bleInt_eq]; exact decide_eq_false he0
      simp only [he_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at h
      set negE := (-e).toNat
      have hnegE : (negE : ℤ) = -e := Int.toNat_of_nonneg (by lia)
      have hR : (p : ℝ) * (10 : ℝ) ^ negE ≤ (m : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr h.2; simpa [pow10Int_real] using this
      have hpow_neg : (10 : ℝ) ^ e = ((10 : ℝ) ^ negE)⁻¹ := by
        rw [show e = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
      rw [hpow_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negE)]
      exact hR

private def checkFoldBlockBin (stepInv headBins pNext : ℕ) (block : List (ℕ × ℕ)) : Bool :=
  checkExpDivLtNat headBins stepInv pNext &&
  block.all (fun q =>
    Nat.ble 1 q.2 && Nat.ble q.2 headBins &&
    checkExpDivLtNat (q.2 - 1) stepInv q.1 &&
    checkNatLeExpDivTight q.1 q.2 stepInv)

private theorem allPrimesOfBins_eq_of_checkFoldBlock {stepInv headBins pNext : ℕ}
    {block : List (ℕ × ℕ)}
    (_hsi : 0 < stepInv)
    (hblock_p : ∀ q ∈ block, q.1.Prime ∧ 3 ≤ q.1)
    (hblock_lt : (block.map Prod.fst).Pairwise (· < ·))
    (hblock_le : block.Pairwise (fun a b => a.2 ≤ b.2))
    (hcomplete : ∀ p < pNext, p.Prime → 3 ≤ p → p ∈ block.map Prod.fst)
    (hchk : checkFoldBlockBin stepInv headBins pNext block = true) :
    allPrimesOfBins stepInv headBins = block.reverse := by
  unfold checkFoldBlockBin at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hchk
  rcases hchk with ⟨hpNext_lt, hall⟩
  have hexp_next : Real.exp ((headBins : ℝ) / (stepInv : ℝ)) < (pNext : ℝ) :=
    (checkExpDivLtNat_sound hpNext_lt).2
  have hmem_bin : ∀ q ∈ block, 1 ≤ q.2 ∧ q.2 ≤ headBins ∧
      q.1 ∈ oddPrimesInBin (binLo stepInv q.2) (binHi stepInv q.2) := by
    intro q hq
    have hqchk := hall q hq
    refine ⟨hqchk.1.1.1, hqchk.1.1.2, ?_⟩
    rw [mem_oddPrimesInBin_iff]
    exact ⟨(checkExpDivLtNat_sound hqchk.1.2).2, checkNatLeExpDiv_lt30 hqchk.2,
      (hblock_p q hq).1, by have := (hblock_p q hq).2; lia⟩
  -- For every bin `1 ≤ j ≤ headBins`, `binPrimeList stepInv j = (block.filter (·.2 == j)).reverse`!
  have hbin_eq : ∀ j, 1 ≤ j → j ≤ headBins →
      binPrimeList stepInv j = (block.filter (fun q => q.2 == j)).reverse := by
    intro j hj1 hj2
    set S := oddPrimesInBin (binLo stepInv j) (binHi stepInv j)
    set L := (block.filter (fun q => q.2 == j)).reverse
    have hS_eq : S = (L.map Prod.fst).toFinset := by
      ext p
      simp only [List.mem_toFinset, List.mem_map, L, List.mem_reverse, List.mem_filter, beq_iff_eq]
      constructor
      · intro hp
        have hm := mem_oddPrimesInBin_iff.mp hp
        have hp_lt_next : p < pNext := by
          have hj_le : Real.exp (binHi stepInv j) ≤ Real.exp ((headBins : ℝ) / (stepInv : ℝ)) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hj2) (Nat.cast_nonneg _))
          exact_mod_cast lt_of_le_of_lt (hm.2.1.trans hj_le) hexp_next
        have hp_in := hcomplete p hp_lt_next hm.2.2.1 (by lia)
        rcases List.mem_map.mp hp_in with ⟨q, hq, rfl⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        have hqm := mem_oddPrimesInBin_iff.mp (hmem_bin q hq).2.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : binHi stepInv q.2 ≤ binLo stepInv j :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show q.2 ≤ j - 1 by lia)) (Nat.cast_nonneg _)
          linarith [Real.exp_le_exp.mpr hle, hqm.2.1, hm.1]
        · have hle : binHi stepInv j ≤ binLo stepInv q.2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show j ≤ q.2 - 1 by lia)) (Nat.cast_nonneg _)
          linarith [Real.exp_le_exp.mpr hle, hm.2.1, hqm.1]
      · rintro ⟨q, ⟨hq, rfl⟩, rfl⟩
        exact (hmem_bin q hq).2.2
    have hL_fst_sorted : (L.map Prod.fst).Pairwise (· > ·) := by
      dsimp [L]; rw [List.map_reverse, List.pairwise_reverse]
      have hfilt : ((block.filter (fun q => q.2 == j)).map Prod.fst).Sublist (block.map Prod.fst) :=
        (List.filter_sublist).map Prod.fst
      exact (hblock_lt.sublist hfilt).imp (fun h => h)
    have hsort_eq : S.sort (· ≥ ·) = L.map Prod.fst := by
      have hnod_L : (L.map Prod.fst).Nodup := hL_fst_sorted.imp (fun h => ne_of_gt h)
      have hperm : (S.sort (· ≥ ·)).Perm (L.map Prod.fst) :=
        (List.perm_ext_iff_of_nodup (Finset.sort_nodup S (· ≥ ·)) hnod_L).mpr fun x => by
          rw [Finset.mem_sort, hS_eq, List.mem_toFinset]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        (Finset.pairwise_sort S (· ≥ ·)) (hL_fst_sorted.imp (fun h => le_of_lt h))
    unfold binPrimeList
    rw [hsort_eq, List.map_map]
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun q hq => ?_
    simp only [L, List.mem_reverse, List.mem_filter, beq_iff_eq] at hq
    exact Prod.ext rfl hq.2.symm
  -- Assemble bins `1 .. k` by induction on `k ≤ headBins`!
  have hpref : ∀ k ≤ headBins,
      allPrimesOfBins stepInv k = (block.filter (fun q => decide (q.2 ≤ k))).reverse := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : block.filter (fun q => decide (q.2 ≤ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq; simp only [decide_eq_true_eq, not_le]; exact (hmem_bin q hq).1
      rw [hemp]; rfl
    | succ k' ih =>
      intro hk'
      unfold allPrimesOfBins
      rw [hbin_eq (k' + 1) (by lia) hk', ih (by lia), ← List.reverse_append]
      congr 1
      -- Show `block.filter (·.2 ≤ k') ++ block.filter (·.2 == k' + 1) = block.filter (·.2 ≤ k' + 1)`
      -- using `hblock_le : block.Pairwise (fun a b => a.2 ≤ b.2)`!
      have hsplit : ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.2 ≤ b.2) →
          l.filter (fun q => decide (q.2 ≤ k')) ++ l.filter (fun q => q.2 == k' + 1) =
            l.filter (fun q => decide (q.2 ≤ k' + 1)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ihr =>
          rw [List.pairwise_cons] at hl
          by_cases ha : a.2 ≤ k'
          · have ha1 : a.2 ≤ k' + 1 := by lia
            have hne : (a.2 == k' + 1) = false := beq_false_of_ne (by lia)
            simp only [List.filter_cons, ha, ha1, hne, decide_true, Bool.false_eq_true, ↓reduceIte,
              List.cons_append]
            congr 1; exact ihr hl.2
          · by_cases hae : a.2 = k' + 1
            · have hrest_nil : rest.filter (fun q => decide (q.2 ≤ k')) = [] := by
                rw [List.filter_eq_nil_iff]
                intro q hq; simp only [decide_eq_true_eq, not_le]; have := hl.1 q hq; lia
              have hnot_le : decide (a.2 ≤ k') = false := decide_eq_false ha
              have hle1 : decide (a.2 ≤ k' + 1) = true := decide_eq_true (by lia)
              have hbeq : (a.2 == k' + 1) = true := beq_iff_eq.mpr hae
              simp only [List.filter_cons, hnot_le, hle1, hbeq, Bool.false_eq_true, ↓reduceIte,
                hrest_nil, List.nil_append]
              congr 1
              have := ihr hl.2
              rw [hrest_nil, List.nil_append] at this; exact this
            · have ha1 : ¬ a.2 ≤ k' + 1 := by lia
              have hne : (a.2 == k' + 1) = false := beq_false_of_ne hae
              simp only [List.filter_cons, ha, ha1, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihr hl.2
      exact hsplit block hblock_le
  have hfull : block.filter (fun q => decide (q.2 ≤ headBins)) = block :=
    List.filter_eq_self.mpr fun q hq => decide_eq_true (hmem_bin q hq).2.1
  rw [hpref headBins le_rfl, hfull]

/-- **Exact Folded Head-Block Identity (`allPrimesOfBins_headBlock_eq`)**:
    for all 4 `(stepInv, foldPrime)` configs `(16, 19), (16, 47), (8, 19), (8, 47)`,
    `allPrimesOfBins stepInv headBins = (ordFoldBlock stepInv foldPrime).2.reverse`! -/
theorem allPrimesOfBins_headBlock_eq {stepInv foldPrime : ℕ}
    (hcfg : (stepInv = 16 ∧ (foldPrime = 19 ∨ foldPrime = 47)) ∨
            (stepInv = 8 ∧ (foldPrime = 19 ∨ foldPrime = 47))) :
    allPrimesOfBins stepInv (ordFoldBlock stepInv foldPrime).1 =
      (ordFoldBlock stepInv foldPrime).2.reverse := by
  have hchk16_19 : checkFoldBlockBin 16 48 23 (ordFoldBlock 16 19).2 = true := by decide +kernel
  have hchk16_47 : checkFoldBlockBin 16 62 53 (ordFoldBlock 16 47).2 = true := by decide +kernel
  have hchk8_19 : checkFoldBlockBin 8 24 23 (ordFoldBlock 8 19).2 = true := by decide +kernel
  have hchk8_47 : checkFoldBlockBin 8 31 53 (ordFoldBlock 8 47).2 = true := by decide +kernel
  have hcomp19 : ∀ p < 23, p.Prime → 3 ≤ p → p ∈ ([3, 5, 7, 11, 13, 17, 19] : List ℕ) := by
    intro p hp hP h3
    have hmem := oddPrimes52_complete_le_241 p (by lia) hP h3
    have hsub : oddPrimes52.all (fun q => !(q < 23) || ([3, 5, 7, 11, 13, 17, 19] : List ℕ).contains q) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hsub p hmem
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact h1
  have hcomp47 : ∀ p < 53, p.Prime → 3 ≤ p →
      p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
    intro p hp hP h3
    have hmem := oddPrimes52_complete_le_241 p (by lia) hP h3
    have hsub : oddPrimes52.all (fun q => !(q < 53) ||
        ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).contains q) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hsub p hmem
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact h1
  rcases hcfg with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact allPrimesOfBins_eq_of_checkFoldBlock (by decide) (ordFoldBlock_props 16 19).1
      (by decide) (by decide) (by simpa [ordFoldBlock] using hcomp19) hchk16_19
  · exact allPrimesOfBins_eq_of_checkFoldBlock (by decide) (ordFoldBlock_props 16 47).1
      (by decide) (by decide) (by simpa [ordFoldBlock] using hcomp47) hchk16_47
  · exact allPrimesOfBins_eq_of_checkFoldBlock (by decide) (ordFoldBlock_props 8 19).1
      (by decide) (by decide) (by simpa [ordFoldBlock] using hcomp19) hchk8_19
  · exact allPrimesOfBins_eq_of_checkFoldBlock (by decide) (ordFoldBlock_props 8 47).1
      (by decide) (by decide) (by simpa [ordFoldBlock] using hcomp47) hchk8_47

/-- Exact real folded-head conductor mass on `block` (`prim = false`: `φ`, `prim = true`: `φ*`). -/
noncomputable def headProfileMass (block : List (ℕ × ℕ)) (side : Bool) (prim : Bool) (k : ℕ) : ℝ :=
  let E := (block.map Prod.fst).toFinset
  fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E)
    (fun u => ∏ p ∈ u, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1)) E

/-- Exact real folded-head conductor degree moment on `block`. -/
noncomputable def headProfileDeg (block : List (ℕ × ℕ)) (side : Bool) (prim : Bool) (k : ℕ) : ℝ :=
  let E := (block.map Prod.fst).toFinset
  fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E)
    (fun u => (∏ p ∈ u, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1)) *
      (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum) E

/-- Validity specification for a precomputed `10^(-18)`-scaled head-profile pair `(prof0, prof1)`
    (e.g. from `PrimeBins18Data.headProf18` or `evalHeadProfileAt`). -/
def HeadProfValid (stepInv foldPrime : ℕ) (prim : Bool) (cap : ℕ)
    (prof0 prof1 : List (ℤ × ℤ)) : Prop :=
  let block := (ordFoldBlock stepInv foldPrime).2
  prof0 ≠ [] ∧ prof1 ≠ [] ∧
  (∀ k ≤ cap,
    let pr := if k < prof0.length then prof0.getD k (0, 0) else prof0.getLastD (0, 0)
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block false prim k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
    headProfileDeg block false prim k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ)) ∧
  (∀ k ≤ cap,
    let pr := if k < prof1.length then prof1.getD k (0, 0) else prof1.getLastD (0, 0)
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block true prim k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
    headProfileDeg block true prim k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ))

/-- Exact subset of primes selected by bitmask `m < 2^block.length`. -/
def maskSubset (block : List (ℕ × ℕ)) (m : ℕ) : Finset ℕ :=
  ((Finset.range block.length).filter (fun i => m.testBit i)).image (fun i => (block.getD i (0, 0)).1)

private lemma sosChunk_spec (hb : ℕ) (hhb : 0 < hb) :
    ∀ (q f : ℕ) (l : List ℤ), l.length = 2 * hb * q → q ≤ f →
      let out := sosSuperset.pass.chunk hb f l
      out.length = l.length ∧
      ∀ t < l.length,
        out.getD t 0 = if (t / hb) % 2 = 0 then l.getD t 0 + l.getD (t + hb) 0 else l.getD t 0 := by
  intro q
  induction q with
  | zero =>
    intro f l hlen _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    cases f <;> simp [sosSuperset.pass.chunk]
  | succ q' ih =>
    intro f l hlen hqf
    cases f with
    | zero => lia
    | succ f' =>
      unfold sosSuperset.pass.chunk
      have hne : l.isEmpty = false := by cases l with | nil => simp at hlen; lia | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      set lo := l.take hb
      set rest1 := l.drop hb
      set hi := rest1.take hb
      set rest2 := rest1.drop hb
      set lo' := List.zipWith (· + ·) lo hi
      have hlo_len : lo.length = hb := by simp only [lo, List.length_take]; lia
      have hrest1_len : rest1.length = 2 * hb * q' + hb := by simp only [rest1, List.length_drop]; lia
      have hhi_len : hi.length = hb := by simp only [hi, List.length_take]; lia
      have hrest2_len : rest2.length = 2 * hb * q' := by simp only [rest2, List.length_drop]; lia
      have hlo'_len : lo'.length = hb := by simp only [lo', List.length_zipWith, hlo_len, hhi_len, min_self]
      have hrec := ih f' rest2 hrest2_len (by lia)
      refine ⟨by simp only [List.length_append, hlo'_len, hhi_len, hrec.1, hrest2_len, hlen]; ring, fun t ht => ?_⟩
      by_cases ht1 : t < hb
      · have hdiv0 : (t / hb) % 2 = 0 := by rw [Nat.div_eq_of_lt ht1]
        simp only [hdiv0, ↓reduceIte]
        rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlo'_len]; lia),
          List.getElem_append_left (by lia : t < lo'.length)]
        simp only [lo', List.getElem_zipWith, lo, hi, rest1, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
        congr 2; lia
      · by_cases ht2 : t < 2 * hb
        · have hdiv1 : ¬ (t / hb) % 2 = 0 := by
            have hq1 : t / hb = 1 := by
              have : 1 * hb ≤ t := by lia
              have : t < 2 * hb := ht2
              exact Nat.div_eq_of_lt_le (by lia) (by lia)
            rw [hq1]; decide
          simp only [hdiv1, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_left (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_right (by lia : lo'.length ≤ t)]
          simp only [hlo'_len, hi, rest1, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem _ _ ht]
          congr 1; lia
        · set t' := t - 2 * hb
          have ht'_lt : t' < rest2.length := by lia
          have hdiv_eq : (t' / hb) % 2 = (t / hb) % 2 := by
            have hstep : t = t' + 2 * hb := by lia
            rw [hstep, show t' + 2 * hb = t' + hb * 2 by ring, Nat.add_mul_div_left _ _ hhb]
            lia
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len, hrec.1, hrest2_len]; lia),
            List.getElem_append_right (by simp [hlo'_len, hhi_len]; lia),
            ← List.getD_eq_getElem _ _ (by simp only [List.length_append, hlo'_len, hhi_len, hrec.1]; lia),
            show t - (lo' ++ hi).length = t' by simp [hlo'_len, hhi_len]; lia,
            hrec.2 t' ht'_lt, hdiv_eq]
          have hr2_get : ∀ u < rest2.length, rest2.getD u 0 = l.getD (u + 2 * hb) 0 := fun u hu => by
            rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ (by lia)]
            simp only [rest2, rest1, List.getElem_drop]; congr 1; lia
          by_cases hmod : (t / hb) % 2 = 0
          · simp only [hmod, ↓reduceIte]
            have ht'hb : t' + hb < rest2.length := by
              have hq_even : t' / hb % 2 = 0 := hdiv_eq ▸ hmod
              have hq_lt : t' / hb < 2 * q' := by
                have := Nat.div_lt_div_of_lt_of_dvd (by exact dvd_mul_right hb (2 * q')) (by lia : t' < hb * (2 * q'))
                simpa [Nat.mul_div_cancel_left _ hhb] using this
              have hq_le : t' / hb + 1 < 2 * q' := by lia
              have hrem := Nat.div_add_mod t' hb
              have hmod_lt := Nat.mod_lt t' hhb
              have hmul : hb * (t' / hb + 1) + t' % hb < hb * (2 * q') := by
                have : hb * (t' / hb + 1 + 1) ≤ hb * (2 * q') := Nat.mul_le_mul_left hb (by lia)
                have : hb * (t' / hb + 1 + 1) = hb * (t' / hb + 1) + hb := by ring
                lia
              have : t' + hb = hb * (t' / hb + 1) + t' % hb := by
                have : hb * (t' / hb + 1) = hb * (t' / hb) + hb := by ring
                lia
              lia
            rw [hr2_get t' ht'_lt, hr2_get (t' + hb) ht'hb]
            congr 1 <;> congr 1 <;> lia
          · simp only [hmod, ↓reduceIte]
            rw [hr2_get t' ht'_lt]; congr 1; lia

private lemma testBit_two_pow_add_audit :
    ∀ (a n k : ℕ), n.testBit a = false →
      (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k)
  | 0, n, k, hn => by
    have hev : n % 2 = 0 := by
      rw [Nat.testBit_zero] at hn; simp only [decide_eq_false_iff_not] at hn; lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + n) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
      have hdiv : (1 + n) / 2 = n / 2 := by lia
      rw [hdiv]
  | a + 1, n, k, hn => by
    rw [Nat.testBit_succ] at hn
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
    cases k with
    | zero =>
      simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.false_or]
      have : (2 * 2 ^ a + n) % 2 = n % 2 := by lia
      rw [this]
    | succ k' =>
      simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a + n) / 2 = 2 ^ a + n / 2 := by lia
      rw [hdiv]
      exact testBit_two_pow_add_audit a (n / 2) k' hn

private theorem sosSuperset_spec (d : ℕ) (xs : List ℤ) (hlen : xs.length = 2 ^ d) :
    (sosSuperset d xs).length = 2 ^ d ∧
    ∀ m < 2 ^ d, (sosSuperset d xs).getD m 0 =
      ∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
  have hpass : ∀ (rem j : ℕ) (cur : List ℤ),
      j + rem = d → cur.length = 2 ^ d →
      (∀ m < 2 ^ d, cur.getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
             (∀ b, j ≤ b → m'.testBit b = m.testBit b) then xs.getD m' 0 else 0) →
      (sosSuperset.pass rem (2 ^ j) cur).length = 2 ^ d ∧
      ∀ m < 2 ^ d, (sosSuperset.pass rem (2 ^ j) cur).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j cur hjd hcl hcur
      have hj : j = d := by lia
      rcases hj with rfl
      refine ⟨hcl, fun m hm => ?_⟩
      unfold sosSuperset.pass
      rw [hcur m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ j := Finset.mem_range.mp hm'
      have hhi : ∀ b, j ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by norm_num) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hb))]
      have hite0 : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (_ : Q) (x : ℤ),
          (if P ∧ Q then x else 0) = if P then x else 0 := by
        intro P Q _ _ hQ x; by_cases hP : P <;> simp [hP, hQ]
      exact hite0 _ _ hhi _
    | succ rem' ih =>
      intro j cur hjd hcl hcur
      unfold sosSuperset.pass
      have hhb_pos : 0 < 2 ^ j := Nat.one_le_two_pow
      have hlen_mul : cur.length = 2 * 2 ^ j * 2 ^ rem' := by
        rw [hcl, ← hjd, pow_add, pow_succ']; ring
      have hq_le : 2 ^ rem' ≤ cur.length + 1 := by
        have h1 : 1 ≤ 2 * 2 ^ j := by lia
        have h2 := Nat.mul_le_mul_right (2 ^ rem') h1
        lia
      have hchk := sosChunk_spec (2 ^ j) hhb_pos (2 ^ rem') (cur.length + 1) cur hlen_mul hq_le
      rw [show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]]
      refine ih (j + 1) _ (by lia) (hchk.1.trans hcl) fun m hm => ?_
      rw [hchk.2 m (by lia)]
      have hbit_iff : (m / 2 ^ j) % 2 = 0 ↔ m.testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]; lia
      by_cases hmj : m.testBit j = false
      · have hmod0 : (m / 2 ^ j) % 2 = 0 := hbit_iff.mpr hmj
        simp only [hmod0, ↓reduceIte]
        have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_even : (m / 2 ^ j) % 2 = 0 := hmod0
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            have := Nat.div_lt_div_of_lt_of_dvd (by exact dvd_mul_right (2 ^ j) (2 * 2 ^ rem'))
              (by rw [← hcl, hlen_mul] at hm; lia : m < 2 ^ j * (2 * 2 ^ rem'))
            simpa [Nat.mul_div_cancel_left _ hhb_pos] using this
          have hdiv := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m hhb_pos
          have hmul : 2 ^ j * (m / 2 ^ j + 1) + m % 2 ^ j < 2 ^ j * (2 * 2 ^ rem') := by
            have h1 : 2 ^ j * (m / 2 ^ j + 1 + 1) ≤ 2 ^ j * (2 * 2 ^ rem') := Nat.mul_le_mul_left _ (by lia)
            have h2 : 2 ^ j * (m / 2 ^ j + 1 + 1) = 2 ^ j * (m / 2 ^ j + 1) + 2 ^ j := by ring
            lia
          have : m + 2 ^ j = 2 ^ j * (m / 2 ^ j + 1) + m % 2 ^ j := by
            have : 2 ^ j * (m / 2 ^ j + 1) = 2 ^ j * (m / 2 ^ j) + 2 ^ j := by ring
            lia
          rw [← hcl, hlen_mul]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          have htb := testBit_two_pow_add_audit j m b hmj
          simpa [eq_comm] using htb
        rw [hcur m hm, hcur (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff : ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h; simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb),
              fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff : ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = false ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨hl, hmj ▸ hr j le_rfl, fun b hb => hr b (by lia)⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨hl, fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hmj', hmj]
            · exact hr b (by lia)
        have ht_iff : ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨fun b hb => hl b (by lia), hr⟩
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact hl b hlt hmb
            · rw [hmj] at hmb; exact absurd hmb Bool.false_ne_true
        simp only [h0_iff, h1_iff, ht_iff]
        have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (b : Bool) (x : ℤ),
            (if P ∧ b = false ∧ Q then x else 0) + (if P ∧ b = true ∧ Q then x else 0) =
              if P ∧ Q then x else 0 := by
          intro P Q _ _ b x; cases b <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        exact hite _ _ (m'.testBit j) _
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hmod1 : ¬ (m / 2 ^ j) % 2 = 0 := fun h => hmj (hbit_iff.mp h)
        simp only [hmod1, ↓reduceIte]
        rw [hcur m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff : ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, fun b hb => hr b (by lia)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hbeq
            · exact hl b hlt hmb
            · rw [hbeq, hr j le_rfl, hmjt]
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb => hl b (by lia), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hl j (Nat.lt_succ_self j) hmjt, hmjt]
            · exact hr b (by lia)
        simp [hiff]
  have h0 := hpass d 0 xs (Nat.zero_add d) hlen (fun m hm => by
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      have hne_b : ¬ ((∀ b < 0, m.testBit b = true → m'.testBit b = true) ∧
          ∀ b, 0 ≤ b → m'.testBit b = m.testBit b) := fun hall =>
        hne (Nat.eq_of_testBit_eq fun b => hall.2 b (Nat.zero_le b))
      simp only [hne_b, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot)
  simpa [sosSuperset] using h0

private theorem buildHeadMasks_spec (block : List (ℕ × ℕ))
    (hnod : (block.map Prod.fst).Nodup) (h3 : ∀ q ∈ block, 3 ≤ q.1) :
    let entries := buildHeadMasks block
    entries.length = 2 ^ block.length ∧
    ∀ m < 2 ^ block.length,
      let e := entries.getD m (1, 0, 1, 0, 0, 1)
      let c := maskSubset block m
      e.1 = ∏ p ∈ c, (p - 1) ∧
      e.2.1 = (block.map fun q => if q.1 ∈ c then q.2 else 0).sum ∧
      e.2.2.1 = (-1 : ℤ) ^ c.card ∧
      e.2.2.2.2.2 = ∏ p ∈ c, (p - 2) ∧
      (∀ k : ℕ, rosserDivisorCoeff false k block.reverse c =
        if e.2.2.2.1 ≤ k then (e.2.2.1 : ℝ) / (e.1 : ℝ) else 0) ∧
      (∀ k : ℕ, rosserDivisorCoeff true k block.reverse c =
        if e.2.2.2.2.1 ≤ k then (e.2.2.1 : ℝ) / (e.1 : ℝ) else 0) := by
  induction block using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [buildHeadMasks], fun m hm => ?_⟩
    have hm0 : m = 0 := by simp at hm; lia
    subst hm0
    simp [buildHeadMasks, maskSubset, rosserDivisorCoeff]
  | append_singleton bs hd ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_append, List.map_singleton, List.nodup_append, List.mem_singleton] at hnod
    have hp_not_bs : p ∉ bs.map Prod.fst := fun hm => hnod.2.2 p hm p rfl rfl
    have hnod_bs : (bs.map Prod.fst).Nodup := hnod.1
    have h3_bs : ∀ q ∈ bs, 3 ≤ q.1 := fun q hq => h3 q (List.mem_append_left _ hq)
    have hp3 : 3 ≤ p := h3 (p, cost) (List.mem_append_right _ List.mem_cons_self)
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨hlen_bs, hspec_bs⟩ := ih hnod_bs h3_bs
    have hbm_step : buildHeadMasks (bs ++ [(p, cost)]) =
        let acc := buildHeadMasks bs
        acc ++ acc.map fun ⟨ph, deg, sgn, tU, tL, pc⟩ =>
          ((p - 1) * ph, cost + deg, -sgn, max (3 * cost + 1) (cost + tL), cost + tU, (p - 2) * pc) := by
      unfold buildHeadMasks; rw [List.foldl_append]; rfl
    have hlen_new : (buildHeadMasks (bs ++ [(p, cost)])).length = 2 ^ (bs ++ [(p, cost)]).length := by
      rw [hbm_step, List.length_append, List.length_map, hlen_bs, List.length_append, List.length_singleton,
        pow_succ]; ring
    refine ⟨hlen_new, fun m hm => ?_⟩
    simp only [List.length_append, List.length_singleton] at hm
    have hpow2 : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by rw [pow_succ]; ring
    have hget_bs : ∀ i < bs.length, ((bs ++ [(p, cost)]).getD i (0, 0)).1 = (bs.getD i (0, 0)).1 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]
    have hget_last : ((bs ++ [(p, cost)]).getD bs.length (0, 0)).1 = p := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
    by_cases hmlt : m < 2 ^ bs.length
    · have hbit_f : m.testBit bs.length = false := Nat.testBit_lt_two_pow hmlt
      have hmask_eq : maskSubset (bs ++ [(p, cost)]) m = maskSubset bs m := by
        unfold maskSubset
        rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
        simp only [hbit_f, Bool.false_eq_true, ↓reduceIte]
        refine Finset.image_congr fun i hi => hget_bs i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hpn_c : p ∉ maskSubset bs m := by
        intro hpm
        rcases Finset.mem_image.mp hpm with ⟨i, hi, hi_eq⟩
        have hilt : i < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hilt] at hi_eq
        exact hp_not_bs (hi_eq ▸ List.mem_map.mpr ⟨bs[i], List.getElem_mem hilt, rfl⟩)
      have he_eq : (buildHeadMasks (bs ++ [(p, cost)])).getD m (1, 0, 1, 0, 0, 1) =
          (buildHeadMasks bs).getD m (1, 0, 1, 0, 0, 1) := by
        rw [hbm_step, List.getD_eq_getElem _ _ (by simp [hlen_bs]; lia),
          List.getElem_append_left (by rw [hlen_bs]; exact hmlt),
          ← List.getD_eq_getElem _ _ (by rw [hlen_bs]; exact hmlt)]
      obtain ⟨h1, h2, h3s, h4, h5, h6⟩ := hspec_bs m hmlt
      rw [he_eq, hmask_eq]
      refine ⟨h1, ?_, h3s, h4, ?_, ?_⟩
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
          hpn_c, ↓reduceIte, add_zero]; exact h2
      · intro k; rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, hpn_c, and_false, ↓reduceIte, sub_zero]; exact h5 k
      · intro k; rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, hpn_c, and_false, ↓reduceIte, sub_zero]; exact h6 k
    · set m0 := m - 2 ^ bs.length
      have hm0_lt : m0 < 2 ^ bs.length := by lia
      have hm_eq : m = 2 ^ bs.length + m0 := by lia
      have hbit_m0_f : m0.testBit bs.length = false := Nat.testBit_lt_two_pow hm0_lt
      have hbit_m : ∀ b, m.testBit b = (decide (bs.length = b) || m0.testBit b) := fun b => by
        rw [hm_eq]; exact testBit_two_pow_add_audit bs.length m0 b hbit_m0_f
      have hpn_c0 : p ∉ maskSubset bs m0 := by
        intro hpm
        rcases Finset.mem_image.mp hpm with ⟨i, hi, hi_eq⟩
        have hilt : i < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hilt] at hi_eq
        exact hp_not_bs (hi_eq ▸ List.mem_map.mpr ⟨bs[i], List.getElem_mem hilt, rfl⟩)
      have hmask_eq : maskSubset (bs ++ [(p, cost)]) m = insert p (maskSubset bs m0) := by
        unfold maskSubset
        rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
        have hbt : m.testBit bs.length = true := by rw [hbit_m]; simp
        simp only [hbt, ↓reduceIte, Finset.image_insert, hget_last]
        congr 1
        have hfilt : (Finset.range bs.length).filter (fun i => m.testBit i) =
            (Finset.range bs.length).filter (fun i => m0.testBit i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hi, hb⟩ <;> refine ⟨hi, ?_⟩
          · rw [hbit_m, decide_eq_false (show bs.length ≠ i by lia), Bool.false_or] at hb; exact hb
          · rw [hbit_m, hb, Bool.or_true]
        rw [hfilt]
        refine Finset.image_congr fun i hi => hget_bs i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have he_eq : (buildHeadMasks (bs ++ [(p, cost)])).getD m (1, 0, 1, 0, 0, 1) =
          let e0 := (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1)
          ((p - 1) * e0.1, cost + e0.2.1, -e0.2.2.1,
           max (3 * cost + 1) (cost + e0.2.2.2.2.1), cost + e0.2.2.2.1, (p - 2) * e0.2.2.2.2.2) := by
        rw [hbm_step, List.getD_eq_getElem _ _ (by simp [hlen_bs]; lia),
          List.getElem_append_right (by rw [hlen_bs]; lia),
          List.getElem_map]
        have hm0_idx : m - (buildHeadMasks bs).length = m0 := by rw [hlen_bs]
        have hm0_get : (buildHeadMasks bs)[m - (buildHeadMasks bs).length]'(by rw [hlen_bs]; lia) =
            (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1) := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bs]; exact hm0_lt)]; congr 1
        rw [hm0_get]
      obtain ⟨h1, h2, h3s, h4, h5, h6⟩ := hspec_bs m0 hm0_lt
      rw [he_eq, hmask_eq]
      dsimp only
      set e0 := (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1)
      have hnot_sub_bs : ¬ insert p (maskSubset bs m0) ⊆ (bs.reverse.map Prod.fst).toFinset := fun hs => by
        have hpm := hs (Finset.mem_insert_self p _)
        simp only [List.map_reverse, List.mem_toFinset, List.mem_reverse] at hpm
        exact hp_not_bs hpm
      have hsum_bs : (bs.map fun q => if q.1 ∈ insert p (maskSubset bs m0) then q.2 else 0).sum =
          (bs.map fun q => if q.1 ∈ maskSubset bs m0 then q.2 else 0).sum := by
        congr 1; refine List.map_congr_left fun q hq => ?_
        have hqp : q.1 ≠ p := fun heq => hp_not_bs (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [Finset.mem_insert, hqp]
      have hcast_p1 : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      refine ⟨by rw [Finset.prod_insert hpn_c0, h1], ?_,
        by rw [Finset.card_insert_of_notMem hpn_c0, pow_succ', neg_one_mul, h3s],
        by rw [Finset.prod_insert hpn_c0, h4], ?_, ?_⟩
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
          Finset.mem_insert_self, ↓reduceIte, add_zero, hsum_bs, h2]; lia
      · intro k
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, rosserDivisorCoeff_eq_zero_of_not_subset bs.reverse false k _ hnot_sub_bs,
          zero_sub, Finset.mem_insert_self, and_true, Finset.erase_insert hpn_c0, h6]
        have hiff : max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k ↔
            (cost ≤ k ∧ 3 * cost < k) ∧ e0.2.2.2.2.1 ≤ k - cost := by lia
        by_cases hcond : cost ≤ k ∧ 3 * cost < k
        · by_cases htl : e0.2.2.2.2.1 ≤ k - cost
          · have hmax : max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := hiff.mpr ⟨hcond, htl⟩
            simp only [hcond.1, hcond.2, htl, hmax, and_self, ↓reduceIte, Int.cast_neg, Nat.cast_mul, hcast_p1,
              div_eq_mul_inv, mul_inv]
            ring
          · have hmax : ¬ max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := fun hm => htl (hiff.mp hm).2
            simp [hcond.1, hcond.2, htl, hmax]
        · have hmax : ¬ max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := fun hm => hcond (hiff.mp hm).1
          simp only [hmax, ↓reduceIte]
          by_cases hc1 : cost ≤ k
          · have hc2 : ¬ 3 * cost < k := fun h => hcond ⟨hc1, h⟩
            simp [hc1, hc2]
          · simp [hc1]
      · intro k
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, rosserDivisorCoeff_eq_zero_of_not_subset bs.reverse true k _ hnot_sub_bs,
          zero_sub, Finset.mem_insert_self, and_true, Finset.erase_insert hpn_c0, h5]
        have hiff : cost + e0.2.2.2.1 ≤ k ↔ cost ≤ k ∧ e0.2.2.2.1 ≤ k - cost := by lia
        by_cases hcond : cost ≤ k
        · by_cases htu : e0.2.2.2.1 ≤ k - cost
          · have hsum_le : cost + e0.2.2.2.1 ≤ k := hiff.mpr ⟨hcond, htu⟩
            simp only [hcond, htu, hsum_le, ↓reduceIte, Int.cast_neg, Nat.cast_mul, hcast_p1,
              div_eq_mul_inv, mul_inv]
            ring
          · have hsum_le : ¬ cost + e0.2.2.2.1 ≤ k := fun hs => htu (hiff.mp hs).2
            simp [hcond, htu, hsum_le]
        · have hsum_le : ¬ cost + e0.2.2.2.1 ≤ k := fun hs => hcond (hiff.mp hs).1
          simp [hcond, hsum_le]

set_option maxHeartbeats 600000 in
/-- **Exact Soundness of `evalHeadProfileAt` (`evalHeadProfileAt_sound`)**:
    for any duplicate-free odd-prime head block `block`, `evalHeadProfileAt block (0/1) prim k`
    returns nonnegative `(massHi18, degHi18)` whose quotients by `OrdS18 = 10^18` upper-bound
    `headProfileMass block side prim k` and `headProfileDeg block side prim k`! -/
theorem evalHeadProfileAt_sound (block : List (ℕ × ℕ))
    (hnod : (block.map Prod.fst).Nodup) (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (side : Bool) (prim : Bool) (k : ℕ) :
    let pr := evalHeadProfileAt block (if side then 1 else 0) prim k
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block side prim k ≤ (pr.1 : ℝ) / (OrdS18 : ℝ) ∧
    headProfileDeg block side prim k ≤ (pr.2 : ℝ) / (OrdS18 : ℝ) := by
  set E := (block.map Prod.fst).toFinset
  set entries := buildHeadMasks block
  obtain ⟨hlen_e, hspec_e⟩ := buildHeadMasks_spec block hnod h3
  change entries.length = 2 ^ block.length at hlen_e
  have h2d_pos : 0 < 2 ^ block.length := Nat.one_le_two_pow
  -- Full mask `2^d - 1` has `maskSubset block (2^d - 1) = E`!
  have hfull_mask : maskSubset block (2 ^ block.length - 1) = E := by
    unfold maskSubset E
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, ⟨hi, _⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hi]
      exact ⟨block[i], List.getElem_mem hi, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      refine ⟨i, ⟨hi, ?_⟩, by rw [List.getD_eq_getElem _ _ hi]⟩
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hrev_cons : ∃ last tl, entries.reverse = last :: tl ∧ last.1 = ∏ p ∈ E, (p - 1) := by
    have hne : entries ≠ [] := by intro h; rw [h] at hlen_e; simp at hlen_e; lia
    have hlast_idx : 2 ^ block.length - 1 < entries.length := by lia
    cases hrev : entries.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
    | cons last tl =>
      refine ⟨last, tl, rfl, ?_⟩
      have hget0 : entries.reverse[0]? = some last := by rw [hrev]; rfl
      rw [List.getElem?_reverse (by rw [hlen_e]; lia)] at hget0
      have hsub : entries.length - 1 - 0 = 2 ^ block.length - 1 := by rw [hlen_e]; lia
      rw [hsub, List.getElem?_eq_getElem hlast_idx, Option.some.injEq] at hget0
      have hlast_eq : last = entries.getD (2 ^ block.length - 1) (1, 0, 1, 0, 0, 1) := by
        rw [List.getD_eq_getElem _ _ hlast_idx, hget0]
      rw [hlast_eq, (hspec_e (2 ^ block.length - 1) (by lia)).1, hfull_mask]
  set denomNat : ℕ := ∏ p ∈ E, (p - 1)
  have hdenom_pos : 0 < denomNat := Finset.prod_pos fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨q, hq, rfl⟩
    have := h3 q hq; lia
  have hdenomZ_pos : (0 : ℤ) < (denomNat : ℤ) := Int.natCast_pos.mpr hdenom_pos
  have hdenomR_pos : (0 : ℝ) < (denomNat : ℝ) := Nat.cast_pos.mpr hdenom_pos
  -- Bijection `maskSubset block : range (2^d) ≃ E.powerset`!
  have hmask_sub : ∀ m < 2 ^ block.length, maskSubset block m ⊆ E := fun m _ p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hilt : i < block.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [List.getD_eq_getElem _ _ hilt]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨block[i], List.getElem_mem hilt, rfl⟩)
  have hmask_inj : ∀ m1 < 2 ^ block.length, ∀ m2 < 2 ^ block.length,
      maskSubset block m1 = maskSubset block m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < block.length
    · have hiff : ∀ m, m.testBit b = true ↔ (block.getD b (0, 0)).1 ∈ maskSubset block m := fun m => by
        unfold maskSubset; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro htb; exact ⟨b, ⟨hb, htb⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hti⟩, hieq⟩
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hb] at hieq
          have hib : i = b := by
            by_contra hne
            have hget_m : (block.map Prod.fst)[i]'(by simp; exact hi) = (block.map Prod.fst)[b]'(by simp; exact hb) := by
              simpa using hieq
            exact hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
              (a₁ := ⟨i, by simp; exact hi⟩) (a₂ := ⟨b, by simp; exact hb⟩) hget_m))
          rwa [← hib]
      have h12 : m1.testBit b = true ↔ m2.testBit b = true := by rw [hiff, hiff, heq]
      cases hm1b : m1.testBit b <;> cases hm2b : m2.testBit b <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by norm_num) (by lia))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) (by lia)))]
  have hmask_surj : ∀ u ⊆ E, ∃ m < 2 ^ block.length, maskSubset block m = u := by
    intro u hu
    set idxSet := (Finset.range block.length).filter (fun i => (block.getD i (0, 0)).1 ∈ u)
    set m := ∑ i ∈ idxSet, 2 ^ i
    have hm_tb : ∀ b, m.testBit b = decide (b ∈ idxSet) := by
      have htb_add : ∀ (a n k : ℕ), n.testBit a = false →
          (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k) := by
        intro a; induction a with
        | zero =>
          intro n k hn
          have hev : n % 2 = 0 := by
            rw [Nat.testBit_zero] at hn; simp only [decide_eq_false_iff_not] at hn; lia
          cases k with
          | zero =>
            simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
            have : (1 + n) % 2 = 1 := by lia
            simp [this]
          | succ k' =>
            simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
            have hdiv : (1 + n) / 2 = n / 2 := by lia
            rw [hdiv]
        | succ a' iha =>
          intro n k hn
          rw [Nat.testBit_succ] at hn
          have hpow : 2 ^ (a' + 1) = 2 * 2 ^ a' := by rw [pow_succ']
          cases k with
          | zero =>
            simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              decide_false, Bool.false_or]
            have : (2 * 2 ^ a' + n) % 2 = n % 2 := by lia
            rw [this]
          | succ k' =>
            simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
            have hdiv : (2 * 2 ^ a' + n) / 2 = 2 ^ a' + n / 2 := by lia
            rw [hdiv]
            exact iha (n / 2) k' hn
      have hgen : ∀ s : Finset ℕ, ∀ b, (∑ i ∈ s, 2 ^ i).testBit b = decide (b ∈ s) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro b; simp
        | @insert a t ha iht =>
          intro b
          rw [Finset.sum_insert ha, htb_add a _ b (by rw [iht]; simp [ha]), iht]
          by_cases hba : b = a
          · subst hba; simp
          · simp [Finset.mem_insert, hba, Ne.symm hba]
      exact hgen idxSet
    have hm_lt : m < 2 ^ block.length := by
      have hle : m ≤ ∑ i ∈ Finset.range block.length, 2 ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      have hgeom : ∀ n, (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := fun n => by
        induction n with | zero => simp | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; lia
      have := hgeom block.length; lia
    refine ⟨m, hm_lt, ?_⟩
    unfold maskSubset
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, hm_tb, decide_eq_true_eq, idxSet]
    constructor
    · rintro ⟨i, ⟨_, _, hpu⟩, rfl⟩; exact hpu
    · intro hpu
      rcases List.mem_map.mp (List.mem_toFinset.mp (hu hpu)) with ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      exact ⟨i, ⟨hi, hi, by rw [List.getD_eq_getElem _ _ hi]; exact hpu⟩, by rw [List.getD_eq_getElem _ _ hi]⟩
  have hmask_sub_iff : ∀ m1 < 2 ^ block.length, ∀ m2 < 2 ^ block.length,
      (∀ b < block.length, m1.testBit b = true → m2.testBit b = true) ↔
        maskSubset block m1 ⊆ maskSubset block m2 := by
    intro m1 hm1 m2 hm2
    constructor
    · intro hbits p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_b⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_r, hbits i (Finset.mem_range.mp hi_r) hi_b⟩, rfl⟩
    · intro hsub b hb htb
      have hmem : (block.getD b (0, 0)).1 ∈ maskSubset block m2 :=
        hsub (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, htb⟩, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hieq⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_b⟩
      have hi_lt := Finset.mem_range.mp hi_r
      rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hb] at hieq
      have hib : i = b := by
        by_contra hne
        have hget_m : (block.map Prod.fst)[i]'(by simp; exact hi_lt) = (block.map Prod.fst)[b]'(by simp; exact hb) := by
          simpa using hieq
        exact hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
          (a₁ := ⟨i, by simp; exact hi_lt⟩) (a₂ := ⟨b, by simp; exact hb⟩) hget_m))
      rwa [← hib]
  -- Evaluate `evalHeadProfileAt` via `sosSuperset_spec` and `sumW`!
  unfold evalHeadProfileAt
  dsimp only
  rcases hrev_cons with ⟨last, tl, hrev_eq, hlast_eq⟩
  dsimp only [entries] at hrev_eq
  rw [hrev_eq]
  dsimp only
  rw [show last.1 = denomNat from hlast_eq]
  set rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if (if side then 1 else 0) == 0 then tU else tL
    if th ≤ k then sgn * ((denomNat : ℤ) / (ph : ℤ)) else 0
  have hraw_len : rawCoeff.length = 2 ^ block.length := by simp [rawCoeff, hlen_e]
  have hraw_val : ∀ m < 2 ^ block.length,
      (rawCoeff.getD m 0 : ℝ) = (denomNat : ℝ) * rosserDivisorCoeff side k block.reverse (maskSubset block m) := by
    intro m hm
    obtain ⟨h1, _, h3s, _, h5, h6⟩ := hspec_e m hm
    rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; exact hm)]
    set e := entries.getD m (1, 0, 1, 0, 0, 1)
    have he_eq : entries[m]'(by rw [hlen_e]; exact hm) = e :=
      (List.getD_eq_getElem entries (1, 0, 1, 0, 0, 1) (by rw [hlen_e]; exact hm)).symm
    simp only [rawCoeff, List.getElem_map, he_eq]
    have he1_dvd : e.1 ∣ denomNat := by
      rw [h1]; exact Finset.prod_dvd_prod_of_subset (maskSubset block m) E (fun p => p - 1) (hmask_sub m hm)
    have he1_pos : 0 < e.1 := by
      rw [h1]; exact Finset.prod_pos fun p hp => by
        rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm hp)) with ⟨q, hq, rfl⟩
        have := h3 q hq; lia
    have hdiv_exact : (((denomNat : ℤ) / (e.1 : ℤ) : ℤ) : ℝ) = (denomNat : ℝ) / (e.1 : ℝ) := by
      rcases he1_dvd with ⟨q, hq⟩
      have hqZ : (denomNat : ℤ) = (e.1 : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [hqZ, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr he1_pos.ne')]
      push_cast; field_simp [Nat.cast_ne_zero.mpr he1_pos.ne']; rw [hq]; push_cast; ring
    cases side with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, h5 k]
      by_cases hle : e.2.2.2.1 ≤ k
      · simp only [hle, ↓reduceIte, Int.cast_mul, hdiv_exact]; ring
      · simp only [hle, ↓reduceIte, Int.cast_zero, mul_zero]
    | true =>
      simp only [↓reduceIte, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, h6 k]
      by_cases hle : e.2.2.2.2.1 ≤ k
      · simp only [hle, ↓reduceIte, Int.cast_mul, hdiv_exact]; ring
      · simp only [hle, ↓reduceIte, Int.cast_zero, mul_zero]
  set signed := sosSuperset block.length rawCoeff
  obtain ⟨hsig_len, hsig_get⟩ := sosSuperset_spec block.length rawCoeff hraw_len
  have hsig_val : ∀ m < 2 ^ block.length,
      (signed.getD m 0 : ℝ) =
        (denomNat : ℝ) * upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m) := by
    intro m hm
    rw [hsig_get m hm, Int.cast_sum]
    unfold upperConductorCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m' hm'; exact Finset.mem_powerset.mpr (hmask_sub m' (Finset.mem_range.mp hm'))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m', hm', hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m', Finset.mem_coe.mpr (Finset.mem_range.mpr hm'), hcm⟩
    · intro m' hm'
      have hm'_lt : m' < 2 ^ block.length := Finset.mem_range.mp hm'
      simp only [hmask_sub_iff m hm m' hm'_lt]
      by_cases hsub : maskSubset block m ⊆ maskSubset block m'
      · simp only [hsub, ↓reduceIte, hraw_val m' hm'_lt]
      · simp only [hsub, ↓reduceIte, Int.cast_zero, mul_zero]
  -- Evaluate `sumW` across all `2^d` indices!
  have hsumW : ∀ (rem idx : ℕ) (sgs : List ℤ) (es : List (ℕ × ℕ × ℤ × ℕ × ℕ × ℕ)) (ms mm : ℤ),
      idx + rem = 2 ^ block.length →
      sgs = signed.drop idx → es = entries.drop idx →
      evalHeadProfileAt.sumW prim (denomNat : ℤ) sgs es ms mm =
        (ceilDiv ((ms + ∑ t ∈ Finset.range rem,
            let m := idx + t
            let e := entries.getD m (1, 0, 1, 0, 0, 1)
            (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ))) * OrdS18) (denomNat : ℤ),
         ceilDiv ((mm + ∑ t ∈ Finset.range rem,
            let m := idx + t
            let e := entries.getD m (1, 0, 1, 0, 0, 1)
            (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ)) * (e.2.1 : ℤ)) * OrdS18) (denomNat : ℤ)) := by
    intro rem
    induction rem with
    | zero =>
      intro idx sgs es ms mm hsum hsgs hes
      have hs0 : sgs = [] := by rw [hsgs, List.drop_eq_nil_iff, hsig_len]; lia
      subst hs0
      simp [evalHeadProfileAt.sumW]
    | succ r ih =>
      intro idx sgs es ms mm hsum hsgs hes
      have hidx_lt : idx < 2 ^ block.length := by lia
      have hsgs_ne : sgs ≠ [] := by
        intro h; have := congrArg List.length hsgs; rw [h, List.length_drop] at this
        dsimp only [signed] at this; rw [hsig_len] at this; simp at this; lia
      have hes_ne : es ≠ [] := by
        intro h; have := congrArg List.length hes; rw [h] at this; simp [hlen_e] at this; lia
      rcases List.exists_cons_of_ne_nil hsgs_ne with ⟨sg, sgs', hsg_eq⟩
      rcases List.exists_cons_of_ne_nil hes_ne with ⟨e, es', he_eq⟩
      have hsg_val : sg = signed.getD idx 0 := by
        have h1 : (signed.drop idx)[0]? = some sg := by rw [← hsgs, hsg_eq]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
      have he_val : e = entries.getD idx (1, 0, 1, 0, 0, 1) := by
        have h1 : (entries.drop idx)[0]? = some e := by rw [← hes, he_eq]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
      have hsgs'_eq : sgs' = signed.drop (idx + 1) := by
        have := congrArg List.tail hsgs; rw [hsg_eq] at this; simpa [List.tail_drop] using this
      have hes'_eq : es' = entries.drop (idx + 1) := by
        have := congrArg List.tail hes; rw [he_eq] at this; simpa [List.tail_drop] using this
      rw [hsg_eq, he_eq]
      rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
      unfold evalHeadProfileAt.sumW
      dsimp only
      rw [ih (idx + 1) sgs' es' _ _ (by lia) hsgs'_eq hes'_eq]
      have hsum_shift : ∀ F : ℕ → ℤ,
          (∑ t ∈ Finset.range (r + 1), F (idx + t)) = F idx + ∑ t ∈ Finset.range r, F (idx + 1 + t) := fun F => by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm (F idx)]
        congr 1; refine Finset.sum_congr rfl fun t _ => by congr 1; lia
      have h1 := hsum_shift (fun m =>
        let e' := entries.getD m (1, 0, 1, 0, 0, 1)
        (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e'.2.2.2.2.2 : ℤ) else (e'.1 : ℤ)))
      have h2 := hsum_shift (fun m =>
        let e' := entries.getD m (1, 0, 1, 0, 0, 1)
        (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e'.2.2.2.2.2 : ℤ) else (e'.1 : ℤ)) * (e'.2.1 : ℤ))
      rw [h1, h2, ← hsg_val, ← he_val]
      simp only [add_assoc]
  have hSW := hsumW (2 ^ block.length) 0 signed entries 0 0 (Nat.zero_add _) (by simp) (by simp)
  rw [hSW]
  simp only [zero_add]
  set MS : ℤ := ∑ m ∈ Finset.range (2 ^ block.length),
    let e := entries.getD m (1, 0, 1, 0, 0, 1)
    (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ))
  set MM : ℤ := ∑ m ∈ Finset.range (2 ^ block.length),
    let e := entries.getD m (1, 0, 1, 0, 0, 1)
    (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ)) * (e.2.1 : ℤ)
  have hMS_nn : 0 ≤ MS := Finset.sum_nonneg fun m _ =>
    mul_nonneg (Int.natCast_nonneg _) (by split_ifs <;> exact Int.natCast_nonneg _)
  have hMM_nn : 0 ≤ MM := Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (by split_ifs <;> exact Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hcd_nn1 : 0 ≤ ceilDiv (MS * OrdS18) (denomNat : ℤ) := by
    have := self_le_ceilDiv_mul (MS * OrdS18) hdenomZ_pos
    nlinarith [mul_nonneg hMS_nn S18_pos.le, hdenomZ_pos]
  have hcd_nn2 : 0 ≤ ceilDiv (MM * OrdS18) (denomNat : ℤ) := by
    have := self_le_ceilDiv_mul (MM * OrdS18) hdenomZ_pos
    nlinarith [mul_nonneg hMM_nn S18_pos.le, hdenomZ_pos]
  -- Exact identity `(MS : ℝ) = denomNat * headProfileMass`, `(MM : ℝ) = denomNat * headProfileDeg`!
  have hMS_eq : (MS : ℝ) = (denomNat : ℝ) * headProfileMass block side prim k := by
    unfold headProfileMass fullConductorSum
    rw [Finset.mul_sum]
    dsimp only [MS]; rw [Int.cast_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_powerset.mpr (hmask_sub m (Finset.mem_range.mp hm))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m, hm, hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), hcm⟩
    · intro m hm
      have hm_lt := Finset.mem_range.mp hm
      obtain ⟨h1, _, _, h4, _, _⟩ := hspec_e m hm_lt
      have habs : ((Int.natAbs (signed.getD m 0) : ℤ) : ℝ) =
          (denomNat : ℝ) * |upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m)| := by
        rw [Int.natCast_natAbs, Int.cast_abs, hsig_val m hm_lt, abs_mul, abs_of_pos hdenomR_pos]
      have hw_eq : (((if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
          else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) : ℤ) : ℝ) =
          ∏ p ∈ maskSubset block m, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1) := by
        dsimp only [entries]
        cases prim with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Int.cast_natCast, h1, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia), Nat.cast_one]
        | true =>
          simp only [↓reduceIte]
          rw [Int.cast_natCast, h4, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia)]; push_cast; rfl
      rw [Int.cast_mul, habs, hw_eq]; ring
  have hMM_eq : (MM : ℝ) = (denomNat : ℝ) * headProfileDeg block side prim k := by
    unfold headProfileDeg fullConductorSum
    rw [Finset.mul_sum]
    dsimp only [MM]; rw [Int.cast_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_powerset.mpr (hmask_sub m (Finset.mem_range.mp hm))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m, hm, hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), hcm⟩
    · intro m hm
      have hm_lt := Finset.mem_range.mp hm
      obtain ⟨h1, h2, _, h4, _, _⟩ := hspec_e m hm_lt
      have habs : ((Int.natAbs (signed.getD m 0) : ℤ) : ℝ) =
          (denomNat : ℝ) * |upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m)| := by
        rw [Int.natCast_natAbs, Int.cast_abs, hsig_val m hm_lt, abs_mul, abs_of_pos hdenomR_pos]
      have hw_eq : (((if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
          else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) : ℤ) : ℝ) =
          ∏ p ∈ maskSubset block m, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1) := by
        dsimp only [entries]
        cases prim with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Int.cast_natCast, h1, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia), Nat.cast_one]
        | true =>
          simp only [↓reduceIte]
          rw [Int.cast_natCast, h4, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia)]; push_cast; rfl
      have hdeg_eq : (((entries.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ) : ℝ) =
          (block.map fun q => if q.1 ∈ maskSubset block m then (q.2 : ℝ) else 0).sum := by
        rw [Int.cast_natCast, h2, Nat.cast_list_sum, List.map_map]
        congr 1; refine List.map_congr_left fun q _ => by dsimp [Function.comp]; split_ifs <;> simp
      rw [Int.cast_mul, Int.cast_mul, habs, hw_eq, hdeg_eq]; ring
  refine ⟨hcd_nn1, hcd_nn2, ?_, ?_⟩
  · have hcd : (MS : ℝ) * (OrdS18 : ℝ) ≤ (ceilDiv (MS * OrdS18) (denomNat : ℤ) : ℝ) * (denomNat : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul (MS * OrdS18) hdenomZ_pos
    rw [le_div_iff₀ S18_real_pos]
    rw [hMS_eq] at hcd
    nlinarith [hdenomR_pos]
  · have hcd : (MM : ℝ) * (OrdS18 : ℝ) ≤ (ceilDiv (MM * OrdS18) (denomNat : ℤ) : ℝ) * (denomNat : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul (MM * OrdS18) hdenomZ_pos
    rw [le_div_iff₀ S18_real_pos]
    rw [hMM_eq] at hcd
    nlinarith [hdenomR_pos]

/-! ## Section 5: Constructive `OrdinaryBudget.ProgressionBoundHyp` Builder (`build_progressionBoundHyp`) -/

private lemma nat_pos_of_log_ge_42 {N : ℕ} (hLN : 4283 / 100 ≤ Real.log (N : ℝ)) : 0 < N := by
  rcases eq_or_ne N 0 with rfl | hne
  · simp at hLN; linarith
  · exact Nat.pos_of_ne_zero hne

private lemma sqrt_div_modeVolumeX_le (mode : WeightMode) {N : ℕ} {a : ℝ}
    (hN : 0 < N) (haN : a ≤ Real.log (N : ℝ)) :
    Real.sqrt (N : ℝ) / modeVolumeX mode (N : ℝ) ≤ modeNormConst mode * Real.exp (-a / 2) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
  have hsq_eq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]; congr 1; ring
  have hinv_le : 1 / Real.sqrt (N : ℝ) ≤ Real.exp (-a / 2) := by
    rw [hsq_eq, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrew : Real.sqrt (N : ℝ) / modeVolumeX mode (N : ℝ) = modeNormConst mode * (1 / Real.sqrt (N : ℝ)) := by
    unfold modeVolumeX
    have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
    field_simp [hNR.ne', hsq_pos.ne', (modeNormConst_pos mode).ne']
    linarith [hsq2]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hinv_le (modeNormConst_pos mode).le

private lemma log_mul_prod_primes_eq {B : ℕ} (hB : 0 < B) {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) :
    Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) = Real.log (B : ℝ) + ∑ p ∈ u, Real.log (p : ℝ) := by
  have hprod_ne : (∏ p ∈ u, p) ≠ 0 := prod_primes_ne_zero hu
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr hprod_ne),
    Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hu p hp).ne_zero]

private lemma sum_log_le_block_deg {stepInv : ℕ} (_hsi : 0 < stepInv)
    {block : List (ℕ × ℕ)} (hnod : (block.map Prod.fst).Nodup)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hcost : ∀ q ∈ block, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ)))
    {u : Finset ℕ} (hu : u ⊆ (block.map Prod.fst).toFinset) :
    (∑ p ∈ u, Real.log (p : ℝ)) ≤
      (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum / (stepInv : ℝ) := by
  induction block generalizing u with
  | nil =>
    have hu0 : u = ∅ := Finset.subset_empty.mp (by simpa using hu)
    subst hu0; simp
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hp_not : p ∉ (rest.map Prod.fst).toFinset := by simpa using hnod.1
    have hrest3 : ∀ q ∈ rest, 3 ≤ q.1 := fun q hq => h3 q (List.mem_cons_of_mem _ hq)
    have hrestc : ∀ q ∈ rest, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ)) :=
      fun q hq => hcost q (List.mem_cons_of_mem _ hq)
    have her_sub : u.erase p ⊆ (rest.map Prod.fst).toFinset := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hne, hqu⟩
      have hm := hu hqu
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left hne
    have hrest_map : (rest.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum =
        (rest.map fun q => if q.1 ∈ u.erase p then (q.2 : ℝ) else 0).sum := by
      congr 1; refine List.map_congr_left fun q hq => ?_
      have hqp : q.1 ≠ p := fun heq => hnod.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp [Finset.mem_erase, hqp]
    have hih := ih hnod.2 hrest3 hrestc her_sub
    simp only [List.map_cons, List.sum_cons, hrest_map]
    by_cases hpu : p ∈ u
    · simp only [hpu, ↓reduceIte, add_div]
      conv_lhs => rw [← Finset.insert_erase hpu]
      rw [Finset.sum_insert (Finset.notMem_erase p u)]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by have := h3 (p, cost) List.mem_cons_self; lia)
      have hlp : Real.log (p : ℝ) ≤ (cost : ℝ) / (stepInv : ℝ) :=
        (Real.log_le_iff_le_exp hp_pos).mpr (hcost (p, cost) List.mem_cons_self)
      exact add_le_add hlp hih
    · simp only [hpu, ↓reduceIte, zero_add]
      rw [Finset.erase_eq_of_notMem hpu] at hih ⊢
      exact hih

private lemma block_deg_mono_of_subset {block : List (ℕ × ℕ)} {u c : Finset ℕ} (huc : u ⊆ c) :
    (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum ≤
      (block.map fun q => if q.1 ∈ c then (q.2 : ℝ) else 0).sum := by
  induction block with
  | nil => simp
  | cons hd rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (if hd.1 ∈ u then (hd.2 : ℝ) else 0) ≤ (if hd.1 ∈ c then (hd.2 : ℝ) else 0) := by
      by_cases h : hd.1 ∈ u
      · simp [h, huc h]
      · simp [h]; split_ifs <;> positivity
    linarith

private lemma checkCellOrdScalars_extra_sound {grid : SharedPrimeGrid} {bins18 : ℕ → PrimeBin18}
    {c : FiniteCellCert} {gapLo18 : ℤ} {cntLo18 fCntLo18 fDegLo18 : SciHi18}
    (hscal : checkCellOrdScalars grid bins18 c gapLo18 cntLo18 fCntLo18 fDegLo18 = true) :
    0 < computeVolLo18 bins18 c.zBin ∧ 0 < c.aDen ∧ 0 < c.bDen ∧ 0 < c.stepInv ∧
    (c.mode = .quad → 0 ≤ c.extraHi ∧
      (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (c.extraHi : ℝ) / (SCALE : ℝ)) ∧
    (c.mode = .linear → c.extraHi = 0) ∧
    c.lowerMode ≠ 1 ∧
    (c.lowerMode = 2 →
      SciHi18.leSciHi fCntLo18 c.lowerFoldCntSci = true ∧
      SciHi18.leSciHi fDegLo18 c.lowerFoldDegSci = true) := by
  unfold checkCellOrdScalars at hscal
  set v18 : ℤ := computeVolLo18 bins18 c.zBin
  have hguard : ¬ (bleInt v18 0 || c.aDen == 0 || c.bDen == 0 || c.stepInv == 0) = true := by
    intro hg; simp only [hg, ↓reduceIte, Bool.false_eq_true] at hscal
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hscal
  simp only [Bool.or_eq_true, bleInt_eq, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
  have hv18_pos : 0 < v18 := by lia
  have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero hguard.1.1.2
  have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hguard.1.2
  have hsi_pos : 0 < c.stepInv := Nat.pos_of_ne_zero hguard.2
  simp only [Bool.and_eq_true] at hscal
  rcases hscal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hextraOk⟩, _⟩, _⟩, _⟩, hlCntOk⟩
  refine ⟨hv18_pos, haDen_pos, hbDen_pos, hsi_pos, ?_, ?_, ?_, ?_⟩
  · intro hmq
    rw [hmq] at hextraOk
    dsimp only at hextraOk
    obtain ⟨hnn, hbd⟩ := checkRatExpNegLeScale_sound hextraOk
    refine ⟨hnn, ?_⟩
    have haR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen_pos
    have hbR : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr hbDen_pos
    have heq : (((3 * c.bNum * c.bNum + 30 * c.bNum * c.bDen + 50 * c.bDen * c.bDen : ℕ) : ℝ) /
        ((c.bDen * c.bDen : ℕ) : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) =
        (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) := by
      have hexp : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -((c.aNum : ℝ) / (c.aDen : ℝ)) / 2 := by
        push_cast; field_simp [haR.ne']
      rw [hexp]; push_cast; field_simp [hbR.ne']
    rwa [heq] at hbd
  · intro hml
    rw [hml] at hextraOk
    simpa only [beq_iff_eq] using hextraOk
  · intro h1; simp [h1] at hlCntOk
  · intro h2
    simp only [h2, beq_self_eq_true, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at hlCntOk
    exact hlCntOk

/-- Helper: `headProfileMass` and `headProfileDeg` are nonnegative for any odd-prime block. -/
private lemma headProfile_nonneg {block : List (ℕ × ℕ)} (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (side prim : Bool) (k : ℕ) :
    0 ≤ headProfileMass block side prim k ∧ 0 ≤ headProfileDeg block side prim k := by
  have hw_nn : ∀ u ⊆ (block.map Prod.fst).toFinset,
      0 ≤ ∏ p ∈ u, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1) := fun u hu =>
    Finset.prod_nonneg fun p hp => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (hu hp)) with ⟨q, hq, rfl⟩
      have hq3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h3 q hq
      cases prim <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
  have hdeg_nn : ∀ u : Finset ℕ, 0 ≤ (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum := fun u =>
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
      split_ifs <;> positivity
  constructor
  · exact Finset.sum_nonneg fun u hu => mul_nonneg (hw_nn u (Finset.mem_powerset.mp hu)) (abs_nonneg _)
  · exact Finset.sum_nonneg fun u hu =>
      mul_nonneg (mul_nonneg (hw_nn u (Finset.mem_powerset.mp hu)) (hdeg_nn u)) (abs_nonneg _)

/-- Helper: `fullConductorSum` linear decomposition `w(u) * (A + B * g(u))`. -/
private lemma fullConductorSum_linear_split (A B : ℝ) (c : Finset ℕ → ℝ) (w g : Finset ℕ → ℝ) (E : Finset ℕ) :
    fullConductorSum c (fun u => w u * (A + B * g u)) E =
      A * fullConductorSum c w E + B * fullConductorSum c (fun u => w u * g u) E := by
  unfold fullConductorSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- Helper: `fullConductorSum` constant pullout `w(u) * A`. -/
private lemma fullConductorSum_const_mul (A : ℝ) (c : Finset ℕ → ℝ) (w : Finset ℕ → ℝ) (E : Finset ℕ) :
    fullConductorSum c (fun u => w u * A) E = A * fullConductorSum c w E := by
  unfold fullConductorSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- Helper: `fullConductorSum` monotone in `weight`! -/
private lemma fullConductorSum_mono {c w₁ w₂ : Finset ℕ → ℝ} {E : Finset ℕ}
    (h : ∀ u ⊆ E, w₁ u ≤ w₂ u) :
    fullConductorSum c w₁ E ≤ fullConductorSum c w₂ E :=
  Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (h u (Finset.mem_powerset.mp hu)) (abs_nonneg _)

/-- Helper: if `upperConductorCoeff coeff E u ≠ 0`, there exists `c ⊆ E` with `u ⊆ c` and `coeff c ≠ 0`! -/
private lemma exists_mem_support_of_upperConductorCoeff_ne_zero {coeff : Finset ℕ → ℝ}
    {E u : Finset ℕ} (hne : upperConductorCoeff coeff E u ≠ 0) :
    ∃ c ⊆ E, u ⊆ c ∧ coeff c ≠ 0 := by
  by_contra hall; push Not at hall
  apply hne
  unfold upperConductorCoeff
  apply Finset.sum_eq_zero
  intro c hc
  by_cases huc : u ⊆ c
  · simp [huc, hall c (Finset.mem_powerset.mp hc) huc]
  · simp [huc]

/-- Helper: `ordCoeffAt` bound on plain odd modulus `d` (`log d ≤ cap / stepInv ≤ a ≤ log N`). -/
private lemma plain_ordCoeffAt_bound (hGRH : CitedPremises.UpstreamGRHPremise)
    {grid : SharedPrimeGrid} {c : FiniteCellCert} {N d k maxK : ℕ}
    (hstep_eq : grid.stepInv = c.stepInv) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hextra_q : c.mode = .quad → 0 ≤ c.extraHi ∧
      (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (c.extraHi : ℝ) / (SCALE : ℝ))
    (hbetaTab : c.mode = .quad → k ≤ maxK ∧ checkBetaZeroTabRange grid maxK = true)
    (hd_pos : 0 < d) (hd_odd : Odd d) (hcop : Nat.Coprime N d)
    (hd_le : (d : ℝ) ≤ Real.exp ((k : ℝ) / (c.stepInv : ℝ)))
    (hk_a : (k : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ)) :
    0 ≤ ordCoeffAt grid c k ∧
    |progressionRem c.mode N d| ≤ ((ordCoeffAt grid c k : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_pos)
  have hlogd_le_k : Real.log (d : ℝ) ≤ (k : ℝ) / (c.stepInv : ℝ) :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hd_pos)).mpr hd_le
  have hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ) := hlogd_le_k.trans (hk_a.trans haN)
  rw [progressionRem_eq_coprime_one, progressionRemCoprime_eq_smoothedPsiAPCoprime]
  cases hm : c.mode with
  | quad =>
    obtain ⟨hk_max, hbt⟩ := hbetaTab hm
    obtain ⟨hb0_nn, hb0_bd⟩ := checkBetaZeroTabRange_sound hbt k hk_max
    obtain ⟨he_nn, he_bd⟩ := hextra_q hm
    rw [hstep_eq] at hb0_bd
    refine ⟨by unfold ordCoeffAt; rw [hm]; lia, ?_⟩
    have hprog := quad_progression_error_bound_plain hGRH (N := N) (d := d) (r := N)
      hd_odd hcop ha42 haN hNb hdN
    have hmono := betaZeroBoundReal_mono hlogd_nn hlogd_le_k
    have htot : betaZeroBoundReal (Real.log (d : ℝ)) (Real.log (d : ℝ)) +
        (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤
        ((ordCoeffAt grid c k : ℝ) / (SCALE : ℝ)) := by
      unfold ordCoeffAt; rw [hm, Int.cast_add, add_div]
      linarith [hmono.trans hb0_bd, he_bd]
    have hmul := mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg (N : ℝ))
    have hvol : modeVolumeX .quad (N : ℝ) = (N : ℝ) / 6 := rfl
    unfold modeKernel at *; rw [hvol]
    have hprog' : |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) 1 d N - (N : ℝ) / 6 / (Nat.totient d : ℝ)| ≤
        Real.sqrt (N : ℝ) * (betaZeroBoundReal (Real.log (d : ℝ)) (Real.log (d : ℝ)) +
          (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) := hprog
    linarith [hprog'.trans hmul]
  | linear =>
    have hlin_bd := linearOrdCoeff_le_linearOrdCoeffHi (bNum := c.bNum) (bDen := c.bDen) (k := k) hbDen hsi
    have hlin_nn : 0 ≤ linearOrdCoeffHi c.bNum c.bDen k c.stepInv := by
      have h0 : (0 : ℝ) ≤ max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ((k : ℝ) / (c.stepInv : ℝ))) +
          ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by
        have h1 : (0 : ℝ) ≤ (3127 / 500 : ℝ) := by norm_num
        have h2 : (0 : ℝ) ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by positivity
        linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ((k : ℝ) / (c.stepInv : ℝ)))]
      have hpos : (0 : ℝ) ≤ (linearOrdCoeffHi c.bNum c.bDen k c.stepInv : ℝ) / (SCALE : ℝ) := h0.trans hlin_bd
      have hmul := (div_nonneg_iff.mp hpos).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
      exact_mod_cast hmul.1
    refine ⟨by unfold ordCoeffAt; rw [hm]; exact hlin_nn, ?_⟩
    have hprog := linear_progression_error_bound_plain hGRH (N := N) (d := d) (r := N)
      hd_odd hcop (ha42.trans haN) hdN
    have htot : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800 ≤
        ((ordCoeffAt grid c k : ℝ) / (SCALE : ℝ)) := by
      unfold ordCoeffAt; rw [hm]
      have hm1 : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) ≤
          max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ((k : ℝ) / (c.stepInv : ℝ))) :=
        max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
      linarith [hlin_bd]
    have hmul := mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg (N : ℝ))
    have hvol : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := rfl
    unfold modeKernel at *; rw [hvol]
    linarith [hprog.trans hmul]

private lemma mem_tailPrimesOfBins_ge {stepInv hb z : ℕ} {r : ℕ × ℕ}
    (hr : r ∈ tailPrimesOfBins stepInv hb z) : hb + 1 ≤ r.2 := by
  induction z with
  | zero => simp [tailPrimesOfBins] at hr
  | succ z' ih =>
    unfold tailPrimesOfBins at hr
    by_cases hle : z' + 1 ≤ hb
    · simp [hle] at hr
    · simp only [hle, ↓reduceIte, List.mem_append] at hr
      rcases hr with h1 | h2
      · have := (mem_binPrimeList_iff.mp h1).2; lia
      · exact ih h2

set_option maxHeartbeats 1200000 in
/-- Sub-builder 1 (`hFoldedLower2`): proves the quadratic folded-head lower-bound remainder! -/
private theorem build_prog_foldedLower2
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {bins18 : ℕ → PrimeBin18} {c : FiniteCellCert} {N cap : ℕ}
    {headProfP0 headProfP1 : List (ℤ × ℤ)}
    (heven : Even N) (hsi : 0 < c.stepInv) (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hloCap_le : (c.lowerCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (_hlm2 : c.lowerMode = 2) (_hmodeQ : c.mode = .quad)
    (hfoldNe : c.ordFoldPrime ≠ 0)
    (hcfg : (c.stepInv = 16 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47)) ∨
            (c.stepInv = 8 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47)))
    (hhb_le : (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin)
    (hprofP : HeadProfValid c.stepInv c.ordFoldPrime true cap headProfP0 headProfP1)
    (hv18_pos : 0 < computeVolLo18 bins18 c.zBin)
    (hextra_bd : 0 ≤ c.extraHi ∧
      (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (c.extraHi : ℝ) / (SCALE : ℝ))
    (hfold_lo_cnt : SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProfP0 headProfP1 (-18) true).1.2.getD c.lowerCap SciHi18.zero) c.lowerFoldCntSci = true)
    (hfold_lo_deg : SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProfP0 headProfP1 (-18) true).2.2.getD c.lowerCap SciHi18.zero) c.lowerFoldDegSci = true) :
    let block := (ordFoldBlock c.stepInv c.ordFoldPrime).2
    let foldK : ℕ := if c.ordFoldPrime = 0 then 1
      else ∏ p ∈ (block.map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
    let volReal : ℝ := (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ)
    |rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK d) true c.lowerCap
      ((allPrimesOfBins c.stepInv c.zBin).filter (fun q => decide (¬ q.1 ∣ N)))| /
      (modeVolumeX .quad (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst .quad / volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ)) * c.lowerFoldCntSci.val +
          modeDegSlope .quad c.stepInv * c.lowerFoldDegSci.val)) := by
  intro block foldK volReal
  set hb := (ordFoldBlock c.stepInv c.ordFoldPrime).1
  set head := block.reverse
  set tail := tailPrimesOfBins c.stepInv hb c.zBin
  set E : Finset ℕ := (block.map Prod.fst).toFinset
  set R : Finset ℕ := E.filter (fun p => p ∣ N)
  set E_N : Finset ℕ := E \ R
  have hN_pos : 0 < N := nat_pos_of_log_ge_42 (ha42.trans haN)
  have hsiR_pos : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hvol_pos : 0 < volReal := div_pos (by exact_mod_cast hv18_pos) S18_real_pos
  have hVN_pos : 0 < sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) := sieveVolume_pos_of_even heven _
  have hblk_props := ordFoldBlock_props c.stepInv c.ordFoldPrime
  have hhead_eq : allPrimesOfBins c.stepInv hb = head := allPrimesOfBins_headBlock_eq hcfg
  have hall_split : allPrimesOfBins c.stepInv c.zBin = tail ++ head := by
    rw [allPrimesOfBins_eq_tail_append_head c.stepInv hb c.zBin hhb_le, hhead_eq]
  have hblock_cost : ∀ q ∈ block, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (c.stepInv : ℝ)) := by
    intro q hq
    have hq_all : q ∈ allPrimesOfBins c.stepInv hb := by rw [hhead_eq]; exact List.mem_reverse.mpr hq
    exact allPrimesOfBins_cost_le hq_all
  have hblock_leZ : ∀ q ∈ block, (q.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    intro q hq
    have hq_all : q ∈ allPrimesOfBins c.stepInv c.zBin := by
      rw [hall_split]; exact List.mem_append_right _ (List.mem_reverse.mpr hq)
    exact allPrimesOfBins_le_exp hq_all
  have hEN_eq_filt : E_N = E.filter (fun p => ¬ p ∣ N) := by
    ext p; simp only [E_N, R, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 ⟨h1, hd⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hd⟩ => h2 hd⟩⟩
  have hfoldK_eq : foldK = ∏ p ∈ E_N, p := by
    dsimp only [foldK]; simp only [hfoldNe, ↓reduceIte]; rw [hEN_eq_filt]
  have hfoldK_ne : foldK ≠ 0 := by
    rw [hfoldK_eq]
    exact prod_primes_ne_zero fun p hp => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨q, hq, rfl⟩
      exact (hblk_props.1 q hq).1
  have hfoldK_ex0 : (foldK.primeFactors.card - 16 : ℕ) = 0 := by
    have hsub : foldK.primeFactors ⊆ E := by
      intro p hp
      rw [Nat.mem_primeFactors, hfoldK_eq] at hp
      rcases Prime.exists_mem_finset_dvd hp.1.prime hp.2.1 with ⟨q, hq, hpq⟩
      have hqE := (Finset.mem_sdiff.mp hq).1
      rcases List.mem_map.mp (List.mem_toFinset.mp hqE) with ⟨r, hr, rfl⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hp.1 (hblk_props.1 r hr).1).mp hpq
      exact heq ▸ hqE
    have hcard : foldK.primeFactors.card ≤ block.length :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
    have hle14 : block.length ≤ 14 := by
      rcases hcfg with ⟨_, h19 | h47⟩ | ⟨_, h19 | h47⟩
      · exact (hblk_props.2.2.1 h19).trans (by decide)
      · exact hblk_props.2.2.2 h47
      · exact (hblk_props.2.2.1 h19).trans (by decide)
      · exact hblk_props.2.2.2 h47
    lia
  -- Survival factor `δProd = ∏_{p ∈ R} (1 - 1 / (p - 1))`
  set δProd : ℝ := ∏ p ∈ R, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  have hδ_pos : 0 < δProd := Finset.prod_pos fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1) with ⟨q, hq, rfl⟩
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hblk_props.1 q hq).2
    have : (1 : ℝ) / ((q.1 : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hR_props : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ (p : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hpN⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨q, hq, rfl⟩
    exact ⟨(hblk_props.1 q hq).1, (hblk_props.1 q hq).2, hpN, hblock_leZ q hq⟩
  have hvol_del : volReal ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) * δProd :=
    computeVolLo18_le_sieveVolume_mul_deleted hsi heven hbins18 hR_props
  -- Split `primesN = tailN ++ headN`
  set tailN := tail.filter (fun q => decide (¬ q.1 ∣ N))
  set headN := head.filter (fun q => decide (¬ q.1 ∣ N))
  have hfilt_split : (allPrimesOfBins c.stepInv c.zBin).filter (fun q => decide (¬ q.1 ∣ N)) = tailN ++ headN := by
    rw [hall_split, List.filter_append]
  have hheadN_E : (headN.map Prod.fst).toFinset = E_N := by
    ext p
    simp only [headN, head, E_N, R, E, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_reverse, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hqnd⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, fun h => hqnd h.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩; exact ⟨q, ⟨hq, fun h => hnot ⟨⟨q, hq, rfl⟩, h⟩⟩, rfl⟩
  have hheadN_nodup : (headN.map Prod.fst).Nodup := by
    have h1 : (head.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.mpr hblk_props.2.1
    exact h1.sublist ((List.filter_sublist).map Prod.fst)
  -- Per-base head bound via `abs_conductor_regroup_prim_le` + `folded_phi_star_deletion_contraction`!
  set C0 : ℝ := (((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ)
  have h35_le : (3 / 5 : ℝ) + (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ C0 := by
    have hm := (GridI.ofRatParts_mem 3 (by decide : 0 < 5)).2
    have h35 : ((3 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = (3 / 5 : ℝ) := by norm_num
    rw [h35] at hm
    dsimp [C0]; rw [Int.cast_add, add_div]; linarith [hextra_bd.2]
  let Valid : ℕ → ℕ → ℕ → Prop := fun B c_t k' =>
    Odd B ∧ 0 < B ∧ Nat.Coprime N B ∧ (∀ p ∈ E_N, ¬ p ∣ B) ∧
    (B : ℝ) ≤ Real.exp ((c_t : ℝ) / (c.stepInv : ℝ)) ∧ c_t + k' ≤ c.lowerCap
  have htail_step : ∀ q ∈ tailN, ∀ B c_t k', Valid B c_t k' → q.2 ≤ k' →
      Valid (B * q.1) (c_t + q.2) (k' - q.2) := by
    intro q hq B c_t k' ⟨hBo, hBp, hBN, hBE, hBexp, hck⟩ hqk
    have hq_mem := List.mem_filter.mp hq
    have hq_all : q ∈ allPrimesOfBins c.stepInv c.zBin := by rw [hall_split]; exact List.mem_append_left _ hq_mem.1
    have hqP := allPrimesOfBins_primes3 hq_all
    have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hq_mem.2
    have hq_tail : hb + 1 ≤ q.2 := mem_tailPrimesOfBins_ge hq_mem.1
    refine ⟨hBo.mul (hqP.1.odd_of_ne_two (by lia)), mul_pos hBp hqP.1.pos,
      hBN.mul_right (hqP.1.coprime_iff_not_dvd.mpr hqnd).symm, ?_, ?_, by lia⟩
    · intro p hp hpdvd
      have hpE := (Finset.mem_sdiff.mp hp).1
      rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨r, hr, rfl⟩
      rcases (hblk_props.1 r hr).1.dvd_mul.mp hpdvd with h1 | h2
      · exact hBE r.1 hp h1
      · have hr_eq : r.1 = q.1 := (Nat.prime_dvd_prime_iff_eq (hblk_props.1 r hr).1 hqP.1).mp h2
        have hr_le : (r.1 : ℝ) ≤ Real.exp ((hb : ℝ) / (c.stepInv : ℝ)) :=
          allPrimesOfBins_le_exp (by rw [hhead_eq]; exact List.mem_reverse.mpr hr)
        have hq_gt : Real.exp ((hb : ℝ) / (c.stepInv : ℝ)) < (q.1 : ℝ) := by
          have hqm := mem_oddPrimesInBin_iff.mp (mem_allPrimesOfBins_iff.mp hq_all).2.2
          have hle : (hb : ℝ) / (c.stepInv : ℝ) ≤ binLo c.stepInv q.2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show hb ≤ q.2 - 1 by lia)) hsiR_pos.le
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr hle) hqm.1
        rw [hr_eq] at hr_le; linarith
    · have hqexp := allPrimesOfBins_cost_le hq_all
      calc ((B * q.1 : ℕ) : ℝ) = (B : ℝ) * (q.1 : ℝ) := by push_cast; rfl
        _ ≤ Real.exp ((c_t : ℝ) / (c.stepInv : ℝ)) * Real.exp ((q.2 : ℝ) / (c.stepInv : ℝ)) :=
            mul_le_mul hBexp hqexp (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((c_t + q.2 : ℕ) : ℝ) / (c.stepInv : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hbase : ∀ B c_t side k', Valid B c_t k' →
      |rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK (B * d)) side k' headN| ≤
        (Real.sqrt (N : ℝ) * C0 / δProd) * headProfileMass block side true k' +
        (Real.sqrt (N : ℝ) * modeDegSlope .quad c.stepInv / δProd) *
          (headProfileDeg block side true k' + (c_t : ℝ) * headProfileMass block side true k') := by
    intro B c_t side k' ⟨hBo, hBp, hBN, hBE, hBexp, hck⟩
    have : NeZero B := ⟨hBp.ne'⟩
    have hlogB_le : Real.log (B : ℝ) ≤ (c_t : ℝ) / (c.stepInv : ℝ) :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hBp)).mpr hBexp
    have hEN_props : ∀ p ∈ E_N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B ∧ ¬ p ∣ N ∧ p ∣ foldK := by
      intro p hp
      have hpE := (Finset.mem_sdiff.mp hp).1
      have hpnd : ¬ p ∣ N := fun hd => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpE, hd⟩)
      rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨q, hq, rfl⟩
      exact ⟨(hblk_props.1 q hq).1, (hblk_props.1 q hq).2, hBE q.1 hp, hpnd,
        hfoldK_eq ▸ Finset.dvd_prod_of_mem _ hp⟩
    have hsum_eq : rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK (B * d)) side k' headN =
        ∑ c_s ∈ E_N.powerset, rosserDivisorCoeff side k' head c_s * (∏ p ∈ c_s, ((p : ℝ) - 1)) *
          progressionRemCoprime .quad N foldK (B * ∏ p ∈ c_s, p) := by
      rw [rosserDivisorSum_eq_sum_coeff headN hheadN_nodup (fun q hq =>
        (hblk_props.1 q (List.mem_reverse.mp (List.mem_filter.mp hq).1)).2), hheadN_E]
      refine Finset.sum_congr rfl fun c_s hc_s => ?_
      rw [rosserDivisorCoeff_filter_eq (fun p => decide (¬ p ∣ N)) head side k' c_s
        (fun p hp => decide_eq_true (hEN_props p (Finset.mem_powerset.mp hc_s hp)).2.2.2.1)]
    rw [hsum_eq]
    let degU : Finset ℕ → ℝ := fun u => (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum
    let F : Finset ℕ → ℝ := fun u =>
      Real.sqrt (N : ℝ) * (C0 + modeDegSlope .quad c.stepInv * ((c_t : ℝ) + degU u))
    have hreg := abs_conductor_regroup_prim_le .quad hBN hEN_props (rosserDivisorCoeff side k' head) F ?_ ?_
    · -- Contract `E_N = E \ R` to `E` using `folded_phi_star_deletion_contraction`!
      have hsplitF : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
            (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * F u) E_N =
          (Real.sqrt (N : ℝ) * (C0 + modeDegSlope .quad c.stepInv * (c_t : ℝ))) *
            fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
              (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N +
          (Real.sqrt (N : ℝ) * modeDegSlope .quad c.stepInv) *
            fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * degU u) E_N := by
        unfold fullConductorSum
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by dsimp only [F]; ring
      have hE3 : ∀ p ∈ E, 3 ≤ p := fun p hp => by
        rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨q, hq, rfl⟩; exact (hblk_props.1 q hq).2
      have hcon1 := folded_phi_star_deletion_contraction (rosserDivisorCoeff side k' head) (fun _ => 1)
        E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
      have hcon2 := folded_phi_star_deletion_contraction (rosserDivisorCoeff side k' head) degU
        E R (Finset.filter_subset _ E) hE3
        (fun u _ => List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; split_ifs <;> positivity)
        (fun p _ u _ => block_deg_mono_of_subset (Finset.subset_insert p u))
      simp only [mul_one] at hcon1
      have h1_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
            (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N ≤ headProfileMass block side true k' / δProd := by
        rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileMass, ite_true] using hcon1
      have h2_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
            (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * degU u) E_N ≤ headProfileDeg block side true k' / δProd := by
        rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileDeg, ite_true] using hcon2
      have hC0_nn : 0 ≤ C0 := le_trans (by positivity) h35_le
      have hsl_nn : 0 ≤ modeDegSlope .quad c.stepInv := by unfold modeDegSlope modeLogSlope; positivity
      have hstep1 := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (by positivity : 0 ≤ C0 + modeDegSlope .quad c.stepInv * (c_t : ℝ)))
      have hstep2 := mul_le_mul_of_nonneg_left h2_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn)
      rw [hsplitF] at hreg
      calc |∑ c_s ∈ E_N.powerset, rosserDivisorCoeff side k' head c_s * (∏ p ∈ c_s, ((p : ℝ) - 1)) *
              progressionRemCoprime .quad N foldK (B * ∏ p ∈ c_s, p)|
          ≤ (Real.sqrt (N : ℝ) * (C0 + modeDegSlope .quad c.stepInv * (c_t : ℝ))) * (headProfileMass block side true k' / δProd) +
            (Real.sqrt (N : ℝ) * modeDegSlope .quad c.stepInv) * (headProfileDeg block side true k' / δProd) := by linarith
        _ = _ := by ring
    · -- `u = ∅`: pointwise bound on every `χ : DirichletCharacter ℂ B`!
      intro _
      have hBN_log : Real.log (B : ℝ) ≤ Real.log (N : ℝ) :=
        hlogB_le.trans ((div_le_div_of_nonneg_right (by exact_mod_cast (show c_t ≤ c.lowerCap by lia)) hsiR_pos.le).trans (hloCap_le.trans haN))
      have hphiB_pos : (0 : ℝ) < (Nat.totient B : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hBp)
      have hcardB : ((Finset.univ : Finset (DirichletCharacter ℂ B)).card : ℝ) = (Nat.totient B : ℝ) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      have hper : ∀ χ : DirichletCharacter ℂ B,
          ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) foldK χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤ F ∅ := by
        intro χ
        have hq := quad_primitive_char_error_bound hGRH (N := N) (K := foldK) (d := B)
          hfoldK_ne ha42 haN hNb hBN_log χ
        rw [hfoldK_ex0] at hq
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hq
        refine hq.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
        have hdeg0 : degU ∅ = 0 := List.sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; simp
        rw [hdeg0, add_zero]
        by_cases hχ1 : χ = 1
        · simp only [hχ1, ↓reduceIte]
          have : 0 ≤ modeDegSlope .quad c.stepInv * (c_t : ℝ) := by unfold modeDegSlope modeLogSlope; positivity
          linarith [h35_le]
        · simp only [hχ1, ↓reduceIte]
          have hcond_le : Real.log (χ.conductor : ℝ) ≤ (c_t : ℝ) / (c.stepInv : ℝ) :=
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
              (by exact_mod_cast Nat.le_of_dvd hBp χ.conductor_dvd_level)).trans hlogB_le
          have hslope : (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) ≤ modeDegSlope .quad c.stepInv * (c_t : ℝ) := by
            have heq : (50 / 193 : ℝ) * ((c_t : ℝ) / (c.stepInv : ℝ)) = modeDegSlope .quad c.stepInv * (c_t : ℝ) := by
              unfold modeDegSlope modeLogSlope; ring
            linarith
          linarith [h35_le]
      have hsum : ∑ χ : DirichletCharacter ℂ B,
            ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) foldK χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
          (Nat.totient B : ℝ) * F ∅ := by
        rw [← hcardB, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun χ _ => hper χ
      have hmk : modeKernel .quad = ordQuadKernel := rfl
      have hmv : modeVolumeX .quad (N : ℝ) = (N : ℝ) / 6 := rfl
      have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
      rw [hmk, hmv, hcast6]
      calc (1 / (Nat.totient B : ℝ)) * _ ≤ (1 / (Nat.totient B : ℝ)) * ((Nat.totient B : ℝ) * F ∅) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = F ∅ := by field_simp [hphiB_pos.ne']
    · -- `u ≠ ∅`: pointwise bound on every nonprincipal `χ : DirichletCharacter ℂ (B * ∏ p ∈ u, p)`!
      intro u hu hu0 hcz χ hχ1
      obtain ⟨c_sup, hc_sub, huc, hc_ne⟩ := exists_mem_support_of_upperConductorCoeff_ne_zero hcz
      have hhead_nodup : (head.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.mpr hblk_props.2.1
      have hsup := rosserDivisorCoeff_support_cost head hhead_nodup side k' c_sup hc_ne
      have hdeg_le_k : degU u ≤ (k' : ℝ) := by
        have h1 := block_deg_mono_of_subset (block := block) huc
        have hrev_sum : (((head.map fun q => if q.1 ∈ c_sup then q.2 else 0).sum : ℕ) : ℝ) =
            (block.map fun q => if q.1 ∈ c_sup then (q.2 : ℝ) else 0).sum := by
          dsimp [head]; rw [List.map_reverse, List.sum_reverse, Nat.cast_list_sum, List.map_map]
          congr 1; refine List.map_congr_left fun q _ => by dsimp [Function.comp]; split_ifs <;> simp
        rw [← hrev_sum] at h1
        exact h1.trans (by exact_mod_cast hsup.2)
      have hdu_pos : 0 < B * ∏ p ∈ u, p := mul_pos hBp (Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props p (hu hp)).1))
      have : NeZero (B * ∏ p ∈ u, p) := ⟨hdu_pos.ne'⟩
      have hlog_du : Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) ≤ ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) := by
        rw [log_mul_prod_primes_eq hBp fun p hp => (hEN_props p (hu hp)).1]
        have hlu := sum_log_le_block_deg hsi hblk_props.2.1 (fun q hq => (hblk_props.1 q hq).2) hblock_cost
          (hu.trans Finset.sdiff_subset)
        rw [add_div]; linarith
      have hduN : Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 : ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) ≤ (c.lowerCap : ℝ) / (c.stepInv : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsiR_pos.le
          have : (c_t : ℝ) + (k' : ℝ) ≤ (c.lowerCap : ℝ) := by exact_mod_cast hck
          linarith
        exact hlog_du.trans (h1.trans (hloCap_le.trans haN))
      have hq := quad_primitive_char_error_bound hGRH (N := N) (K := foldK) (d := B * ∏ p ∈ u, p)
        hfoldK_ne ha42 haN hNb hduN χ
      simp only [hχ1, ↓reduceIte, sub_zero, hfoldK_ex0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hq
      have hmk : modeKernel .quad = ordQuadKernel := rfl
      rw [hmk]
      refine hq.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hdu_pos χ.conductor_dvd_level)).trans hlog_du
      have hslope : (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) ≤
          modeDegSlope .quad c.stepInv * ((c_t : ℝ) + degU u) := by
        have heq : (50 / 193 : ℝ) * (((c_t : ℝ) + degU u) / (c.stepInv : ℝ)) =
            modeDegSlope .quad c.stepInv * ((c_t : ℝ) + degU u) := by
          unfold modeDegSlope modeLogSlope; ring
        linarith
      linarith [h35_le]
  -- Propagate across `tailN`, lift `tailN → tail`, apply `runFoldedDp18_sound`, and divide by `modeVolumeX * sieveVolume`!
  have hprop := abs_rosserDivisorSum_append_le Valid
    (fun d => progressionRemCoprime .quad N foldK d)
    (fun k => headProfileMass block false true k) (fun k => headProfileMass block true true k)
    (fun k => headProfileDeg block false true k) (fun k => headProfileDeg block true true k)
    (Real.sqrt (N : ℝ) * C0 / δProd) (Real.sqrt (N : ℝ) * modeDegSlope .quad c.stepInv / δProd)
    headN tailN htail_step (fun B c_t side k' hv => by cases side <;> simpa using hbase B c_t _ k' hv)
    1 0 true c.lowerCap ⟨odd_one, one_pos, Nat.coprime_one_right N, fun p hp h1 => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨r, hr, rfl⟩
      exact (hblk_props.1 r hr).1.ne_one (Nat.dvd_one.mp h1), by simp, by lia⟩
  simp only [one_mul, Nat.cast_zero, zero_mul, add_zero] at hprop
  have hhp_nn := fun s k => headProfile_nonneg (fun q hq => (hblk_props.1 q hq).2) s true k
  have hfilt_le := rosserWeighted_filter_le (fun k => (hhp_nn false k).1) (fun k => (hhp_nn true k).1)
    (fun k => (hhp_nn false k).2) (fun k => (hhp_nn true k).2) (fun q => decide (¬ q.1 ∣ N)) tail true c.lowerCap
  have hfdp := runFoldedDp18_sound (stepInv := c.stepInv) (headBins := hb) (zBin := c.zBin) (cap := cap)
    (bins18 := bins18) (headProf0 := headProfP0) (headProf1 := headProfP1) (profExp := -18) (trackDeg := true)
    (fun k => headProfileMass block false true k) (fun k => headProfileMass block true true k)
    (fun k => headProfileDeg block false true k) (fun k => headProfileDeg block true true k)
    ⟨fun k => (hhp_nn false k).1, fun k => (hhp_nn true k).1, fun k => (hhp_nn false k).2, fun k => (hhp_nn true k).2⟩
    hhb_le (fun j hj1 hj2 => hbins18 j (by lia) hj2)
    ⟨hprofP.1, fun k hk => ⟨_, rfl, hprofP.2.2.1 k hk⟩⟩
    ⟨hprofP.2.1, fun k hk => ⟨_, rfl, hprofP.2.2.2 k hk⟩⟩
  have hcnt_le : rosserWeightedCount (fun k => headProfileMass block false true k)
      (fun k => headProfileMass block true true k) true c.lowerCap tail ≤ c.lowerFoldCntSci.val :=
    (SciHi18.memUpper_to_sciHi (hfdp.2.1 c.lowerCap hloCap) hfold_lo_cnt).2
  have hdeg_le : rosserWeightedDeg (fun k => headProfileMass block false true k)
      (fun k => headProfileMass block true true k)
      (fun k => headProfileDeg block false true k) (fun k => headProfileDeg block true true k)
      true c.lowerCap tail ≤ c.lowerFoldDegSci.val :=
    (SciHi18.memUpper_to_sciHi ((hfdp.2.2 rfl).2 c.lowerCap hloCap) hfold_lo_deg).2
  have hC0_nn : 0 ≤ C0 := le_trans (by positivity) h35_le
  have hsl_nn : 0 ≤ modeDegSlope .quad c.stepInv := by unfold modeDegSlope modeLogSlope; positivity
  set S_all : ℝ := C0 * c.lowerFoldCntSci.val + modeDegSlope .quad c.stepInv * c.lowerFoldDegSci.val
  have hnum_le : |rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK d) true c.lowerCap
        ((allPrimesOfBins c.stepInv c.zBin).filter (fun q => decide (¬ q.1 ∣ N)))| ≤
      Real.sqrt (N : ℝ) * (S_all / δProd) := by
    rw [hfilt_split]
    have h1 := mul_le_mul_of_nonneg_left (hfilt_le.1.trans hcnt_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn) hδ_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (hfilt_le.2.trans hdeg_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn) hδ_pos.le)
    calc |rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK d) true c.lowerCap (tailN ++ headN)|
        ≤ (Real.sqrt (N : ℝ) * C0 / δProd) * c.lowerFoldCntSci.val +
          (Real.sqrt (N : ℝ) * modeDegSlope .quad c.stepInv / δProd) * c.lowerFoldDegSci.val := by linarith
      _ = Real.sqrt (N : ℝ) * (S_all / δProd) := by dsimp only [S_all]; ring
  have hS_nn : 0 ≤ S_all := by
    have h1 : 0 ≤ c.lowerFoldCntSci.val := le_trans (rosserWeightedCount_nonneg (fun k => (hhp_nn false k).1) (fun k => (hhp_nn true k).1) _ _ _) hcnt_le
    have h2 : 0 ≤ c.lowerFoldDegSci.val := le_trans (rosserWeightedDeg_nonneg (fun k => (hhp_nn false k).1) (fun k => (hhp_nn true k).1) (fun k => (hhp_nn false k).2) (fun k => (hhp_nn true k).2) _ _ _) hdeg_le
    dsimp only [S_all]; positivity
  have hvol_div : (S_all / δProd) / sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ≤ S_all / volReal :=
    folded_conductor_div_VN_le (div_nonneg hS_nn hδ_pos.le) hδ_pos hvol_pos hVN_pos
      (mul_div_cancel₀ _ hδ_pos.ne').le hvol_del
  have hsq_div := sqrt_div_modeVolumeX_le .quad hN_pos haN
  calc |rosserDivisorSum (fun d => progressionRemCoprime .quad N foldK d) true c.lowerCap
          ((allPrimesOfBins c.stepInv c.zBin).filter (fun q => decide (¬ q.1 ∣ N)))| /
        (modeVolumeX .quad (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
      ≤ (Real.sqrt (N : ℝ) * (S_all / δProd)) /
        (modeVolumeX .quad (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos (modeVolumeX_pos .quad (Nat.cast_pos.mpr hN_pos)) hVN_pos).le
    _ = (Real.sqrt (N : ℝ) / modeVolumeX .quad (N : ℝ)) *
        ((S_all / δProd) / sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by ring
    _ ≤ (modeNormConst .quad * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * (S_all / volReal) :=
        mul_le_mul hsq_div hvol_div (div_nonneg (div_nonneg hS_nn hδ_pos.le) hVN_pos.le) (by unfold modeNormConst; positivity)
    _ = ((modeNormConst .quad / volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * S_all := by ring

private lemma betaZeroBoundReal_mono_right {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    betaZeroBoundReal x y₂ ≤ betaZeroBoundReal x y₁ := by
  unfold betaZeroBoundReal
  apply max_le (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hexp : Real.exp (-y₂ / 2) ≤ Real.exp (-y₁ / 2) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma qBaseNoExtraOf_mom_sound {stepInv j pPower : ℕ} {box : PrimeBinData}
    (hpPow : pPower = 1 ∨ pPower = 2) (hqv : PrimeBinQuadValid stepInv j box) :
    0 ≤ qBaseNoExtraOf box pPower false ∧
    betaZeroBoundReal ((pPower : ℝ) * binHi stepInv j) ((pPower : ℝ) * binLo stepInv j) ≤
      (qBaseNoExtraOf box pPower false : ℝ) / (SCALE : ℝ) := by
  have hge35 : ∀ x y : ℝ, (0 : ℝ) ≤ betaZeroBoundReal x y := fun x y =>
    le_trans (by norm_num : (0 : ℝ) ≤ 3 / 5) (le_max_left _ _)
  rcases hpPow with rfl | rfl
  · have hbd : betaZeroBoundReal ((1 : ℕ) * binHi stepInv j) ((1 : ℕ) * binLo stepInv j) ≤
        (qBaseNoExtraOf box 1 false : ℝ) / (SCALE : ℝ) := by
      simpa [qBaseNoExtraOf] using hqv.qMom1_valid
    have hnnR : (0 : ℝ) ≤ (qBaseNoExtraOf box 1 false : ℝ) / (SCALE : ℝ) := (hge35 _ _).trans hbd
    have hnn : 0 ≤ qBaseNoExtraOf box 1 false := by
      have := (div_nonneg_iff.mp hnnR).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
      exact_mod_cast this.1
    exact ⟨hnn, hbd⟩
  · have hbd : betaZeroBoundReal ((2 : ℕ) * binHi stepInv j) ((2 : ℕ) * binLo stepInv j) ≤
        (qBaseNoExtraOf box 2 false : ℝ) / (SCALE : ℝ) := by
      simpa [qBaseNoExtraOf] using hqv.qMom2_valid
    have hnnR : (0 : ℝ) ≤ (qBaseNoExtraOf box 2 false : ℝ) / (SCALE : ℝ) := (hge35 _ _).trans hbd
    have hnn : 0 ≤ qBaseNoExtraOf box 2 false := by
      have := (div_nonneg_iff.mp hnnR).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
      exact_mod_cast this.1
    exact ⟨hnn, hbd⟩

private lemma qBaseNoExtraOf_prim_sound {stepInv j pPower : ℕ} {box : PrimeBinData}
    (hpPow : pPower = 1 ∨ pPower = 2) (hj2 : 2 ≤ j) (hqv : PrimeBinQuadValid stepInv j box) :
    0 ≤ qBaseNoExtraOf box pPower true ∧
    qPrimBaseReal pPower (binLo stepInv j) (binHi stepInv j) ≤
      (qBaseNoExtraOf box pPower true : ℝ) / (SCALE : ℝ) := by
  have hge0 : ∀ pp lo hi, (0 : ℝ) ≤ qPrimBaseReal pp lo hi := fun _ _ _ => le_max_left _ _
  rcases hpPow with rfl | rfl
  · have hbd : qPrimBaseReal 1 (binLo stepInv j) (binHi stepInv j) ≤
        (qBaseNoExtraOf box 1 true : ℝ) / (SCALE : ℝ) := by
      simpa [qBaseNoExtraOf] using hqv.qPrim1_valid hj2
    have hnnR : (0 : ℝ) ≤ (qBaseNoExtraOf box 1 true : ℝ) / (SCALE : ℝ) := (hge0 _ _ _).trans hbd
    have hnn : 0 ≤ qBaseNoExtraOf box 1 true := by
      have := (div_nonneg_iff.mp hnnR).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
      exact_mod_cast this.1
    exact ⟨hnn, hbd⟩
  · have hbd : qPrimBaseReal 2 (binLo stepInv j) (binHi stepInv j) ≤
        (qBaseNoExtraOf box 2 true : ℝ) / (SCALE : ℝ) := by
      simpa [qBaseNoExtraOf] using hqv.qPrim2_valid hj2
    have hnnR : (0 : ℝ) ≤ (qBaseNoExtraOf box 2 true : ℝ) / (SCALE : ℝ) := (hge0 _ _ _).trans hbd
    have hnn : 0 ≤ qBaseNoExtraOf box 2 true := by
      have := (div_nonneg_iff.mp hnnR).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
      exact_mod_cast this.1
    exact ⟨hnn, hbd⟩

private lemma sqrt_mul_exp_neg_half_ge_one_audit {N : ℕ} {a : ℝ}
    (hN : 0 < N) (haN : a ≤ Real.log (N : ℝ)) :
    1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]; congr 1; ring
  rw [hsq, ← Real.exp_add]
  exact Real.one_le_exp (by linarith)

private lemma primeBinSet_elem_props {N stepInv zBin j pPower q : ℕ}
    (heven : Even N) (hsi : 0 < stepInv) (hj : zBin + 1 ≤ j)
    (hpPow : pPower = 1 ∨ pPower = 2) (hq : q ∈ primeBinSet N stepInv j) :
    q.Prime ∧ 2 < q ∧ Odd (q ^ pPower) ∧ 0 < q ^ pPower ∧ Nat.Coprime N (q ^ pPower) ∧
    Real.exp (binLo stepInv j) < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (binHi stepInv j) ∧
    (pPower : ℝ) * binLo stepInv j < Real.log ((q ^ pPower : ℕ) : ℝ) ∧
    Real.log ((q ^ pPower : ℕ) : ℝ) ≤ ((pPower * j : ℕ) : ℝ) / (stepInv : ℝ) ∧
    (∀ r : ℕ, r.Prime → (r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) →
      r ≠ q ∧ Nat.Coprime q r ∧ ¬ r ∣ q ^ pPower) := by
  simp only [primeBinSet, Finset.mem_filter] at hq
  rcases hq with ⟨_, hqP, hqnd, hqlo, hqhi⟩
  have hqne2 : q ≠ 2 := fun h2 => hqnd (h2 ▸ even_iff_two_dvd.mp heven)
  have hq2 : 2 < q := by have := hqP.two_le; lia
  have hqOdd : Odd q := hqP.odd_of_ne_two hqne2
  have hqP_pos : 0 < q ^ pPower := pow_pos hqP.pos pPower
  have hqP_cop : Nat.Coprime N (q ^ pPower) := (hqP.coprime_iff_not_dvd.mpr hqnd).symm.pow_right pPower
  have hpP_posR : (0 : ℝ) < (pPower : ℝ) := by rcases hpPow with rfl | rfl <;> norm_num
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqP.pos
  have hlog_eq : Real.log ((q ^ pPower : ℕ) : ℝ) = (pPower : ℝ) * Real.log (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlog_lo : binLo stepInv j < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hqR_pos).mpr hqlo
  have hlog_hi : Real.log (q : ℝ) ≤ binHi stepInv j := (Real.log_le_iff_le_exp hqR_pos).mpr hqhi
  have hlog_p_hi : Real.log ((q ^ pPower : ℕ) : ℝ) ≤ ((pPower * j : ℕ) : ℝ) / (stepInv : ℝ) := by
    rw [hlog_eq]
    have hmul : (pPower : ℝ) * Real.log (q : ℝ) ≤ (pPower : ℝ) * binHi stepInv j :=
      mul_le_mul_of_nonneg_left hlog_hi hpP_posR.le
    have heq : (pPower : ℝ) * binHi stepInv j = ((pPower * j : ℕ) : ℝ) / (stepInv : ℝ) := by
      unfold binHi; push_cast; ring
    linarith
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  refine ⟨hqP, hq2, hqOdd.pow, hqP_pos, hqP_cop, hqlo, hqhi,
    by rw [hlog_eq]; exact mul_lt_mul_of_pos_left hlog_lo hpP_posR, hlog_p_hi, ?_⟩
  intro r hrP hrZ
  have hle : (zBin : ℝ) / (stepInv : ℝ) ≤ binLo stepInv j :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show zBin ≤ j - 1 by lia)) hsiR.le
  have hr_lt : (r : ℝ) < (q : ℝ) := lt_of_le_of_lt (hrZ.trans (Real.exp_le_exp.mpr hle)) hqlo
  have hr_ne : r ≠ q := fun h => by subst h; linarith
  have hcop : Nat.Coprime q r := (hqP.coprime_iff_not_dvd.mpr fun hd =>
    hr_ne ((Nat.prime_dvd_prime_iff_eq hqP hrP).mp hd).symm)
  have hndvd : ¬ r ∣ q ^ pPower := fun hd =>
    hr_ne ((Nat.prime_dvd_prime_iff_eq hrP hqP).mp (hrP.dvd_of_dvd_pow hd))
  exact ⟨hr_ne, hcop, hndvd⟩

set_option maxHeartbeats 2400000 in
/-- Sub-builder 2 (`hFoldedUpper`): proves all 3 modes (`md = 0, 1, 2`) of the folded-head
    upper-bound remainder on active bins `j ≥ zBin + 1`, `pPower ∈ {1, 2}`! -/
private theorem build_prog_foldedUpper
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grid : SharedPrimeGrid} {bins18 : ℕ → PrimeBin18} {c : FiniteCellCert}
    {N cap j k md pPower : ℕ} {box : PrimeBinData} {fCountSci fDegSci : SciHi}
    {headProf00 headProf01 headProfP0 headProfP1 : List (ℤ × ℤ)}
    (heven : Even N) (hstep_eq : grid.stepInv = c.stepInv) (hsi : 0 < c.stepInv)
    (hbDen : 0 < c.bDen) (hZ1 : 1 ≤ c.zBin) (hk_cap : k ≤ cap)
    (hj : c.zBin + 1 ≤ j) (hpPow : pPower = 1 ∨ pPower = 2)
    (hkj_le : pPower * j + k ≤ c.ordCap) (hfoldNe : c.ordFoldPrime ≠ 0)
    (hmd_le : md ≤ 2) (hmd1Q : md = 1 → c.mode = .quad) (hmd2Q : md = 2 → c.mode = .quad)
    (hbins18 : ∀ i, 1 ≤ i → i ≤ c.zBin → PrimeBin18Valid c.stepInv i (bins18 i))
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hordCap_le : (c.ordCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hcfg : (c.stepInv = 16 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47)) ∨
            (c.stepInv = 8 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47)))
    (hhb_le : (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin)
    (hprof0 : HeadProfValid c.stepInv c.ordFoldPrime false cap headProf00 headProf01)
    (hprofP : c.mode = .quad → HeadProfValid c.stepInv c.ordFoldPrime true cap headProfP0 headProfP1)
    (hv18_pos : 0 < computeVolLo18 bins18 c.zBin)
    (hextra_q : c.mode = .quad → 0 ≤ c.extraHi ∧
      (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (c.extraHi : ℝ) / (SCALE : ℝ))
    (hquadBox : c.mode = .quad → PrimeBinQuadValid grid.stepInv j box)
    (hbetaTab : c.mode = .quad → checkBetaZeroTabRange grid (max c.lowerCap c.ordCap) = true)
    (hdp_m2 : md = 2 →
      SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProfP0 headProfP1 (-18) true).1.1.getD k SciHi18.zero) fCountSci = true ∧
      SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProfP0 headProfP1 (-18) true).2.1.getD k SciHi18.zero) fDegSci = true)
    (hdp_m1 : md = 1 →
      SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProf00 headProf01 (-18) (c.mode == .quad)).1.1.getD k SciHi18.zero) fCountSci = true ∧
      SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProf00 headProf01 (-18) (c.mode == .quad)).2.1.getD k SciHi18.zero) fDegSci = true)
    (hdp_m0 : md = 0 →
      SciHi18.leSciHi ((runFoldedDp18 bins18 (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin cap
        headProf00 headProf01 (-18) (c.mode == .quad)).1.1.getD k SciHi18.zero) fCountSci = true) :
    let block := (ordFoldBlock c.stepInv c.ordFoldPrime).2
    let foldK : ℕ := if c.ordFoldPrime = 0 then 1
      else ∏ p ∈ (block.map Prod.fst).toFinset.filter (fun p => ¬ p ∣ N), p
    let volReal : ℝ := (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ)
    let primesN := (allPrimesOfBins c.stepInv c.zBin).filter (fun r => decide (¬ r.1 ∣ N))
    let qCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then qBaseNoExtraOf box pPower false + c.extraHi
      else ordCoeffAt grid c (pPower * j + k)
    0 ≤ qCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d)) false k primesN|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
           else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                modeDegSlope c.mode c.stepInv * fDegSci.val))) := by
  intro block foldK volReal primesN qCoeff
  set hb := (ordFoldBlock c.stepInv c.ordFoldPrime).1
  set head := block.reverse
  set tail := tailPrimesOfBins c.stepInv hb c.zBin
  set E : Finset ℕ := (block.map Prod.fst).toFinset
  set R : Finset ℕ := E.filter (fun p => p ∣ N)
  set E_N : Finset ℕ := E \ R
  have hN_pos : 0 < N := nat_pos_of_log_ge_42 (ha42.trans haN)
  have hsiR_pos : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hvol_pos : 0 < volReal := div_pos (by exact_mod_cast hv18_pos) S18_real_pos
  have hVN_pos : 0 < sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) := sieveVolume_pos_of_even heven _
  have hblk_props := ordFoldBlock_props c.stepInv c.ordFoldPrime
  have hhead_eq : allPrimesOfBins c.stepInv hb = head := allPrimesOfBins_headBlock_eq hcfg
  have hall_split : allPrimesOfBins c.stepInv c.zBin = tail ++ head := by
    rw [allPrimesOfBins_eq_tail_append_head c.stepInv hb c.zBin hhb_le, hhead_eq]
  have hblock_cost : ∀ q ∈ block, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (c.stepInv : ℝ)) := fun q hq =>
    allPrimesOfBins_cost_le (by rw [hhead_eq]; exact List.mem_reverse.mpr hq)
  have hblock_leZ : ∀ q ∈ block, (q.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := fun q hq =>
    allPrimesOfBins_le_exp (by rw [hall_split]; exact List.mem_append_right _ (List.mem_reverse.mpr hq))
  have hEN_eq_filt : E_N = E.filter (fun p => ¬ p ∣ N) := by
    ext p; simp only [E_N, R, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 ⟨h1, hd⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hd⟩ => h2 hd⟩⟩
  have hfoldK_eq : foldK = ∏ p ∈ E_N, p := by
    dsimp only [foldK]; simp only [hfoldNe, ↓reduceIte]; rw [hEN_eq_filt]
  have hfoldK_ne : foldK ≠ 0 := by
    rw [hfoldK_eq]
    exact prod_primes_ne_zero fun p hp => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨r, hr, rfl⟩
      exact (hblk_props.1 r hr).1
  have hfoldK_ex0 : (foldK.primeFactors.card - 16 : ℕ) = 0 := by
    have hsub : foldK.primeFactors ⊆ E := by
      intro p hp
      rw [Nat.mem_primeFactors, hfoldK_eq] at hp
      rcases Prime.exists_mem_finset_dvd hp.1.prime hp.2.1 with ⟨r, hr, hpr⟩
      have hrE := (Finset.mem_sdiff.mp hr).1
      rcases List.mem_map.mp (List.mem_toFinset.mp hrE) with ⟨s, hs, rfl⟩
      exact ((Nat.prime_dvd_prime_iff_eq hp.1 (hblk_props.1 s hs).1).mp hpr) ▸ hrE
    have hcard : foldK.primeFactors.card ≤ block.length :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
    have hle14 : block.length ≤ 14 := by
      rcases hcfg with ⟨_, h19 | h47⟩ | ⟨_, h19 | h47⟩
      · exact (hblk_props.2.2.1 h19).trans (by decide)
      · exact hblk_props.2.2.2 h47
      · exact (hblk_props.2.2.1 h19).trans (by decide)
      · exact hblk_props.2.2.2 h47
    lia
  set δProd : ℝ := ∏ p ∈ R, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  have hδ_pos : 0 < δProd := Finset.prod_pos fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1) with ⟨r, hr, rfl⟩
    have h3 : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (hblk_props.1 r hr).2
    have : (1 : ℝ) / ((r.1 : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hR_props : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ (p : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hpN⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨r, hr, rfl⟩
    exact ⟨(hblk_props.1 r hr).1, (hblk_props.1 r hr).2, hpN, hblock_leZ r hr⟩
  have hvol_del : volReal ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) * δProd :=
    computeVolLo18_le_sieveVolume_mul_deleted hsi heven hbins18 hR_props
  have hE3 : ∀ p ∈ E, 3 ≤ p := fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨r, hr, rfl⟩; exact (hblk_props.1 r hr).2
  set tailN := tail.filter (fun r => decide (¬ r.1 ∣ N))
  set headN := head.filter (fun r => decide (¬ r.1 ∣ N))
  have hfilt_split : primesN = tailN ++ headN := by simp [primesN, tailN, headN, hall_split, List.filter_append]
  have hheadN_E : (headN.map Prod.fst).toFinset = E_N := by
    ext p
    simp only [headN, head, E_N, R, E, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_reverse, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨r, ⟨hr, hrnd⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, fun h => hrnd h.2⟩
    · rintro ⟨⟨r, hr, rfl⟩, hnot⟩; exact ⟨r, ⟨hr, fun h => hnot ⟨⟨r, hr, rfl⟩, h⟩⟩, rfl⟩
  have hhead_nodup : (head.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.mpr hblk_props.2.1
  have hheadN_nodup : (headN.map Prod.fst).Nodup := hhead_nodup.sublist ((List.filter_sublist).map Prod.fst)
  let degU : Finset ℕ → ℝ := fun u => (block.map fun r => if r.1 ∈ u then (r.2 : ℝ) else 0).sum
  -- Common `tailN` step helper parameterized by `q ∈ primeBinSet`
  let ValidQ : ℕ → ℕ → ℕ → ℕ → Prop := fun q B c_t k' =>
    Odd B ∧ 0 < B ∧ Nat.Coprime N B ∧ Nat.Coprime q B ∧ (∀ p ∈ E_N, ¬ p ∣ B) ∧
    (B : ℝ) ≤ Real.exp ((c_t : ℝ) / (c.stepInv : ℝ)) ∧ c_t + k' ≤ k
  have htail_step : ∀ q ∈ primeBinSet N c.stepInv j, ∀ r ∈ tailN, ∀ B c_t k',
      ValidQ q B c_t k' → r.2 ≤ k' → ValidQ q (B * r.1) (c_t + r.2) (k' - r.2) := by
    intro q hq r hr B c_t k' ⟨hBo, hBp, hBN, hBq, hBE, hBexp, hck⟩ hrk
    have hq_props := primeBinSet_elem_props heven hsi hj hpPow hq
    have hr_mem := List.mem_filter.mp hr
    have hr_all : r ∈ allPrimesOfBins c.stepInv c.zBin := by rw [hall_split]; exact List.mem_append_left _ hr_mem.1
    have hrP := allPrimesOfBins_primes3 hr_all
    have hrnd : ¬ r.1 ∣ N := of_decide_eq_true hr_mem.2
    have hr_tail : hb + 1 ≤ r.2 := mem_tailPrimesOfBins_ge hr_mem.1
    have hr_copq : Nat.Coprime q r.1 := (hq_props.2.2.2.2.2.2.2.2.2 r.1 hrP.1 (allPrimesOfBins_le_exp hr_all)).2.1
    refine ⟨hBo.mul (hrP.1.odd_of_ne_two (by lia)), mul_pos hBp hrP.1.pos,
      hBN.mul_right (hrP.1.coprime_iff_not_dvd.mpr hrnd).symm, hBq.mul_right hr_copq, ?_, ?_, by lia⟩
    · intro p hp hpdvd
      have hpE := (Finset.mem_sdiff.mp hp).1
      rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨s, hs, rfl⟩
      rcases (hblk_props.1 s hs).1.dvd_mul.mp hpdvd with h1 | h2
      · exact hBE s.1 hp h1
      · have hs_eq : s.1 = r.1 := (Nat.prime_dvd_prime_iff_eq (hblk_props.1 s hs).1 hrP.1).mp h2
        have hs_le : (s.1 : ℝ) ≤ Real.exp ((hb : ℝ) / (c.stepInv : ℝ)) :=
          allPrimesOfBins_le_exp (by rw [hhead_eq]; exact List.mem_reverse.mpr hs)
        have hr_gt : Real.exp ((hb : ℝ) / (c.stepInv : ℝ)) < (r.1 : ℝ) := by
          have hrm := mem_oddPrimesInBin_iff.mp (mem_allPrimesOfBins_iff.mp hr_all).2.2
          have hle : (hb : ℝ) / (c.stepInv : ℝ) ≤ binLo c.stepInv r.2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show hb ≤ r.2 - 1 by lia)) hsiR_pos.le
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr hle) hrm.1
        rw [hs_eq] at hs_le; linarith
    · have hrexp := allPrimesOfBins_cost_le hr_all
      calc ((B * r.1 : ℕ) : ℝ) = (B : ℝ) * (r.1 : ℝ) := by push_cast; rfl
        _ ≤ Real.exp ((c_t : ℝ) / (c.stepInv : ℝ)) * Real.exp ((r.2 : ℝ) / (c.stepInv : ℝ)) :=
            mul_le_mul hBexp hrexp (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((c_t + r.2 : ℕ) : ℝ) / (c.stepInv : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  -- Helper: finish from a uniform per-`q` bound `S_q ≤ √N * (S_all / δProd)`
  have hfinish : ∀ S_all : ℝ, 0 ≤ S_all →
      (∀ q ∈ primeBinSet N c.stepInv j,
        |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d)) false k primesN| ≤
          Real.sqrt (N : ℝ) * (S_all / δProd)) →
      (∑ q ∈ primeBinSet N c.stepInv j,
        |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d)) false k primesN|) /
        (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
        ((modeNormConst c.mode / volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          (((primeBinSet N c.stepInv j).card : ℝ) * S_all) := by
    intro S_all hS_nn hperq
    have hsum_q : (∑ q ∈ primeBinSet N c.stepInv j,
          |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d)) false k primesN|) ≤
        Real.sqrt (N : ℝ) * ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) := by
      have h1 : (∑ q ∈ primeBinSet N c.stepInv j,
            |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d)) false k primesN|) ≤
          ∑ _q ∈ primeBinSet N c.stepInv j, Real.sqrt (N : ℝ) * (S_all / δProd) :=
        Finset.sum_le_sum fun q hq => hperq q hq
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans_eq (by ring)
    have hCS_nn : 0 ≤ ((primeBinSet N c.stepInv j).card : ℝ) * S_all := mul_nonneg (Nat.cast_nonneg _) hS_nn
    have hvol_div : ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) /
          sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ≤
        (((primeBinSet N c.stepInv j).card : ℝ) * S_all) / volReal :=
      folded_conductor_div_VN_le (div_nonneg hCS_nn hδ_pos.le) hδ_pos hvol_pos hVN_pos
        (mul_div_cancel₀ _ hδ_pos.ne').le hvol_del
    have hsq_div := sqrt_div_modeVolumeX_le c.mode hN_pos haN
    calc (∑ q ∈ primeBinSet N c.stepInv j, _) /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
        ≤ (Real.sqrt (N : ℝ) * ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd)) /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) :=
          div_le_div_of_nonneg_right hsum_q (mul_pos (modeVolumeX_pos c.mode (Nat.cast_pos.mpr hN_pos)) hVN_pos).le
      _ = (Real.sqrt (N : ℝ) / modeVolumeX c.mode (N : ℝ)) *
          (((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) /
            sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by ring
      _ ≤ (modeNormConst c.mode * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / volReal) :=
          mul_le_mul hsq_div hvol_div (div_nonneg (div_nonneg hCS_nn hδ_pos.le) hVN_pos.le)
            (by cases c.mode <;> unfold modeNormConst <;> positivity)
      _ = ((modeNormConst c.mode / volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          (((primeBinSet N c.stepInv j).card : ℝ) * S_all) := by ring
  -- Helper: `degU u ≤ k'` whenever `upperConductorCoeff (rosserDivisorCoeff side k' head) E_N u ≠ 0`
  have hdeg_le_k' : ∀ (side : Bool) (k' : ℕ) (u : Finset ℕ),
      upperConductorCoeff (rosserDivisorCoeff side k' head) E_N u ≠ 0 → degU u ≤ (k' : ℝ) := by
    intro side k' u hcz
    obtain ⟨c_sup, _, huc, hc_ne⟩ := exists_mem_support_of_upperConductorCoeff_ne_zero hcz
    have hsup := rosserDivisorCoeff_support_cost head hhead_nodup side k' c_sup hc_ne
    have h1 := block_deg_mono_of_subset (block := block) huc
    have hrev_sum : (((head.map fun r => if r.1 ∈ c_sup then r.2 else 0).sum : ℕ) : ℝ) =
        (block.map fun r => if r.1 ∈ c_sup then (r.2 : ℝ) else 0).sum := by
      dsimp [head]; rw [List.map_reverse, List.sum_reverse, Nat.cast_list_sum, List.map_map]
      congr 1; refine List.map_congr_left fun r _ => by dsimp [Function.comp]; split_ifs <;> simp
    rw [← hrev_sum] at h1
    exact h1.trans (by exact_mod_cast hsup.2)
  -- Split into the 3 modes `md = 2`, `md = 1`, `md = 0`!
  by_cases hmd2 : md = 2
  · -- **Mode 2 (`md = 2`, `.quad`, primitive-conductor regrouping + `φ*` contraction)**
    have hmQ : c.mode = .quad := hmd2Q hmd2
    have hqv := hquadBox hmQ
    rw [hstep_eq] at hqv
    obtain ⟨hqb_nn, hqb_bd⟩ := qBaseNoExtraOf_prim_sound hpPow (by lia : 2 ≤ j) hqv
    obtain ⟨he_nn, he_bd⟩ := hextra_q hmQ
    have hqC_eq : qCoeff = qBaseNoExtraOf box pPower true + c.extraHi := by simp [qCoeff, hmd2]
    have hqC_nn : 0 ≤ qCoeff := by rw [hqC_eq]; lia
    have hqC_bd : qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) +
        (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (qCoeff : ℝ) / (SCALE : ℝ) := by
      rw [hqC_eq, Int.cast_add, add_div]; linarith
    have hhp_nn := fun s m => headProfile_nonneg (fun r hr => (hblk_props.1 r hr).2) s true m
    have hprofP' := hprofP hmQ
    have hfdp := runFoldedDp18_sound (stepInv := c.stepInv) (headBins := hb) (zBin := c.zBin) (cap := cap)
      (bins18 := bins18) (headProf0 := headProfP0) (headProf1 := headProfP1) (profExp := -18) (trackDeg := true)
      (fun m => headProfileMass block false true m) (fun m => headProfileMass block true true m)
      (fun m => headProfileDeg block false true m) (fun m => headProfileDeg block true true m)
      ⟨fun m => (hhp_nn false m).1, fun m => (hhp_nn true m).1, fun m => (hhp_nn false m).2, fun m => (hhp_nn true m).2⟩
      hhb_le (fun i hi1 hi2 => hbins18 i (by lia) hi2)
      ⟨hprofP'.1, fun m hm => ⟨_, rfl, hprofP'.2.2.1 m hm⟩⟩
      ⟨hprofP'.2.1, fun m hm => ⟨_, rfl, hprofP'.2.2.2 m hm⟩⟩
    obtain ⟨hfc_ok, hfd_ok⟩ := hdp_m2 hmd2
    have hcnt_le : rosserWeightedCount (fun m => headProfileMass block false true m)
        (fun m => headProfileMass block true true m) false k tail ≤ fCountSci.val :=
      (SciHi18.memUpper_to_sciHi (hfdp.1 k hk_cap) hfc_ok).2
    have hdeg_le : rosserWeightedDeg (fun m => headProfileMass block false true m)
        (fun m => headProfileMass block true true m)
        (fun m => headProfileDeg block false true m) (fun m => headProfileDeg block true true m)
        false k tail ≤ fDegSci.val :=
      (SciHi18.memUpper_to_sciHi ((hfdp.2.2 rfl).1 k hk_cap) hfd_ok).2
    have hfilt_le := rosserWeighted_filter_le (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1)
      (fun m => (hhp_nn false m).2) (fun m => (hhp_nn true m).2) (fun r => decide (¬ r.1 ∣ N)) tail false k
    have hC0_nn : 0 ≤ (qCoeff : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hqC_nn) SCALE_real_pos.le
    have hsl_nn : 0 ≤ modeDegSlope c.mode c.stepInv := by rw [hmQ]; unfold modeDegSlope modeLogSlope; positivity
    have hfC_nn : 0 ≤ fCountSci.val := le_trans (rosserWeightedCount_nonneg (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1) _ _ _) hcnt_le
    have hfD_nn : 0 ≤ fDegSci.val := le_trans (rosserWeightedDeg_nonneg (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1) (fun m => (hhp_nn false m).2) (fun m => (hhp_nn true m).2) _ _ _) hdeg_le
    refine ⟨hqC_nn, ?_⟩
    simp only [show md ≠ 0 by lia, ↓reduceIte]
    apply hfinish (((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val + modeDegSlope c.mode c.stepInv * fDegSci.val)
      (by positivity)
    intro q hq
    have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
    have hlo_pos : 0 < binLo c.stepInv j := div_pos (by exact_mod_cast (show 0 < j - 1 by lia)) hsiR_pos
    have hbase : ∀ B c_t side k', ValidQ q B c_t k' →
        |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN| ≤
          (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd) * headProfileMass block side true k' +
          (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv / δProd) *
            (headProfileDeg block side true k' + (c_t : ℝ) * headProfileMass block side true k') := by
      intro B c_t side k' ⟨hBo, hBp, hBN, hBq, hBE, hBexp, hck⟩
      set B₀ := q ^ pPower * B
      have hB₀_pos : 0 < B₀ := mul_pos hqp.2.2.2.1 hBp
      have : NeZero B := ⟨hBp.ne'⟩
      have : NeZero B₀ := ⟨hB₀_pos.ne'⟩
      have hlogB_le : Real.log (B : ℝ) ≤ (c_t : ℝ) / (c.stepInv : ℝ) :=
        (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hBp)).mpr hBexp
      have hlogB₀_le : Real.log (B₀ : ℝ) ≤ ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (c_t : ℝ) / (c.stepInv : ℝ) := by
        rw [show (B₀ : ℝ) = ((q ^ pPower : ℕ) : ℝ) * (B : ℝ) by dsimp [B₀]; push_cast; rfl,
          Real.log_mul (Nat.cast_ne_zero.mpr hqp.2.2.2.1.ne') (Nat.cast_ne_zero.mpr hBp.ne')]
        linarith [hqp.2.2.2.2.2.2.2.2.1]
      have hB₀N_cop : Nat.Coprime N B₀ := hqp.2.2.2.2.1.mul_right hBN
      have hEN_props : ∀ p ∈ E_N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B₀ ∧ ¬ p ∣ N ∧ p ∣ foldK := by
        intro p hp
        have hpE := (Finset.mem_sdiff.mp hp).1
        have hpnd : ¬ p ∣ N := fun hd => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpE, hd⟩)
        rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨r, hr, rfl⟩
        have hrP := (hblk_props.1 r hr).1
        have hndvdB₀ : ¬ r.1 ∣ B₀ := fun hd =>
          (hrP.dvd_mul.mp hd).elim
            (hqp.2.2.2.2.2.2.2.2.2 r.1 hrP (hblock_leZ r hr)).2.2
            (hBE r.1 hp)
        exact ⟨hrP, (hblk_props.1 r hr).2, hndvdB₀, hpnd, hfoldK_eq ▸ Finset.dvd_prod_of_mem _ hp⟩
      have hsum_eq : rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN =
          ∑ c_s ∈ E_N.powerset, rosserDivisorCoeff side k' head c_s * (∏ p ∈ c_s, ((p : ℝ) - 1)) *
            progressionRemCoprime c.mode N foldK (B₀ * ∏ p ∈ c_s, p) := by
        have hmul : (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) =
            (fun d => progressionRemCoprime c.mode N foldK (B₀ * d)) := by funext d; simp [B₀, mul_assoc]
        rw [hmul, rosserDivisorSum_eq_sum_coeff headN hheadN_nodup (fun r hr =>
          (hblk_props.1 r (List.mem_reverse.mp (List.mem_filter.mp hr).1)).2), hheadN_E]
        refine Finset.sum_congr rfl fun c_s hc_s => ?_
        rw [rosserDivisorCoeff_filter_eq (fun p => decide (¬ p ∣ N)) head side k' c_s
          (fun p hp => decide_eq_true (hEN_props p (Finset.mem_powerset.mp hc_s hp)).2.2.2.1)]
      rw [hsum_eq]
      let F : Finset ℕ → ℝ := fun u =>
        Real.sqrt (N : ℝ) * (((qCoeff : ℝ) / (SCALE : ℝ)) + modeDegSlope c.mode c.stepInv * ((c_t : ℝ) + degU u))
      have hreg := abs_conductor_regroup_prim_le c.mode hB₀N_cop hEN_props (rosserDivisorCoeff side k' head) F ?_ ?_
      · have hsplitF : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * F u) E_N =
            (Real.sqrt (N : ℝ) * (((qCoeff : ℝ) / (SCALE : ℝ)) + modeDegSlope c.mode c.stepInv * (c_t : ℝ))) *
              fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N +
            (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv) *
              fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * degU u) E_N := by
          unfold fullConductorSum; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by dsimp only [F]; ring
        have hcon1 := folded_phi_star_deletion_contraction (rosserDivisorCoeff side k' head) (fun _ => 1)
          E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
        have hcon2 := folded_phi_star_deletion_contraction (rosserDivisorCoeff side k' head) degU
          E R (Finset.filter_subset _ E) hE3
          (fun u _ => List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; split_ifs <;> positivity)
          (fun p _ u _ => block_deg_mono_of_subset (Finset.subset_insert p u))
        simp only [mul_one] at hcon1
        have h1_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
              (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N ≤ headProfileMass block side true k' / δProd := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileMass, ite_true] using hcon1
        have h2_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * degU u) E_N ≤ headProfileDeg block side true k' / δProd := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileDeg, ite_true] using hcon2
        have hstep1 := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (by positivity : 0 ≤ (qCoeff : ℝ) / (SCALE : ℝ) + modeDegSlope c.mode c.stepInv * (c_t : ℝ)))
        have hstep2 := mul_le_mul_of_nonneg_left h2_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn)
        rw [hsplitF] at hreg
        calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans (add_le_add hstep1 hstep2)
          _ = _ := by ring
      · -- `u = ∅`: `quad_folded_block_char_avg_bound`!
        intro _
        have hB₀N : Real.log (B₀ : ℝ) ≤ Real.log (N : ℝ) := by
          have h1 : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (c_t : ℝ) / (c.stepInv : ℝ) ≤
              (c.ordCap : ℝ) / (c.stepInv : ℝ) := by
            rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hsiR_pos.le
            exact_mod_cast (show pPower * j + c_t ≤ c.ordCap by lia)
          exact hlogB₀_le.trans (h1.trans (hordCap_le.trans haN))
        have hfb := quad_folded_block_char_avg_bound hGRH (N := N) (K := foldK) (q := q) (pPower := pPower) (d := B)
          hqp.1 hqp.2.1 (by rcases hpPow with rfl | rfl <;> lia) hBq hfoldK_ne
          hlo_pos hqp.2.2.2.2.2.1 hqp.2.2.2.2.2.2.1 ha42 haN hNb hB₀N
        simp only [hfoldK_ex0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hfb
        have hdeg0 : degU ∅ = 0 := List.sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; simp
        have hmk : modeKernel c.mode = ordQuadKernel := by rw [hmQ]; rfl
        have hmv : modeVolumeX c.mode (N : ℝ) = (N : ℝ) / 6 := by rw [hmQ]; rfl
        have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
        rw [hmk, hmv, hcast6]
        refine hfb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
        rw [hdeg0, add_zero, hmQ]
        have hqp_eq : max 0 ((50 / 193 : ℝ) * ((pPower : ℝ) * binHi c.stepInv j) - 1 / 16 +
            (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * binLo c.stepInv j)) / (1 - Real.exp (-binLo c.stepInv j))) =
            qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) := rfl
        have hsl : (50 / 193 : ℝ) * Real.log (B : ℝ) ≤ modeDegSlope .quad c.stepInv * (c_t : ℝ) := by
          have heq : (50 / 193 : ℝ) * ((c_t : ℝ) / (c.stepInv : ℝ)) = modeDegSlope .quad c.stepInv * (c_t : ℝ) := by
            unfold modeDegSlope modeLogSlope; ring
          linarith
        rw [hqp_eq]; linarith [hqC_bd]
      · -- `u ≠ ∅`: `quad_primitive_char_error_bound`!
        intro u hu _ hcz χ hχ1
        have hdeg_le := hdeg_le_k' side k' u hcz
        have hdu_pos : 0 < B₀ * ∏ p ∈ u, p :=
          mul_pos hB₀_pos (Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props p (hu hp)).1))
        have : NeZero (B₀ * ∏ p ∈ u, p) := ⟨hdu_pos.ne'⟩
        have hlog_du : Real.log ((B₀ * ∏ p ∈ u, p : ℕ) : ℝ) ≤
            (pPower : ℝ) * binHi c.stepInv j + ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) := by
          rw [log_mul_prod_primes_eq hB₀_pos fun p hp => (hEN_props p (hu hp)).1]
          have hlu := sum_log_le_block_deg hsi hblk_props.2.1 (fun r hr => (hblk_props.1 r hr).2) hblock_cost
            (hu.trans Finset.sdiff_subset)
          have hpj_eq : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) = (pPower : ℝ) * binHi c.stepInv j := by
            unfold binHi; push_cast; ring
          rw [add_div]; linarith [hlogB₀_le, hlu, hpj_eq]
        have hduN : Real.log ((B₀ * ∏ p ∈ u, p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          have h1 : (pPower : ℝ) * binHi c.stepInv j + ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) ≤
              (c.ordCap : ℝ) / (c.stepInv : ℝ) := by
            have hpj_eq : (pPower : ℝ) * binHi c.stepInv j = ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) := by
              unfold binHi; push_cast; ring
            rw [hpj_eq, ← add_div]; refine div_le_div_of_nonneg_right ?_ hsiR_pos.le
            have : ((pPower * j : ℕ) : ℝ) + ((c_t : ℝ) + (k' : ℝ)) ≤ (c.ordCap : ℝ) := by
              exact_mod_cast (show pPower * j + (c_t + k') ≤ c.ordCap by lia)
            linarith
          exact hlog_du.trans (h1.trans (hordCap_le.trans haN))
        have hq_err := quad_primitive_char_error_bound hGRH (N := N) (K := foldK) (d := B₀ * ∏ p ∈ u, p)
          hfoldK_ne ha42 haN hNb hduN χ
        simp only [hχ1, ↓reduceIte, sub_zero, hfoldK_ex0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hq_err
        have hmk : modeKernel c.mode = ordQuadKernel := by rw [hmQ]; rfl
        rw [hmk]
        refine hq_err.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
        have hcond_le : Real.log (χ.conductor : ℝ) ≤
            (pPower : ℝ) * binHi c.stepInv j + ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) :=
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
            (by exact_mod_cast Nat.le_of_dvd hdu_pos χ.conductor_dvd_level)).trans hlog_du
        have h1me_pos : 0 < 1 - Real.exp (-binLo c.stepInv j) := by
          have : Real.exp (-binLo c.stepInv j) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        have hterm_nn : 0 ≤ (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * binLo c.stepInv j)) /
            (1 - Real.exp (-binLo c.stepInv j)) := by positivity
        have hlin_le_qprim : (50 / 193 : ℝ) * ((pPower : ℝ) * binHi c.stepInv j) - 1 / 16 ≤
            qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) := by
          unfold qPrimBaseReal; exact le_trans (by linarith) (le_max_right _ _)
        rw [hmQ]
        have hsl_eq : (50 / 193 : ℝ) * (((c_t : ℝ) + degU u) / (c.stepInv : ℝ)) =
            modeDegSlope .quad c.stepInv * ((c_t : ℝ) + degU u) := by
          unfold modeDegSlope modeLogSlope; ring
        linarith [hqC_bd, hcond_le, hlin_le_qprim, hsl_eq]
    have hprop := abs_rosserDivisorSum_append_le (ValidQ q)
      (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d))
      (fun m => headProfileMass block false true m) (fun m => headProfileMass block true true m)
      (fun m => headProfileDeg block false true m) (fun m => headProfileDeg block true true m)
      (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd)
      (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv / δProd)
      headN tailN (htail_step q hq) (fun B c_t side k' hv => by cases side <;> simpa using hbase B c_t _ k' hv)
      1 0 false k ⟨odd_one, one_pos, Nat.coprime_one_right N, Nat.coprime_one_right q, fun p hp h1 => by
        rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨r, hr, rfl⟩
        exact (hblk_props.1 r hr).1.ne_one (Nat.dvd_one.mp h1), by simp, by lia⟩
    simp only [one_mul, Nat.cast_zero, zero_mul, add_zero] at hprop
    rw [hfilt_split]
    have h1 := mul_le_mul_of_nonneg_left (hfilt_le.1.trans hcnt_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn) hδ_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (hfilt_le.2.trans hdeg_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn) hδ_pos.le)
    calc |rosserDivisorSum _ false k (tailN ++ headN)| ≤ _ := hprop.trans (add_le_add h1 h2)
      _ = _ := by ring
  · by_cases hmd1 : md = 1
    · -- **Mode 1 (`md = 1`, `.quad`, all-character average + `abs` deletion contraction)**
      have hmQ : c.mode = .quad := hmd1Q hmd1
      have hqv := hquadBox hmQ
      rw [hstep_eq] at hqv
      obtain ⟨hqb_nn, hqb_bd⟩ := qBaseNoExtraOf_mom_sound hpPow hqv
      obtain ⟨he_nn, he_bd⟩ := hextra_q hmQ
      have hqC_eq : qCoeff = qBaseNoExtraOf box pPower false + c.extraHi := by simp [qCoeff, hmd1]
      have hqC_nn : 0 ≤ qCoeff := by rw [hqC_eq]; lia
      have hqC_bd : betaZeroBoundReal ((pPower : ℝ) * binHi c.stepInv j) ((pPower : ℝ) * binLo c.stepInv j) +
          (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (qCoeff : ℝ) / (SCALE : ℝ) := by
        rw [hqC_eq, Int.cast_add, add_div]; linarith
      have hhp_nn := fun s m => headProfile_nonneg (fun r hr => (hblk_props.1 r hr).2) s false m
      have hfdp := runFoldedDp18_sound (stepInv := c.stepInv) (headBins := hb) (zBin := c.zBin) (cap := cap)
        (bins18 := bins18) (headProf0 := headProf00) (headProf1 := headProf01) (profExp := -18)
        (trackDeg := (c.mode == .quad))
        (fun m => headProfileMass block false false m) (fun m => headProfileMass block true false m)
        (fun m => headProfileDeg block false false m) (fun m => headProfileDeg block true false m)
        ⟨fun m => (hhp_nn false m).1, fun m => (hhp_nn true m).1, fun m => (hhp_nn false m).2, fun m => (hhp_nn true m).2⟩
        hhb_le (fun i hi1 hi2 => hbins18 i (by lia) hi2)
        ⟨hprof0.1, fun m hm => ⟨_, rfl, hprof0.2.2.1 m hm⟩⟩
        ⟨hprof0.2.1, fun m hm => ⟨_, rfl, hprof0.2.2.2 m hm⟩⟩
      obtain ⟨hfc_ok, hfd_ok⟩ := hdp_m1 hmd1
      have hcnt_le : rosserWeightedCount (fun m => headProfileMass block false false m)
          (fun m => headProfileMass block true false m) false k tail ≤ fCountSci.val :=
        (SciHi18.memUpper_to_sciHi (hfdp.1 k hk_cap) hfc_ok).2
      have hdeg_le : rosserWeightedDeg (fun m => headProfileMass block false false m)
          (fun m => headProfileMass block true false m)
          (fun m => headProfileDeg block false false m) (fun m => headProfileDeg block true false m)
          false k tail ≤ fDegSci.val :=
        (SciHi18.memUpper_to_sciHi ((hfdp.2.2 (by simp [hmQ])).1 k hk_cap) hfd_ok).2
      have hfilt_le := rosserWeighted_filter_le (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1)
        (fun m => (hhp_nn false m).2) (fun m => (hhp_nn true m).2) (fun r => decide (¬ r.1 ∣ N)) tail false k
      have hC0_nn : 0 ≤ (qCoeff : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hqC_nn) SCALE_real_pos.le
      have hsl_nn : 0 ≤ modeDegSlope c.mode c.stepInv := by rw [hmQ]; unfold modeDegSlope modeLogSlope; positivity
      have hfC_nn : 0 ≤ fCountSci.val := le_trans (rosserWeightedCount_nonneg (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1) _ _ _) hcnt_le
      have hfD_nn : 0 ≤ fDegSci.val := le_trans (rosserWeightedDeg_nonneg (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1) (fun m => (hhp_nn false m).2) (fun m => (hhp_nn true m).2) _ _ _) hdeg_le
      refine ⟨hqC_nn, ?_⟩
      simp only [show md ≠ 0 by lia, ↓reduceIte]
      apply hfinish (((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val + modeDegSlope c.mode c.stepInv * fDegSci.val)
        (by positivity)
      intro q hq
      have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
      have hbase : ∀ B c_t side k', ValidQ q B c_t k' →
          |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN| ≤
            (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd) * headProfileMass block side false k' +
            (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv / δProd) *
              (headProfileDeg block side false k' + (c_t : ℝ) * headProfileMass block side false k') := by
        intro B c_t side k' ⟨hBo, hBp, hBN, _, hBE, hBexp, hck⟩
        set B₀ := q ^ pPower * B
        have hB₀_pos : 0 < B₀ := mul_pos hqp.2.2.2.1 hBp
        have hB₀_odd : Odd B₀ := hqp.2.2.1.mul hBo
        have : NeZero B₀ := ⟨hB₀_pos.ne'⟩
        have hlogB_le : Real.log (B : ℝ) ≤ (c_t : ℝ) / (c.stepInv : ℝ) :=
          (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hBp)).mpr hBexp
        have hlogB₀_le : Real.log (B₀ : ℝ) ≤ ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (c_t : ℝ) / (c.stepInv : ℝ) := by
          rw [show (B₀ : ℝ) = ((q ^ pPower : ℕ) : ℝ) * (B : ℝ) by dsimp [B₀]; push_cast; rfl,
            Real.log_mul (Nat.cast_ne_zero.mpr hqp.2.2.2.1.ne') (Nat.cast_ne_zero.mpr hBp.ne')]
          linarith [hqp.2.2.2.2.2.2.2.2.1]
        have hB₀N_cop : Nat.Coprime N B₀ := hqp.2.2.2.2.1.mul_right hBN
        have hEN_props : ∀ p ∈ E_N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B₀ ∧ ¬ p ∣ N ∧ p ∣ foldK := by
          intro p hp
          have hpE := (Finset.mem_sdiff.mp hp).1
          have hpnd : ¬ p ∣ N := fun hd => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpE, hd⟩)
          rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨r, hr, rfl⟩
          have hrP := (hblk_props.1 r hr).1
          have hndvdB₀ : ¬ r.1 ∣ B₀ := fun hd =>
            (hrP.dvd_mul.mp hd).elim
              (hqp.2.2.2.2.2.2.2.2.2 r.1 hrP (hblock_leZ r hr)).2.2
              (hBE r.1 hp)
          exact ⟨hrP, (hblk_props.1 r hr).2, hndvdB₀, hpnd, hfoldK_eq ▸ Finset.dvd_prod_of_mem _ hp⟩
        have hsum_eq : rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN =
            ∑ c_s ∈ E_N.powerset, rosserDivisorCoeff side k' head c_s * (∏ p ∈ c_s, ((p : ℝ) - 1)) *
              progressionRemCoprime c.mode N foldK (B₀ * ∏ p ∈ c_s, p) := by
          have hmul : (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) =
              (fun d => progressionRemCoprime c.mode N foldK (B₀ * d)) := by funext d; simp [B₀, mul_assoc]
          rw [hmul, rosserDivisorSum_eq_sum_coeff headN hheadN_nodup (fun r hr =>
            (hblk_props.1 r (List.mem_reverse.mp (List.mem_filter.mp hr).1)).2), hheadN_E]
          refine Finset.sum_congr rfl fun c_s hc_s => ?_
          rw [rosserDivisorCoeff_filter_eq (fun p => decide (¬ p ∣ N)) head side k' c_s
            (fun p hp => decide_eq_true (hEN_props p (Finset.mem_powerset.mp hc_s hp)).2.2.2.1)]
        rw [hsum_eq]
        let F : Finset ℕ → ℝ := fun u =>
          Real.sqrt (N : ℝ) * (((qCoeff : ℝ) / (SCALE : ℝ)) + modeDegSlope c.mode c.stepInv * ((c_t : ℝ) + degU u))
        have hreg := abs_conductor_regroup_avg_le c.mode hB₀N_cop hEN_props (rosserDivisorCoeff side k' head) F ?_
        · have hsplitF : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * F u) E_N =
              (Real.sqrt (N : ℝ) * (((qCoeff : ℝ) / (SCALE : ℝ)) + modeDegSlope c.mode c.stepInv * (c_t : ℝ))) *
                fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                  (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N +
              (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv) *
                fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                  (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * degU u) E_N := by
            unfold fullConductorSum; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by dsimp only [F]; ring
          have hcon1 := folded_abs_deletion_contraction (rosserDivisorCoeff side k' head) (fun _ => 1)
            E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
          have hcon2 := folded_abs_deletion_contraction (rosserDivisorCoeff side k' head) degU
            E R (Finset.filter_subset _ E) hE3
            (fun u _ => List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; split_ifs <;> positivity)
            (fun p _ u _ => block_deg_mono_of_subset (Finset.subset_insert p u))
          simp only [mul_one] at hcon1
          have h1_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N ≤ headProfileMass block side false k' / δProd := by
            rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileMass, Bool.false_eq_true, ↓reduceIte] using hcon1
          have h2_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * degU u) E_N ≤ headProfileDeg block side false k' / δProd := by
            rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileDeg, Bool.false_eq_true, ↓reduceIte] using hcon2
          have hstep1 := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (by positivity : 0 ≤ (qCoeff : ℝ) / (SCALE : ℝ) + modeDegSlope c.mode c.stepInv * (c_t : ℝ)))
          have hstep2 := mul_le_mul_of_nonneg_left h2_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn)
          rw [hsplitF] at hreg
          calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans (add_le_add hstep1 hstep2)
            _ = _ := by ring
        · intro u hu hcz
          have hdeg_le := hdeg_le_k' side k' u hcz
          set M := B₀ * ∏ p ∈ u, p
          have hprod_pos : 0 < ∏ p ∈ u, p :=
            Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props p (hu hp)).1)
          have hM_pos : 0 < M := mul_pos hB₀_pos hprod_pos
          have hM_odd : Odd M := hB₀_odd.mul (prod_primes_odd fun p hp =>
            ⟨(hEN_props p (hu hp)).1, (hEN_props p (hu hp)).2.1⟩)
          have : NeZero M := ⟨hM_pos.ne'⟩
          have hlog_M_hi : Real.log (M : ℝ) ≤
              (pPower : ℝ) * binHi c.stepInv j + ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) := by
            rw [log_mul_prod_primes_eq hB₀_pos fun p hp => (hEN_props p (hu hp)).1]
            have hlu := sum_log_le_block_deg hsi hblk_props.2.1 (fun r hr => (hblk_props.1 r hr).2) hblock_cost
              (hu.trans Finset.sdiff_subset)
            have hpj_eq : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) = (pPower : ℝ) * binHi c.stepInv j := by
              unfold binHi; push_cast; ring
            rw [add_div]; linarith [hlogB₀_le, hlu, hpj_eq]
          have hlog_M_lo : (pPower : ℝ) * binLo c.stepInv j ≤ Real.log (M : ℝ) := by
            have hleM : q ^ pPower ≤ M := by
              have h1 : 1 ≤ B * ∏ p ∈ u, p := mul_pos hBp hprod_pos
              calc q ^ pPower = q ^ pPower * 1 := (mul_one _).symm
                _ ≤ q ^ pPower * (B * ∏ p ∈ u, p) := Nat.mul_le_mul_left _ h1
                _ = M := by dsimp [M, B₀]; ring
            exact hqp.2.2.2.2.2.2.2.1.le.trans (Real.log_le_log (Nat.cast_pos.mpr hqp.2.2.2.1) (by exact_mod_cast hleM))
          have hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
            have h1 : (pPower : ℝ) * binHi c.stepInv j + ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) ≤
                (c.ordCap : ℝ) / (c.stepInv : ℝ) := by
              have hpj_eq : (pPower : ℝ) * binHi c.stepInv j = ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) := by
                unfold binHi; push_cast; ring
              rw [hpj_eq, ← add_div]; refine div_le_div_of_nonneg_right ?_ hsiR_pos.le
              have : ((pPower * j : ℕ) : ℝ) + ((c_t : ℝ) + (k' : ℝ)) ≤ (c.ordCap : ℝ) := by
                exact_mod_cast (show pPower * j + (c_t + k') ≤ c.ordCap by lia)
              linarith
            exact hlog_M_hi.trans (h1.trans (hordCap_le.trans haN))
          have havg := quad_character_avg_error_bound hGRH (N := N) (K := foldK) (M := M)
            hM_odd hfoldK_ne ha42 haN hNb hMN
          simp only [hfoldK_ex0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at havg
          have hmk : modeKernel c.mode = ordQuadKernel := by rw [hmQ]; rfl
          have hmv : modeVolumeX c.mode (N : ℝ) = (N : ℝ) / 6 := by rw [hmQ]; rfl
          have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
          rw [hmk, hmv, hcast6]
          refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
          have hdeg_nn : 0 ≤ degU u :=
            List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; split_ifs <;> positivity
          have hδ_nn : 0 ≤ ((c_t : ℝ) + degU u) / (c.stepInv : ℝ) := by positivity
          have hbz := betaZeroBoundReal_add_le hlog_M_lo hlog_M_hi hδ_nn
          have hbz_eq : max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
              (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) =
              betaZeroBoundReal (Real.log (M : ℝ)) (Real.log (M : ℝ)) := rfl
          rw [hbz_eq, hmQ]
          have hsl_eq : (50 / 193 : ℝ) * (((c_t : ℝ) + degU u) / (c.stepInv : ℝ)) =
              modeDegSlope .quad c.stepInv * ((c_t : ℝ) + degU u) := by
            unfold modeDegSlope modeLogSlope; ring
          linarith [hbz, hqC_bd, hsl_eq]
      have hprop := abs_rosserDivisorSum_append_le (ValidQ q)
        (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d))
        (fun m => headProfileMass block false false m) (fun m => headProfileMass block true false m)
        (fun m => headProfileDeg block false false m) (fun m => headProfileDeg block true false m)
        (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd)
        (Real.sqrt (N : ℝ) * modeDegSlope c.mode c.stepInv / δProd)
        headN tailN (htail_step q hq) (fun B c_t side k' hv => by cases side <;> simpa using hbase B c_t _ k' hv)
        1 0 false k ⟨odd_one, one_pos, Nat.coprime_one_right N, Nat.coprime_one_right q, fun p hp h1 => by
          rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨r, hr, rfl⟩
          exact (hblk_props.1 r hr).1.ne_one (Nat.dvd_one.mp h1), by simp, by lia⟩
      simp only [one_mul, Nat.cast_zero, zero_mul, add_zero] at hprop
      rw [hfilt_split]
      have h1 := mul_le_mul_of_nonneg_left (hfilt_le.1.trans hcnt_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn) hδ_pos.le)
      have h2 := mul_le_mul_of_nonneg_left (hfilt_le.2.trans hdeg_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn) hδ_pos.le)
      calc |rosserDivisorSum _ false k (tailN ++ headN)| ≤ _ := hprop.trans (add_le_add h1 h2)
        _ = _ := by ring
    · -- **Mode 0 (`md = 0`, `.quad` OR `.linear`, constant coefficient `ordCoeffAt grid c (pPower * j + k)`)**
      have hmd0 : md = 0 := by lia
      have hqC_eq : qCoeff = ordCoeffAt grid c (pPower * j + k) := by simp [qCoeff, hmd0]
      have hqC_nn : 0 ≤ qCoeff := by
        rw [hqC_eq]
        cases hm : c.mode with
        | quad =>
          have hb0 := (checkBetaZeroTabRange_sound (hbetaTab hm) (pPower * j + k) (hkj_le.trans (le_max_right _ _))).1
          have he0 := (hextra_q hm).1
          unfold ordCoeffAt; rw [hm]; lia
        | linear =>
          have hlin_bd := linearOrdCoeff_le_linearOrdCoeffHi (bNum := c.bNum) (bDen := c.bDen)
            (k := pPower * j + k) hbDen hsi
          have h0 : (0 : ℝ) ≤ max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j + k : ℕ) : ℝ) / (c.stepInv : ℝ))) +
              ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by
            have h1 : (0 : ℝ) ≤ (3127 / 500 : ℝ) := by norm_num
            have h2 : (0 : ℝ) ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by positivity
            linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j + k : ℕ) : ℝ) / (c.stepInv : ℝ)))]
          have hpos : (0 : ℝ) ≤ (linearOrdCoeffHi c.bNum c.bDen (pPower * j + k) c.stepInv : ℝ) / (SCALE : ℝ) :=
            h0.trans hlin_bd
          have hmul := (div_nonneg_iff.mp hpos).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
          unfold ordCoeffAt; rw [hm]; exact_mod_cast hmul.1
      have hhp_nn := fun s m => headProfile_nonneg (fun r hr => (hblk_props.1 r hr).2) s false m
      have hfdp := runFoldedDp18_sound (stepInv := c.stepInv) (headBins := hb) (zBin := c.zBin) (cap := cap)
        (bins18 := bins18) (headProf0 := headProf00) (headProf1 := headProf01) (profExp := -18)
        (trackDeg := (c.mode == .quad))
        (fun m => headProfileMass block false false m) (fun m => headProfileMass block true false m)
        (fun m => headProfileDeg block false false m) (fun m => headProfileDeg block true false m)
        ⟨fun m => (hhp_nn false m).1, fun m => (hhp_nn true m).1, fun m => (hhp_nn false m).2, fun m => (hhp_nn true m).2⟩
        hhb_le (fun i hi1 hi2 => hbins18 i (by lia) hi2)
        ⟨hprof0.1, fun m hm => ⟨_, rfl, hprof0.2.2.1 m hm⟩⟩
        ⟨hprof0.2.1, fun m hm => ⟨_, rfl, hprof0.2.2.2 m hm⟩⟩
      have hcnt_le : rosserWeightedCount (fun m => headProfileMass block false false m)
          (fun m => headProfileMass block true false m) false k tail ≤ fCountSci.val :=
        (SciHi18.memUpper_to_sciHi (hfdp.1 k hk_cap) (hdp_m0 hmd0)).2
      have hfilt_le := rosserWeighted_filter_le (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1)
        (fun m => (hhp_nn false m).2) (fun m => (hhp_nn true m).2) (fun r => decide (¬ r.1 ∣ N)) tail false k
      have hC0_nn : 0 ≤ (qCoeff : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hqC_nn) SCALE_real_pos.le
      have hfC_nn : 0 ≤ fCountSci.val := le_trans (rosserWeightedCount_nonneg (fun m => (hhp_nn false m).1) (fun m => (hhp_nn true m).1) _ _ _) hcnt_le
      refine ⟨hqC_nn, ?_⟩
      simp only [hmd0, ↓reduceIte]
      apply hfinish (((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val) (mul_nonneg hC0_nn hfC_nn)
      intro q hq
      have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
      have hbase : ∀ B c_t side k', ValidQ q B c_t k' →
          |rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN| ≤
            (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd) * headProfileMass block side false k' +
            0 * (headProfileDeg block side false k' + (c_t : ℝ) * headProfileMass block side false k') := by
        intro B c_t side k' ⟨hBo, hBp, hBN, _, hBE, hBexp, hck⟩
        simp only [zero_mul, add_zero]
        set B₀ := q ^ pPower * B
        have hB₀_pos : 0 < B₀ := mul_pos hqp.2.2.2.1 hBp
        have hB₀_odd : Odd B₀ := hqp.2.2.1.mul hBo
        have : NeZero B₀ := ⟨hB₀_pos.ne'⟩
        have hlogB_le : Real.log (B : ℝ) ≤ (c_t : ℝ) / (c.stepInv : ℝ) :=
          (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hBp)).mpr hBexp
        have hlogB₀_le : Real.log (B₀ : ℝ) ≤ ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (c_t : ℝ) / (c.stepInv : ℝ) := by
          rw [show (B₀ : ℝ) = ((q ^ pPower : ℕ) : ℝ) * (B : ℝ) by dsimp [B₀]; push_cast; rfl,
            Real.log_mul (Nat.cast_ne_zero.mpr hqp.2.2.2.1.ne') (Nat.cast_ne_zero.mpr hBp.ne')]
          linarith [hqp.2.2.2.2.2.2.2.2.1]
        have hB₀N_cop : Nat.Coprime N B₀ := hqp.2.2.2.2.1.mul_right hBN
        have hEN_props : ∀ p ∈ E_N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ B₀ ∧ ¬ p ∣ N ∧ p ∣ foldK := by
          intro p hp
          have hpE := (Finset.mem_sdiff.mp hp).1
          have hpnd : ¬ p ∣ N := fun hd => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpE, hd⟩)
          rcases List.mem_map.mp (List.mem_toFinset.mp hpE) with ⟨r, hr, rfl⟩
          have hrP := (hblk_props.1 r hr).1
          have hndvdB₀ : ¬ r.1 ∣ B₀ := fun hd =>
            (hrP.dvd_mul.mp hd).elim
              (hqp.2.2.2.2.2.2.2.2.2 r.1 hrP (hblock_leZ r hr)).2.2
              (hBE r.1 hp)
          exact ⟨hrP, (hblk_props.1 r hr).2, hndvdB₀, hpnd, hfoldK_eq ▸ Finset.dvd_prod_of_mem _ hp⟩
        have hsum_eq : rosserDivisorSum (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) side k' headN =
            ∑ c_s ∈ E_N.powerset, rosserDivisorCoeff side k' head c_s * (∏ p ∈ c_s, ((p : ℝ) - 1)) *
              progressionRemCoprime c.mode N foldK (B₀ * ∏ p ∈ c_s, p) := by
          have hmul : (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * (B * d))) =
              (fun d => progressionRemCoprime c.mode N foldK (B₀ * d)) := by funext d; simp [B₀, mul_assoc]
          rw [hmul, rosserDivisorSum_eq_sum_coeff headN hheadN_nodup (fun r hr =>
            (hblk_props.1 r (List.mem_reverse.mp (List.mem_filter.mp hr).1)).2), hheadN_E]
          refine Finset.sum_congr rfl fun c_s hc_s => ?_
          rw [rosserDivisorCoeff_filter_eq (fun p => decide (¬ p ∣ N)) head side k' c_s
            (fun p hp => decide_eq_true (hEN_props p (Finset.mem_powerset.mp hc_s hp)).2.2.2.1)]
        rw [hsum_eq]
        let F : Finset ℕ → ℝ := fun _ => Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ))
        have hreg := abs_conductor_regroup_avg_le c.mode hB₀N_cop hEN_props (rosserDivisorCoeff side k' head) F ?_
        · rw [fullConductorSum_const_mul] at hreg
          have hcon1 := folded_abs_deletion_contraction (rosserDivisorCoeff side k' head) (fun _ => 1)
            E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
          simp only [mul_one] at hcon1
          have h1_div : fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k' head) E_N)
                (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N ≤ headProfileMass block side false k' / δProd := by
            rw [le_div_iff₀ hδ_pos, mul_comm]; simpa only [headProfileMass, Bool.false_eq_true, ↓reduceIte] using hcon1
          have hstep := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn)
          calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans hstep
            _ = _ := by ring
        · intro u hu hcz
          have hdeg_le := hdeg_le_k' side k' u hcz
          set M := B₀ * ∏ p ∈ u, p
          have hprod_pos : 0 < ∏ p ∈ u, p :=
            Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props p (hu hp)).1)
          have hM_pos : 0 < M := mul_pos hB₀_pos hprod_pos
          have hM_odd : Odd M := hB₀_odd.mul (prod_primes_odd fun p hp =>
            ⟨(hEN_props p (hu hp)).1, (hEN_props p (hu hp)).2.1⟩)
          have : NeZero M := ⟨hM_pos.ne'⟩
          have hlog_M_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
          have hlog_M_le : Real.log (M : ℝ) ≤ ((pPower * j + k : ℕ) : ℝ) / (c.stepInv : ℝ) := by
            rw [log_mul_prod_primes_eq hB₀_pos fun p hp => (hEN_props p (hu hp)).1]
            have hlu := sum_log_le_block_deg hsi hblk_props.2.1 (fun r hr => (hblk_props.1 r hr).2) hblock_cost
              (hu.trans Finset.sdiff_subset)
            have h1 : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (c_t : ℝ) / (c.stepInv : ℝ) +
                degU u / (c.stepInv : ℝ) ≤ ((pPower * j + k : ℕ) : ℝ) / (c.stepInv : ℝ) := by
              rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hsiR_pos.le
              have : ((pPower * j : ℕ) : ℝ) + ((c_t : ℝ) + (k' : ℝ)) ≤ ((pPower * j + k : ℕ) : ℝ) := by
                exact_mod_cast (show pPower * j + (c_t + k') ≤ pPower * j + k by lia)
              linarith
            linarith [hlogB₀_le, hlu, h1]
          have hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
            hlog_M_le.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hkj_le) hsiR_pos.le).trans (hordCap_le.trans haN))
          cases hm : c.mode with
          | quad =>
            have havg := quad_character_avg_error_bound hGRH (N := N) (K := foldK) (M := M)
              hM_odd hfoldK_ne ha42 haN hNb hMN
            simp only [hfoldK_ex0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at havg
            have hb0 := (checkBetaZeroTabRange_sound (hbetaTab hm) (pPower * j + k) (hkj_le.trans (le_max_right _ _))).2
            rw [hstep_eq] at hb0
            have he_bd := (hextra_q hm).2
            have hmono := betaZeroBoundReal_mono hlog_M_nn hlog_M_le
            have hmk : modeKernel .quad = ordQuadKernel := rfl
            have hmv : modeVolumeX .quad (N : ℝ) = (N : ℝ) / 6 := rfl
            have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
            rw [hmk, hmv, hcast6]
            refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
            have hbz_eq : max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
                (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) =
                betaZeroBoundReal (Real.log (M : ℝ)) (Real.log (M : ℝ)) := rfl
            rw [hbz_eq, hqC_eq]; unfold ordCoeffAt; rw [hm, Int.cast_add, add_div]
            linarith [hmono.trans hb0, he_bd]
          | linear =>
            have havg := linear_character_avg_error_bound hGRH (N := N) (K := foldK) (M := M)
              hM_odd hfoldK_ne (ha42.trans haN) hMN
            simp only [hfoldK_ex0, Nat.cast_zero, mul_zero, add_zero] at havg
            have hlin := linearOrdCoeff_le_linearOrdCoeffHi (bNum := c.bNum) (bDen := c.bDen)
              (k := pPower * j + k) hbDen hsi
            have hmk : modeKernel .linear = cesaroKernel := rfl
            have hmv : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := rfl
            have hcast2 : (((N : ℝ) / 2 : ℝ) : ℂ) = ((N : ℝ) / 2 : ℂ) := by push_cast; rfl
            rw [hmk, hmv, hcast2]
            refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
            rw [hqC_eq]; unfold ordCoeffAt; rw [hm]
            have hm1 : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) ≤
                max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j + k : ℕ) : ℝ) / (c.stepInv : ℝ))) :=
              max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
            linarith [hlin]
      have hprop := abs_rosserDivisorSum_append_le (ValidQ q)
        (fun d => progressionRemCoprime c.mode N foldK (q ^ pPower * d))
        (fun m => headProfileMass block false false m) (fun m => headProfileMass block true false m)
        (fun m => headProfileDeg block false false m) (fun m => headProfileDeg block true false m)
        (Real.sqrt (N : ℝ) * ((qCoeff : ℝ) / (SCALE : ℝ)) / δProd) 0
        headN tailN (htail_step q hq) (fun B c_t side k' hv => by cases side <;> simpa using hbase B c_t _ k' hv)
        1 0 false k ⟨odd_one, one_pos, Nat.coprime_one_right N, Nat.coprime_one_right q, fun p hp h1 => by
          rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1) with ⟨r, hr, rfl⟩
          exact (hblk_props.1 r hr).1.ne_one (Nat.dvd_one.mp h1), by simp, by lia⟩
      simp only [one_mul, zero_mul, add_zero] at hprop
      rw [hfilt_split]
      have h1 := mul_le_mul_of_nonneg_left (hfilt_le.1.trans hcnt_le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn) hδ_pos.le)
      calc |rosserDivisorSum _ false k (tailN ++ headN)| ≤ _ := hprop.trans h1
        _ = _ := by ring

set_option maxHeartbeats 2400000 in
/-- Sub-builder 3 (`hPrunedUpper`): proves all 3 modes (`md = 0, 1, 2`) of the pruned stopping-tree
    upper-bound remainder on active bins `j ≥ zBin + 1`, `pPower ∈ {1, 2}`! -/
private theorem build_prog_prunedUpper
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N j rowIdx treeIdx md pPower : ℕ}
    {box : PrimeBinData} {tm : TreeMetaEntry} {totNoExtraHi : ℤ}
    (heven : Even N) (hstep_eq : grid.stepInv = c.stepInv) (hsi : 0 < c.stepInv)
    (hbDen : 0 < c.bDen) (hZ1 : 1 ≤ c.zBin)
    (hj : c.zBin + 1 ≤ j) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetRow : dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi))
    (huse : CellUsesRow c pPower j rowIdx)
    (hgetTm : grids.treeMetaTab.get treeIdx = some tm)
    (hmd_le : md ≤ 2) (hmd2Q : md = 2 → c.mode = .quad)
    (hnp_eq : tm.numPrimes = (allPrimesOfBins c.stepInv c.zBin).length)
    (hbins18 : ∀ i, 1 ≤ i → i ≤ c.zBin → PrimeBin18Valid c.stepInv i (bins18 i))
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hv18_pos : 0 < computeVolLo18 bins18 c.zBin)
    (hextra_q : c.mode = .quad → 0 ≤ c.extraHi ∧
      (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (c.extraHi : ℝ) / (SCALE : ℝ))
    (hquadBox : c.mode = .quad → PrimeBinQuadValid grid.stepInv j box)
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm', grids.treeMetaTab.get idx = some tm' → idx < treeEntries.length)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true)
    (htreeCap : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) +
      ((computeTreeMoments18 (treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2 : ℝ) / (OrdS18 : ℝ) ≤
      (c.aNum : ℝ) / (c.aDen : ℝ)) :
    let T := (treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree
    let ps := fun i => oddPrimes52.getD i 3
    let volReal : ℝ := (computeVolLo18 bins18 c.zBin : ℝ) / (OrdS18 : ℝ)
    let exCh : ℕ := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
    let baseCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then
        match c.mode with
        | .quad => qBaseNoExtraOf box pPower false + c.extraHi
        | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv
      else totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
    let chReal : ℝ :=
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * ((tm.wCap * exCh : ℕ) : ℝ)
    0 ≤ baseCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then
        progressionRemCoprime c.mode N (treeCoprimeMod ps tm.numPrimes N) (q ^ pPower * d) else 0) T|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 2 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val +
               modeLogSlope c.mode * tm.logPrim.val)
           else if md = 1 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val +
               modeLogSlope c.mode * tm.logAbs.val)
           else
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val)))) := by
  intro T ps volReal exCh baseCoeff chReal
  have hN_pos : 0 < N := nat_pos_of_log_ge_42 (ha42.trans haN)
  have hsiR_pos : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hbDenR_pos : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hvol_pos : 0 < volReal := div_pos (by exact_mod_cast hv18_pos) S18_real_pos
  have hVN_pos : 0 < sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) := sieveVolume_pos_of_even heven _
  have hlt := htreeBound treeIdx tm hgetTm
  obtain ⟨tm', hget', hchk⟩ := checkTreeMetaTab_get htreeTab hlt
  rw [hgetTm] at hget'; injection hget' with htm_eq; subst htm_eq
  have he := checkTreeMetaEntry_sound hchk
  have hgetD : treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩ = treeEntries[treeIdx] :=
    List.getD_eq_getElem _ _ hlt
  have hT_eq : T = treeEntries[treeIdx].tree := by dsimp [T]; rw [hgetD]
  have hm52 : tm.numPrimes ≤ 52 := he.2.2.1
  have hw1 : 1 ≤ tm.wCap := he.2.2.2.1
  have hwf : OddStoppingTree.WellFormed tm.numPrimes T := hT_eq ▸ he.2.2.2.2.1
  have habsM := hT_eq ▸ he.2.2.2.2.2.2.2.1
  have hlogA := hT_eq ▸ he.2.2.2.2.2.2.2.2.1
  have hprimM := hT_eq ▸ he.2.2.2.2.2.2.2.2.2.1
  have hlogP := hT_eq ▸ he.2.2.2.2.2.2.2.2.2.2.1
  have hmaxL : ∀ sc ∈ treeNodesEven ∅ T,
      ∑ i ∈ sc.2, Real.log (ps i : ℝ) ≤ ((computeTreeMoments18 T).2.2.2.2 : ℝ) / (OrdS18 : ℝ) :=
    hT_eq ▸ he.2.2.2.2.2.2.2.2.2.2.2
  have hpig := allPrimesOfBins_eq_oddPrimes52 hsi (hnp_eq ▸ hm52)
  set E : Finset ℕ := (Finset.range tm.numPrimes).image ps
  set R : Finset ℕ := E.filter (fun p => p ∣ N)
  set E_N : Finset ℕ := E \ R
  set K : ℕ := treeCoprimeMod ps tm.numPrimes N
  have hps_pr3 : ∀ i < tm.numPrimes, (ps i).Prime ∧ 3 ≤ ps i :=
    fun i hi => oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le hi hm52)
  have hps_leZ : ∀ i < tm.numPrimes, (ps i : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) :=
    fun i hi => hpig.1 i (hnp_eq ▸ hi)
  have hps_inj : ∀ i ∈ Finset.range tm.numPrimes, ∀ i' ∈ Finset.range tm.numPrimes, ps i = ps i' → i = i' := by
    intro i hi i' hi' heq
    by_contra hne
    exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp hi) hm52)
      (lt_of_lt_of_le (Finset.mem_range.mp hi') hm52) hne heq
  have hE3 : ∀ p ∈ E, 3 ≤ p := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact (hps_pr3 i (Finset.mem_range.mp hi)).2
  have hK_ne : K ≠ 0 := treeCoprimeMod_ne_zero ps tm.numPrimes N hps_pr3
  have hK_card : K.primeFactors.card ≤ tm.numPrimes := treeCoprimeMod_primeFactors_card_le ps tm.numPrimes N hps_pr3
  have hEx_le : (K.primeFactors.card - 16 : ℕ) ≤ tm.wCap * exCh := by
    have h1 : K.primeFactors.card - 16 ≤ exCh := by dsimp [exCh]; split_ifs <;> lia
    calc K.primeFactors.card - 16 ≤ exCh := h1
      _ = 1 * exCh := (one_mul _).symm
      _ ≤ tm.wCap * exCh := Nat.mul_le_mul_right exCh hw1
  have hch_nn : 0 ≤ chReal := by
    dsimp [chReal]; have := modeWeightMax_pos c.mode; positivity
  have hquad_ch : c.mode = .quad →
      (1 / 4 : ℝ) * ((c.bNum : ℝ) / (c.bDen : ℝ)) * ((K.primeFactors.card - 16 : ℕ) : ℝ) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ chReal := by
    intro hmQ
    dsimp [chReal]; rw [hmQ]; simp only [modeWeightMax]
    have hcast : ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤ ((tm.wCap * exCh : ℕ) : ℝ) := by exact_mod_cast hEx_le
    have hcoef_nn : 0 ≤ (1 / 4 : ℝ) * ((c.bNum : ℝ) / (c.bDen : ℝ)) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) := by
      positivity
    linarith [mul_le_mul_of_nonneg_left hcast hcoef_nn]
  have hlin_ch : c.mode = .linear →
      Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) * chReal := by
    intro hmL
    dsimp [chReal]; rw [hmL]; simp only [modeWeightMax, one_mul]
    have h1 : Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        ((c.bNum : ℝ) / (c.bDen : ℝ)) * ((tm.wCap * exCh : ℕ) : ℝ) :=
      mul_le_mul hNb (by exact_mod_cast hEx_le) (Nat.cast_nonneg _) (by positivity)
    have hsq1 := sqrt_mul_exp_neg_half_ge_one_audit hN_pos haN
    have h2 : ((c.bNum : ℝ) / (c.bDen : ℝ)) * ((tm.wCap * exCh : ℕ) : ℝ) ≤
        (Real.sqrt (N : ℝ) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          (((c.bNum : ℝ) / (c.bDen : ℝ)) * ((tm.wCap * exCh : ℕ) : ℝ)) := by
      have hnn : 0 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) * ((tm.wCap * exCh : ℕ) : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hsq1 hnn]
    linarith
  set δProd : ℝ := ∏ p ∈ R, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  have hδ_pos : 0 < δProd := Finset.prod_pos fun p hp => by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p (Finset.mem_filter.mp hp).1
    have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hR_props : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ (p : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hpN⟩
    rcases Finset.mem_image.mp hpE with ⟨i, hi, rfl⟩
    exact ⟨(hps_pr3 i (Finset.mem_range.mp hi)).1, (hps_pr3 i (Finset.mem_range.mp hi)).2, hpN,
      hps_leZ i (Finset.mem_range.mp hi)⟩
  have hvol_del : volReal ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) * δProd :=
    computeVolLo18_le_sieveVolume_mul_deleted hsi heven hbins18 hR_props
  -- Helper: `∑ p ∈ u, log p ≤ tLog18 / OrdS18` whenever `upperConductorCoeff (treePrimeCoeff T) E_N u ≠ 0`!
  have hu_log_le : ∀ u ⊆ E_N, upperConductorCoeff (treePrimeCoeff T) E_N u ≠ 0 →
      (∑ p ∈ u, Real.log (p : ℝ)) ≤ ((computeTreeMoments18 T).2.2.2.2 : ℝ) / (OrdS18 : ℝ) := by
    intro u _ hcz
    obtain ⟨c_sup, _, huc, hc_ne⟩ := exists_mem_support_of_upperConductorCoeff_ne_zero hcz
    have hex : ∃ sc ∈ treeNodesEven ∅ T, sc.2.image ps = c_sup := by
      by_contra hnone; push Not at hnone
      apply hc_ne; unfold treePrimeCoeff
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨sc, hsc, rfl⟩
      have hne : sc.2.image (fun i => oddPrimes52.getD i 3) ≠ c_sup := hnone sc hsc
      simp only [hne, ↓reduceIte]
    obtain ⟨sc, hsc, hsc_eq⟩ := hex
    have hsc_m := treeNodesEven_subset_range tm.numPrimes T tm.numPrimes ∅ le_rfl (fun _ h => by simp at h) hwf sc hsc
    have hsum1 : (∑ p ∈ u, Real.log (p : ℝ)) ≤ ∑ p ∈ c_sup, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg huc fun p hp _ => by
        rw [← hsc_eq] at hp
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (hps_pr3 i (hsc_m i hi)).1.one_lt.le)
    have hsum2 : (∑ p ∈ c_sup, Real.log (p : ℝ)) = ∑ i ∈ sc.2, Real.log (ps i : ℝ) := by
      rw [← hsc_eq]
      exact Finset.sum_image fun a ha b hb h =>
        hps_inj a (Finset.mem_range.mpr (hsc_m a ha)) b (Finset.mem_range.mpr (hsc_m b hb)) h
    exact hsum1.trans (hsum2 ▸ hmaxL sc hsc)
  have hlogU_nn : ∀ u ⊆ E, 0 ≤ ∑ p ∈ u, Real.log (p : ℝ) := fun u hu =>
    Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := hE3 p (hu hp); lia))
  have hlogU_mono : ∀ p ∈ E, ∀ u ⊆ E.erase p,
      (∑ r ∈ u, Real.log (r : ℝ)) ≤ ∑ r ∈ insert p u, Real.log (r : ℝ) := fun p hp u _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert p u) fun r hr _ => by
      rcases Finset.mem_insert.mp hr with rfl | hru
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by have := hE3 r hp; lia))
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by have := hE3 r (Finset.erase_subset p E (‹u ⊆ E.erase p› hru)); lia))
  -- Helper: finish from per-`q` bound `|treeDivisorSum ...| ≤ √N * (S_all / δProd)`!
  have hfinish : ∀ S_all : ℝ, 0 ≤ S_all →
      (∀ q ∈ primeBinSet N c.stepInv j,
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then
          progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T| ≤
          Real.sqrt (N : ℝ) * (S_all / δProd)) →
      (∑ q ∈ primeBinSet N c.stepInv j,
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then
          progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T|) /
        (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
        ((modeNormConst c.mode / volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          (((primeBinSet N c.stepInv j).card : ℝ) * S_all) := by
    intro S_all hS_nn hperq
    have hsum_q : (∑ q ∈ primeBinSet N c.stepInv j,
          |treeDivisorSum ps (fun d => if Nat.Coprime d N then
            progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T|) ≤
        Real.sqrt (N : ℝ) * ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) := by
      have h1 : (∑ q ∈ primeBinSet N c.stepInv j,
            |treeDivisorSum ps (fun d => if Nat.Coprime d N then
              progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T|) ≤
          ∑ _q ∈ primeBinSet N c.stepInv j, Real.sqrt (N : ℝ) * (S_all / δProd) :=
        Finset.sum_le_sum fun q hq => hperq q hq
      rw [Finset.sum_const, nsmul_eq_mul] at h1; exact h1.trans_eq (by ring)
    have hCS_nn : 0 ≤ ((primeBinSet N c.stepInv j).card : ℝ) * S_all := mul_nonneg (Nat.cast_nonneg _) hS_nn
    have hvol_div : ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) /
          sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ≤
        (((primeBinSet N c.stepInv j).card : ℝ) * S_all) / volReal :=
      folded_conductor_div_VN_le (div_nonneg hCS_nn hδ_pos.le) hδ_pos hvol_pos hVN_pos
        (mul_div_cancel₀ _ hδ_pos.ne').le hvol_del
    have hsq_div := sqrt_div_modeVolumeX_le c.mode hN_pos haN
    calc (∑ q ∈ primeBinSet N c.stepInv j, _) /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
        ≤ (Real.sqrt (N : ℝ) * ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd)) /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) :=
          div_le_div_of_nonneg_right hsum_q (mul_pos (modeVolumeX_pos c.mode (Nat.cast_pos.mpr hN_pos)) hVN_pos).le
      _ = (Real.sqrt (N : ℝ) / modeVolumeX c.mode (N : ℝ)) *
          (((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / δProd) /
            sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by ring
      _ ≤ (modeNormConst c.mode * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          ((((primeBinSet N c.stepInv j).card : ℝ) * S_all) / volReal) :=
          mul_le_mul hsq_div hvol_div (div_nonneg (div_nonneg hCS_nn hδ_pos.le) hVN_pos.le)
            (by cases c.mode <;> unfold modeNormConst <;> positivity)
      _ = ((modeNormConst c.mode / volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
          (((primeBinSet N c.stepInv j).card : ℝ) * S_all) := by ring
  -- Helper: `E_N` properties relative to `B = q ^ pPower`
  have hEN_props_q : ∀ q ∈ primeBinSet N c.stepInv j,
      ∀ p ∈ E_N, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ q ^ pPower ∧ ¬ p ∣ N ∧ p ∣ K := by
    intro q hq p hp
    have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
    rcases Finset.mem_sdiff.mp hp with ⟨hpE, hpNotR⟩
    have hpnd : ¬ p ∣ N := fun hd => hpNotR (Finset.mem_filter.mpr ⟨hpE, hd⟩)
    rcases Finset.mem_image.mp hpE with ⟨i, hi, rfl⟩
    have hi_lt := Finset.mem_range.mp hi
    have hpi := hps_pr3 i hi_lt
    have hndvdB := (hqp.2.2.2.2.2.2.2.2.2 (ps i) hpi.1 (hps_leZ i hi_lt)).2.2
    have hdvdK : ps i ∣ K := by
      have hterm : (if ¬ ps i ∣ N then ps i else 1) = ps i := by simp [hpnd]
      rw [← hterm]
      exact Finset.dvd_prod_of_mem _ hi
    exact ⟨hpi.1, hpi.2, hndvdB, hpnd, hdvdK⟩
  -- Split into the 3 modes `md = 2`, `md = 1`, `md = 0`!
  by_cases hmd2 : md = 2
  · -- **Pruned Mode 2 (`md = 2`, `.quad`, primitive regrouping + `φ*` contraction)**
    have hmQ : c.mode = .quad := hmd2Q hmd2
    have hqv := hquadBox hmQ
    rw [hstep_eq] at hqv
    obtain ⟨hqb_nn, hqb_bd⟩ := qBaseNoExtraOf_prim_sound hpPow (by lia : 2 ≤ j) hqv
    obtain ⟨he_nn, he_bd⟩ := hextra_q hmQ
    have hbC_eq : baseCoeff = qBaseNoExtraOf box pPower true + c.extraHi := by simp [baseCoeff, hmd2]
    have hbC_nn : 0 ≤ baseCoeff := by rw [hbC_eq]; lia
    have hbC_bd : qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) +
        (3 * ((c.bNum : ℝ) / (c.bDen : ℝ)) ^ 2 + 30 * ((c.bNum : ℝ) / (c.bDen : ℝ)) + 50) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) ≤ (baseCoeff : ℝ) / (SCALE : ℝ) := by
      rw [hbC_eq, Int.cast_add, add_div]; linarith
    have hC0_nn : 0 ≤ (baseCoeff : ℝ) / (SCALE : ℝ) + chReal := add_nonneg (div_nonneg (by exact_mod_cast hbC_nn) SCALE_real_pos.le) hch_nn
    have hsl_nn : 0 ≤ modeLogSlope c.mode := by rw [hmQ]; unfold modeLogSlope; positivity
    have hpm_nn : 0 ≤ tm.primMass.val := mul_nonneg (by exact_mod_cast hprimM.1) (zpow_nonneg (by norm_num) _)
    have hlp_nn : 0 ≤ tm.logPrim.val := mul_nonneg (by exact_mod_cast hlogP.1) (zpow_nonneg (by norm_num) _)
    refine ⟨hbC_nn, ?_⟩
    simp only [hmd2, ↓reduceIte]
    apply hfinish (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val + modeLogSlope c.mode * tm.logPrim.val)
      (by positivity)
    intro q hq
    have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
    have hlo_pos : 0 < binLo c.stepInv j := div_pos (by exact_mod_cast (show 0 < j - 1 by lia)) hsiR_pos
    set B := q ^ pPower
    have : NeZero B := ⟨hqp.2.2.2.1.ne'⟩
    rw [treeDivisorSum_eq_sum_treePrimeCoeff hm52 T hwf (fun d => progressionRemCoprime c.mode N K (B * d))]
    let F : Finset ℕ → ℝ := fun u =>
      Real.sqrt (N : ℝ) * (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) + modeLogSlope c.mode * ∑ p ∈ u, Real.log (p : ℝ))
    have hreg := abs_conductor_regroup_prim_le c.mode hqp.2.2.2.2.1 (hEN_props_q q hq) (treePrimeCoeff T) F ?_ ?_
    · have hsplitF : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
            (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * F u) E_N =
          (Real.sqrt (N : ℝ) * ((baseCoeff : ℝ) / (SCALE : ℝ) + chReal)) *
            fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N +
          (Real.sqrt (N : ℝ) * modeLogSlope c.mode) *
            fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E_N := by
        unfold fullConductorSum; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by dsimp only [F]; ring
      have hcon1 := folded_phi_star_deletion_contraction (treePrimeCoeff T) (fun _ => 1)
        E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
      have hcon2 := folded_phi_star_deletion_contraction (treePrimeCoeff T) (fun u => ∑ p ∈ u, Real.log (p : ℝ))
        E R (Finset.filter_subset _ E) hE3 hlogU_nn hlogU_mono
      simp only [mul_one] at hcon1
      have h1_div : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
            (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E_N ≤ tm.primMass.val / δProd := by
        rw [le_div_iff₀ hδ_pos, mul_comm]; exact hcon1.trans hprimM.2
      have h2_div : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
            (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E_N ≤ tm.logPrim.val / δProd := by
        rw [le_div_iff₀ hδ_pos, mul_comm]; exact hcon2.trans hlogP.2
      have hstep1 := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn)
      have hstep2 := mul_le_mul_of_nonneg_left h2_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn)
      rw [hsplitF] at hreg
      calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans (add_le_add hstep1 hstep2)
        _ = _ := by ring
    · -- `u = ∅`: `quad_folded_block_char_avg_bound` at `d = 1`!
      intro hcz
      have h0_le_tLog : (0 : ℝ) ≤ ((computeTreeMoments18 T).2.2.2.2 : ℝ) / (OrdS18 : ℝ) := by
        have := hu_log_le ∅ (Finset.empty_subset _) hcz; simpa using this
      have hBN : Real.log ((q ^ pPower * 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        rw [mul_one]; exact hqp.2.2.2.2.2.2.2.2.1.trans ((by linarith : _ ≤ (c.aNum : ℝ) / (c.aDen : ℝ)).trans haN)
      have hfb := quad_folded_block_char_avg_bound hGRH (N := N) (K := K) (q := q) (pPower := pPower) (d := 1)
        hqp.1 hqp.2.1 (by rcases hpPow with rfl | rfl <;> lia) (Nat.coprime_one_right q) hK_ne
        hlo_pos hqp.2.2.2.2.2.1 hqp.2.2.2.2.2.2.1 ha42 haN hNb hBN
      have hfb_le : (1 / (Nat.totient (q ^ pPower * 1) : ℝ)) *
            ∑ χ : DirichletCharacter ℂ (q ^ pPower * 1),
              ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
          F ∅ := by
        dsimp only [F]
        refine hfb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
        simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, Finset.sum_empty]
        have hqp_eq : max 0 ((50 / 193 : ℝ) * ((pPower : ℝ) * binHi c.stepInv j) - 1 / 16 +
            (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * binLo c.stepInv j)) / (1 - Real.exp (-binLo c.stepInv j))) =
            qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) := rfl
        rw [hqp_eq]; linarith [hbC_bd, hquad_ch hmQ]
      have hmk : modeKernel c.mode = ordQuadKernel := by rw [hmQ]; rfl
      have hmv : modeVolumeX c.mode (N : ℝ) = (N : ℝ) / 6 := by rw [hmQ]; rfl
      have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
      rw [hmk, hmv, hcast6]
      have hcastB : ∀ (n : ℕ), n = q ^ pPower * 1 →
          (1 / (Nat.totient n : ℝ)) * ∑ χ : DirichletCharacter ℂ n,
            ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤ F ∅ :=
        fun n hn => by subst hn; exact hfb_le
      exact hcastB B (mul_one _).symm
    · -- `u ≠ ∅`: `quad_primitive_char_error_bound`!
      intro u hu _ hcz χ hχ1
      have hlu := hu_log_le u hu hcz
      have hdu_pos : 0 < B * ∏ p ∈ u, p :=
        mul_pos hqp.2.2.2.1 (Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props_q q hq p (hu hp)).1))
      have : NeZero (B * ∏ p ∈ u, p) := ⟨hdu_pos.ne'⟩
      have hlog_du : Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) ≤
          (pPower : ℝ) * binHi c.stepInv j + ∑ p ∈ u, Real.log (p : ℝ) := by
        rw [log_mul_prod_primes_eq hqp.2.2.2.1 fun p hp => (hEN_props_q q hq p (hu hp)).1]
        have hpj_eq : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) = (pPower : ℝ) * binHi c.stepInv j := by
          unfold binHi; push_cast; ring
        linarith [hqp.2.2.2.2.2.2.2.2.1, hpj_eq]
      have hduN : Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        have hpj_eq : (pPower : ℝ) * binHi c.stepInv j = ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) := by
          unfold binHi; push_cast; ring
        have h1 : Real.log ((B * ∏ p ∈ u, p : ℕ) : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
          rw [hpj_eq] at hlog_du; linarith [hlog_du, hlu, htreeCap]
        exact h1.trans haN
      have hq_err := quad_primitive_char_error_bound hGRH (N := N) (K := K) (d := B * ∏ p ∈ u, p)
        hK_ne ha42 haN hNb hduN χ
      simp only [hχ1, ↓reduceIte, sub_zero] at hq_err
      have hmk : modeKernel c.mode = ordQuadKernel := by rw [hmQ]; rfl
      rw [hmk]
      refine hq_err.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
      have hcond_le : Real.log (χ.conductor : ℝ) ≤
          (pPower : ℝ) * binHi c.stepInv j + ∑ p ∈ u, Real.log (p : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hdu_pos χ.conductor_dvd_level)).trans hlog_du
      have h1me_pos : 0 < 1 - Real.exp (-binLo c.stepInv j) := by
        have : Real.exp (-binLo c.stepInv j) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hterm_nn : 0 ≤ (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * binLo c.stepInv j)) /
          (1 - Real.exp (-binLo c.stepInv j)) := by positivity
      have hlin_le_qprim : (50 / 193 : ℝ) * ((pPower : ℝ) * binHi c.stepInv j) - 1 / 16 ≤
          qPrimBaseReal pPower (binLo c.stepInv j) (binHi c.stepInv j) := by
        unfold qPrimBaseReal; exact le_trans (by linarith) (le_max_right _ _)
      rw [hmQ]; unfold modeLogSlope
      linarith [hbC_bd, hquad_ch hmQ, hcond_le, hlin_le_qprim]
  · by_cases hmd1 : md = 1
    · -- **Pruned Mode 1 (`md = 1`, `.quad` OR `.linear`, all-char average + `abs` contraction)**
      have hbC_nn : 0 ≤ baseCoeff := by
        simp only [baseCoeff, hmd1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        cases hm : c.mode with
        | quad =>
          have hqv := hquadBox hm; rw [hstep_eq] at hqv
          have h1 := (qBaseNoExtraOf_mom_sound hpPow hqv).1
          have h2 := (hextra_q hm).1
          lia
        | linear =>
          have hlin_bd := linearOrdCoeff_le_linearOrdCoeffHi (bNum := c.bNum) (bDen := c.bDen)
            (k := pPower * j) hbDen hsi
          have h0 : (0 : ℝ) ≤ max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ))) +
              ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by
            have h1 : (0 : ℝ) ≤ (3127 / 500 : ℝ) := by norm_num
            have h2 : (0 : ℝ) ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 := by positivity
            linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)))]
          have hpos : (0 : ℝ) ≤ (linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv : ℝ) / (SCALE : ℝ) :=
            h0.trans hlin_bd
          have hmul := (div_nonneg_iff.mp hpos).resolve_right (fun h => by linarith [SCALE_real_pos, h.2])
          exact_mod_cast hmul.1
      have hC0_nn : 0 ≤ (baseCoeff : ℝ) / (SCALE : ℝ) + chReal := add_nonneg (div_nonneg (by exact_mod_cast hbC_nn) SCALE_real_pos.le) hch_nn
      have hsl_nn : 0 ≤ modeLogSlope c.mode := by cases c.mode <;> unfold modeLogSlope <;> positivity
      have ham_nn : 0 ≤ tm.absMass.val := mul_nonneg (by exact_mod_cast habsM.1) (zpow_nonneg (by norm_num) _)
      have hla_nn : 0 ≤ tm.logAbs.val := mul_nonneg (by exact_mod_cast hlogA.1) (zpow_nonneg (by norm_num) _)
      refine ⟨hbC_nn, ?_⟩
      simp only [hmd1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      apply hfinish (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val + modeLogSlope c.mode * tm.logAbs.val)
        (by positivity)
      intro q hq
      have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
      set B := q ^ pPower
      have : NeZero B := ⟨hqp.2.2.2.1.ne'⟩
      rw [treeDivisorSum_eq_sum_treePrimeCoeff hm52 T hwf (fun d => progressionRemCoprime c.mode N K (B * d))]
      let F : Finset ℕ → ℝ := fun u =>
        Real.sqrt (N : ℝ) * (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) + modeLogSlope c.mode * ∑ p ∈ u, Real.log (p : ℝ))
      have hreg := abs_conductor_regroup_avg_le c.mode hqp.2.2.2.2.1 (hEN_props_q q hq) (treePrimeCoeff T) F ?_
      · have hsplitF : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * F u) E_N =
            (Real.sqrt (N : ℝ) * ((baseCoeff : ℝ) / (SCALE : ℝ) + chReal)) *
              fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
                (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N +
            (Real.sqrt (N : ℝ) * modeLogSlope c.mode) *
              fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
                (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E_N := by
          unfold fullConductorSum; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by dsimp only [F]; ring
        have hcon1 := folded_abs_deletion_contraction (treePrimeCoeff T) (fun _ => 1)
          E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
        have hcon2 := folded_abs_deletion_contraction (treePrimeCoeff T) (fun u => ∑ p ∈ u, Real.log (p : ℝ))
          E R (Finset.filter_subset _ E) hE3 hlogU_nn hlogU_mono
        simp only [mul_one] at hcon1
        have h1_div : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N ≤ tm.absMass.val / δProd := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; exact hcon1.trans habsM.2
        have h2_div : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E_N ≤ tm.logAbs.val / δProd := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; exact hcon2.trans hlogA.2
        have hstep1 := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn)
        have hstep2 := mul_le_mul_of_nonneg_left h2_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsl_nn)
        rw [hsplitF] at hreg
        calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans (add_le_add hstep1 hstep2)
          _ = _ := by ring
      · intro u hu hcz
        have hlu := hu_log_le u hu hcz
        set M := B * ∏ p ∈ u, p
        have hprod_pos : 0 < ∏ p ∈ u, p :=
          Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props_q q hq p (hu hp)).1)
        have hM_pos : 0 < M := mul_pos hqp.2.2.2.1 hprod_pos
        have hM_odd : Odd M := hqp.2.2.1.mul (prod_primes_odd fun p hp =>
          ⟨(hEN_props_q q hq p (hu hp)).1, (hEN_props_q q hq p (hu hp)).2.1⟩)
        have : NeZero M := ⟨hM_pos.ne'⟩
        have hlog_M_hi : Real.log (M : ℝ) ≤
            (pPower : ℝ) * binHi c.stepInv j + ∑ p ∈ u, Real.log (p : ℝ) := by
          rw [log_mul_prod_primes_eq hqp.2.2.2.1 fun p hp => (hEN_props_q q hq p (hu hp)).1]
          have hpj_eq : ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) = (pPower : ℝ) * binHi c.stepInv j := by
            unfold binHi; push_cast; ring
          linarith [hqp.2.2.2.2.2.2.2.2.1, hpj_eq]
        have hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
          have hpj_eq : (pPower : ℝ) * binHi c.stepInv j = ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) := by
            unfold binHi; push_cast; ring
          have h1 : Real.log (M : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
            rw [hpj_eq] at hlog_M_hi; linarith [hlog_M_hi, hlu, htreeCap]
          exact h1.trans haN
        have hlogU_u_nn : 0 ≤ ∑ p ∈ u, Real.log (p : ℝ) := hlogU_nn u (hu.trans Finset.sdiff_subset)
        cases hm : c.mode with
        | quad =>
          have hqv := hquadBox hm; rw [hstep_eq] at hqv
          have hqb := (qBaseNoExtraOf_mom_sound hpPow hqv).2
          have he_bd := (hextra_q hm).2
          have hlog_M_lo : (pPower : ℝ) * binLo c.stepInv j ≤ Real.log (M : ℝ) := by
            have hleM : B ≤ M := Nat.le_mul_of_pos_right B hprod_pos
            exact hqp.2.2.2.2.2.2.2.1.le.trans (Real.log_le_log (Nat.cast_pos.mpr hqp.2.2.2.1) (by exact_mod_cast hleM))
          have havg := quad_character_avg_error_bound hGRH (N := N) (K := K) (M := M)
            hM_odd hK_ne ha42 haN hNb hMN
          have hmk : modeKernel .quad = ordQuadKernel := rfl
          have hmv : modeVolumeX .quad (N : ℝ) = (N : ℝ) / 6 := rfl
          have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
          rw [hmk, hmv, hcast6]
          refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
          have hbz := betaZeroBoundReal_add_le hlog_M_lo hlog_M_hi hlogU_u_nn
          have hbz_eq : max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
              (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) =
              betaZeroBoundReal (Real.log (M : ℝ)) (Real.log (M : ℝ)) := rfl
          have hbC_q : (baseCoeff : ℝ) / (SCALE : ℝ) =
              (qBaseNoExtraOf box pPower false : ℝ) / (SCALE : ℝ) + (c.extraHi : ℝ) / (SCALE : ℝ) := by
            dsimp [baseCoeff]; simp [hmd1, hm, Int.cast_add, add_div]
          rw [hbz_eq, hbC_q, hm]; unfold modeLogSlope
          linarith [hbz, hqb, he_bd, hquad_ch hm]
        | linear =>
          have havg := linear_character_avg_error_bound hGRH (N := N) (K := K) (M := M)
            hM_odd hK_ne (ha42.trans haN) hMN
          have hlin := linearOrdCoeff_le_linearOrdCoeffHi (bNum := c.bNum) (bDen := c.bDen)
            (k := pPower * j) hbDen hsi
          have hmk : modeKernel .linear = cesaroKernel := rfl
          have hmv : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := rfl
          have hcast2 : (((N : ℝ) / 2 : ℝ) : ℂ) = ((N : ℝ) / 2 : ℂ) := by push_cast; rfl
          rw [hmk, hmv, hcast2]
          have hch_l := hlin_ch hm
          have hpj_eq : (pPower : ℝ) * binHi c.stepInv j = ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) := by
            unfold binHi; push_cast; ring
          have hmax_le : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) ≤
              max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ))) +
                (43 / 80 : ℝ) * ∑ p ∈ u, Real.log (p : ℝ) := by
            apply max_le
            · linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)))]
            · rw [hpj_eq] at hlog_M_hi
              linarith [le_max_right (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)))]
          have hbC_l : (baseCoeff : ℝ) / (SCALE : ℝ) =
              (linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv : ℝ) / (SCALE : ℝ) := by
            dsimp [baseCoeff]; simp [hmd1, hm]
          have hmain : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) + Real.log (N : ℝ) / 800 ≤
              (baseCoeff : ℝ) / (SCALE : ℝ) + modeLogSlope .linear * ∑ p ∈ u, Real.log (p : ℝ) := by
            rw [hbC_l]; unfold modeLogSlope; linarith [hmax_le, hlin]
          have hmul := mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg (N : ℝ))
          dsimp only [F]; rw [hm]; linarith [havg, hmul, hch_l]
    · -- **Pruned Mode 0 (`md = 0`, `.quad` OR `.linear`, checked via `checkCellPrunedRows`)**
      have hmd0 : md = 0 := by lia
      have hpr := checkCellPrunedRows_sound hpruned huse
      unfold checkPrunedRowAt at hpr
      simp only [hgetRow, hgetTm, hnp_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmd0] at hpr
      set tLog18 : ℤ := (computeTreeMoments18 T).2.2.2.2
      have htLog_nn : 0 ≤ tLog18 := by
        by_contra hlt; push Not at hlt
        have hb : bltInt tLog18 0 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
        simp only [hb, ↓reduceIte, Bool.false_eq_true] at hpr
      have htLog_f : bltInt tLog18 0 = false := by rw [bltInt_eq]; exact decide_eq_false (not_lt.mpr htLog_nn)
      simp only [htLog_f, Bool.false_eq_true, ↓reduceIte] at hpr
      set modNum : ℕ := pPower * j * OrdS18.toNat + tLog18.toNat * c.stepInv
      set modDen : ℕ := c.stepInv * OrdS18.toNat
      have hs18_pos : 0 < OrdS18.toNat := by decide
      have hs18_eq : (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) := by
        have : (OrdS18.toNat : ℤ) = OrdS18 := by decide
        exact_mod_cast this
      have htLog_eq : (tLog18.toNat : ℝ) = (tLog18 : ℝ) := by
        have : (tLog18.toNat : ℤ) = tLog18 := Int.toNat_of_nonneg htLog_nn
        exact_mod_cast this
      have hmodDen_pos : (0 : ℝ) < (modDen : ℝ) := Nat.cast_pos.mpr (mul_pos hsi hs18_pos)
      have hmod_eq : (modNum : ℝ) / (modDen : ℝ) =
          ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (tLog18 : ℝ) / (OrdS18 : ℝ) := by
        dsimp [modNum, modDen]; push_cast; rw [hs18_eq, htLog_eq]
        field_simp [hsiR_pos.ne', S18_real_pos.ne']
      have htot_props : 0 ≤ totNoExtraHi ∧
          (c.mode = .quad → betaZeroBoundReal ((modNum : ℝ) / (modDen : ℝ)) ((modNum : ℝ) / (modDen : ℝ)) ≤
            (totNoExtraHi : ℝ) / (SCALE : ℝ)) ∧
          (c.mode = .linear →
            (3127 / 500 : ℝ) + ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 ≤ (totNoExtraHi : ℝ) / (SCALE : ℝ) ∧
            (43 / 80 : ℝ) * ((modNum : ℝ) / (modDen : ℝ)) + ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 ≤
              (totNoExtraHi : ℝ) / (SCALE : ℝ)) := by
        cases hm : c.mode with
        | quad =>
          rw [hm] at hpr
          obtain ⟨hnn, hbd⟩ := checkBetaZeroBound_sound hpr
          exact ⟨hnn, fun _ => hbd, fun h => by cases h⟩
        | linear =>
          rw [hm] at hpr
          simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hpr
          have h1R : ((3127 * (800 * c.bDen) + 500 * c.bNum : ℕ) : ℝ) * (SCALE : ℝ) ≤
              ((500 * 800 * c.bDen : ℕ) : ℝ) * (totNoExtraHi : ℝ) := by exact_mod_cast hpr.1
          have h2R : ((43 * modNum * (800 * c.bDen) + 80 * modDen * c.bNum : ℕ) : ℝ) * (SCALE : ℝ) ≤
              ((80 * modDen * 800 * c.bDen : ℕ) : ℝ) * (totNoExtraHi : ℝ) := by exact_mod_cast hpr.2
          have hnn : 0 ≤ totNoExtraHi := by
            have hden_pos : (0 : ℝ) < ((500 * 800 * c.bDen : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
            have hlhs_nn : (0 : ℝ) ≤ ((3127 * (800 * c.bDen) + 500 * c.bNum : ℕ) : ℝ) * (SCALE : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) SCALE_real_pos.le
            have htotR : (0 : ℝ) ≤ (totNoExtraHi : ℝ) := by nlinarith
            exact_mod_cast htotR
          refine ⟨hnn, (fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩
          · have hrew : (3127 / 500 : ℝ) + ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 =
                ((3127 * (800 * c.bDen) + 500 * c.bNum : ℕ) : ℝ) / ((500 * 800 * c.bDen : ℕ) : ℝ) := by
              push_cast; field_simp [hbDenR_pos.ne']; ring
            rw [hrew, div_le_div_iff₀ (Nat.cast_pos.mpr (by lia)) SCALE_real_pos]; linarith
          · have hrew : (43 / 80 : ℝ) * ((modNum : ℝ) / (modDen : ℝ)) + ((c.bNum : ℝ) / (c.bDen : ℝ)) / 800 =
                ((43 * modNum * (800 * c.bDen) + 80 * modDen * c.bNum : ℕ) : ℝ) /
                  ((80 * modDen * 800 * c.bDen : ℕ) : ℝ) := by
              push_cast; field_simp [hbDenR_pos.ne', hmodDen_pos.ne']
            have hden2_pos : (0 : ℝ) < ((80 * modDen * 800 * c.bDen : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℕ) < 80) (mul_pos hsi hs18_pos)) (by norm_num : (0 : ℕ) < 800)) hbDen)
            rw [hrew, div_le_div_iff₀ hden2_pos SCALE_real_pos]
            linarith
      have hbC_nn : 0 ≤ baseCoeff := by
        dsimp [baseCoeff]; simp only [hmd0, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        cases hm : c.mode with
        | quad => have := (hextra_q hm).1; linarith [htot_props.1]
        | linear => linarith [htot_props.1]
      have hC0_nn : 0 ≤ (baseCoeff : ℝ) / (SCALE : ℝ) + chReal := add_nonneg (div_nonneg (by exact_mod_cast hbC_nn) SCALE_real_pos.le) hch_nn
      have ham_nn : 0 ≤ tm.absMass.val := mul_nonneg (by exact_mod_cast habsM.1) (zpow_nonneg (by norm_num) _)
      refine ⟨hbC_nn, ?_⟩
      simp only [hmd0, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      apply hfinish (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val) (mul_nonneg hC0_nn ham_nn)
      intro q hq
      have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
      set B := q ^ pPower
      have : NeZero B := ⟨hqp.2.2.2.1.ne'⟩
      rw [treeDivisorSum_eq_sum_treePrimeCoeff hm52 T hwf (fun d => progressionRemCoprime c.mode N K (B * d))]
      let F : Finset ℕ → ℝ := fun _ => Real.sqrt (N : ℝ) * ((baseCoeff : ℝ) / (SCALE : ℝ) + chReal)
      have hreg := abs_conductor_regroup_avg_le c.mode hqp.2.2.2.2.1 (hEN_props_q q hq) (treePrimeCoeff T) F ?_
      · rw [fullConductorSum_const_mul] at hreg
        have hcon1 := folded_abs_deletion_contraction (treePrimeCoeff T) (fun _ => 1)
          E R (Finset.filter_subset _ E) hE3 (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
        simp only [mul_one] at hcon1
        have h1_div : fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E_N)
              (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E_N ≤ tm.absMass.val / δProd := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; exact hcon1.trans habsM.2
        have hstep := mul_le_mul_of_nonneg_left h1_div (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC0_nn)
        calc |∑ c_s ∈ E_N.powerset, _| ≤ _ := hreg.trans hstep
          _ = _ := by ring
      · intro u hu hcz
        have hlu := hu_log_le u hu hcz
        set M := B * ∏ p ∈ u, p
        have hprod_pos : 0 < ∏ p ∈ u, p :=
          Nat.pos_of_ne_zero (prod_primes_ne_zero fun p hp => (hEN_props_q q hq p (hu hp)).1)
        have hM_pos : 0 < M := mul_pos hqp.2.2.2.1 hprod_pos
        have hM_odd : Odd M := hqp.2.2.1.mul (prod_primes_odd fun p hp =>
          ⟨(hEN_props_q q hq p (hu hp)).1, (hEN_props_q q hq p (hu hp)).2.1⟩)
        have : NeZero M := ⟨hM_pos.ne'⟩
        have hlog_M_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
        have hlog_M_le : Real.log (M : ℝ) ≤ (modNum : ℝ) / (modDen : ℝ) := by
          rw [log_mul_prod_primes_eq hqp.2.2.2.1 fun p hp => (hEN_props_q q hq p (hu hp)).1, hmod_eq]
          linarith [hqp.2.2.2.2.2.2.2.2.1, hlu]
        have hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
          have h1 : (modNum : ℝ) / (modDen : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by rw [hmod_eq]; exact htreeCap
          exact hlog_M_le.trans (h1.trans haN)
        cases hm : c.mode with
        | quad =>
          have havg := quad_character_avg_error_bound hGRH (N := N) (K := K) (M := M)
            hM_odd hK_ne ha42 haN hNb hMN
          have hmk : modeKernel .quad = ordQuadKernel := rfl
          have hmv : modeVolumeX .quad (N : ℝ) = (N : ℝ) / 6 := rfl
          have hcast6 : (((N : ℝ) / 6 : ℝ) : ℂ) = ((N : ℝ) / 6 : ℂ) := by push_cast; rfl
          rw [hmk, hmv, hcast6]
          refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (N : ℝ)))
          have hbz_eq : max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
              (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) =
              betaZeroBoundReal (Real.log (M : ℝ)) (Real.log (M : ℝ)) := rfl
          have hmono := betaZeroBoundReal_mono hlog_M_nn hlog_M_le
          have hbC_q : (baseCoeff : ℝ) / (SCALE : ℝ) = (totNoExtraHi : ℝ) / (SCALE : ℝ) + (c.extraHi : ℝ) / (SCALE : ℝ) := by
            dsimp [baseCoeff]; simp [hmd0, hm, Int.cast_add, add_div]
          rw [hbz_eq, hbC_q]
          linarith [hmono.trans (htot_props.2.1 hm), (hextra_q hm).2, hquad_ch hm]
        | linear =>
          have havg := linear_character_avg_error_bound hGRH (N := N) (K := K) (M := M)
            hM_odd hK_ne (ha42.trans haN) hMN
          have hmk : modeKernel .linear = cesaroKernel := rfl
          have hmv : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := rfl
          have hcast2 : (((N : ℝ) / 2 : ℝ) : ℂ) = ((N : ℝ) / 2 : ℂ) := by push_cast; rfl
          rw [hmk, hmv, hcast2]
          obtain ⟨hok1, hok2⟩ := htot_props.2.2 hm
          have hmain : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) + Real.log (N : ℝ) / 800 ≤
              (baseCoeff : ℝ) / (SCALE : ℝ) := by
            have hbC_l : (baseCoeff : ℝ) / (SCALE : ℝ) = (totNoExtraHi : ℝ) / (SCALE : ℝ) := by
              dsimp [baseCoeff]; simp [hmd0, hm]
            rw [hbC_l]
            have h1 : (3127 / 500 : ℝ) + Real.log (N : ℝ) / 800 ≤ (totNoExtraHi : ℝ) / (SCALE : ℝ) := by linarith
            have h2 : (43 / 80 : ℝ) * Real.log (M : ℝ) + Real.log (N : ℝ) / 800 ≤ (totNoExtraHi : ℝ) / (SCALE : ℝ) := by linarith
            have h3 : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) ≤
                (totNoExtraHi : ℝ) / (SCALE : ℝ) - Real.log (N : ℝ) / 800 := max_le (by linarith) (by linarith)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg (N : ℝ))
          dsimp only [F]; linarith [havg, hmul, hlin_ch hm]

set_option maxHeartbeats 600000 in
/-- **Constructive `OrdinaryBudget.ProgressionBoundHyp` Builder (`build_progressionBoundHyp`)**:
    builds the COMPLETE tightened `ProgressionBoundHyp` record DIRECTLY from
    `hGRH : CitedPremises.UpstreamGRHPremise` + `OrdinaryProgressionBounds` + `OrdinaryCertCheck`
    + `OrdinaryCertArith` + `OrdinaryCertSound` (`0` `sorry`, `0` custom axioms)! -/
theorem build_progressionBoundHyp
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {bins18 : ℕ → PrimeBin18} {treeEntries : List TreeCertEntry}
    {c : FiniteCellCert} {N maxBin cap : ℕ}
    {headProf00 headProf01 headProfP0 headProfP1 : List (ℤ × ℤ)}
    (heven : Even N)
    (hstep_eq : grid.stepInv = c.stepInv)
    (hgrid : PrimeGridValid grid maxBin)
    (hmaxBin : max c.yBin (c.ordCap / 2) ≤ maxBin)
    (hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ maxBin)
    (hZ1 : 1 ≤ c.zBin)
    (h2z : 2 * c.zBin ≤ cap)
    (hloCap : c.lowerCap ≤ cap)
    (hbins18 : ∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18 j))
    (ha42 : 4283 / 100 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (haN : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hloCap_le : (c.lowerCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hordCap_le : (c.ordCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (htreeCap_le : ∀ pPower j rowIdx md treeIdx totNoExtraHi,
      CellUsesRow c pPower j rowIdx →
      dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
      ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) +
        ((computeTreeMoments18 (treeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2 : ℝ) / (OrdS18 : ℝ) ≤
        (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlm2_fold : c.lowerMode = 2 → c.ordFoldPrime ≠ 0)
    (hfold_cfg : c.ordFoldPrime ≠ 0 →
      (c.stepInv = 16 ∨ c.stepInv = 8) ∧
      (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin ∧
      HeadProfValid c.stepInv c.ordFoldPrime false cap headProf00 headProf01 ∧
      (c.mode = .quad → HeadProfValid c.stepInv c.ordFoldPrime true cap headProfP0 headProfP1))
    (hquadBins : c.mode = .quad → ∀ j box, grid.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid grid.stepInv j box)
    (hbetaTab : c.mode = .quad → checkBetaZeroTabRange grid (max c.lowerCap c.ordCap) = true)
    (htreeTab : checkTreeMetaTab treeEntries grids.treeMetaTab = true)
    (htreeBound : ∀ idx tm, grids.treeMetaTab.get idx = some tm → idx < treeEntries.length)
    (hdp :
      let hb := (ordFoldBlock c.stepInv c.ordFoldPrime).1
      let fold0 := runFoldedDp18 bins18 hb c.zBin cap headProf00 headProf01 (-18) (c.mode == .quad)
      let foldP := runFoldedDp18 bins18 hb c.zBin cap headProfP0 headProfP1 (-18) true
      checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
        fold0.1.1 fold0.2.1 foldP.1.1 foldP.2.1 true
        (c.ordFoldPrime != 0) (c.ordFoldPrime != 0 && c.mode == .quad) dpTab = true)
    (hscal :
      let hb := (ordFoldBlock c.stepInv c.ordFoldPrime).1
      let foldP := runFoldedDp18 bins18 hb c.zBin cap headProfP0 headProfP1 (-18) true
      checkCellOrdScalars grid bins18 c
        ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
        ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
        (foldP.1.2.getD c.lowerCap SciHi18.zero) (foldP.2.2.getD c.lowerCap SciHi18.zero) = true)
    (hpruned : checkCellPrunedRows grids dpTab
      (fun idx => (computeTreeMoments18 (treeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true) :
    ProgressionBoundHyp grids grid dpTab c N
      (build_primeGridHyp heven hstep_eq hgrid hmaxBin hmaxBin14 h2z hloCap hbins18
        htreeTab htreeBound hdp hscal hpruned) := by
  have hsc := checkCellOrdScalars_extra_sound hscal
  obtain ⟨hv18_pos, _, hbDen, hsi, hextra_q, _, hlm_ne1, hlm2_ok⟩ := hsc
  have hfold19_47 : c.ordFoldPrime ≠ 0 → c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47 := by
    intro hne
    unfold checkCellOrdScalars at hscal
    set v18 : ℤ := computeVolLo18 bins18 c.zBin
    have hguard : ¬ (bleInt v18 0 || c.aDen == 0 || c.bDen == 0 || c.stepInv == 0) = true := by
      intro hg; simp only [hg, ↓reduceIte, Bool.false_eq_true] at hscal
    simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hscal
    have hfd := hscal.1.1.1.1.1.1.1.2
    have hneb : (c.ordFoldPrime == 0) = false := beq_false_of_ne hne
    simp only [hneb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfd
    by_cases h19 : c.ordFoldPrime = 19
    · exact Or.inl h19
    · by_cases h47 : c.ordFoldPrime = 47
      · exact Or.inr h47
      · exfalso
        have : (if (c.ordFoldPrime == 0) = true then 0
          else if (c.ordFoldPrime == 19) = true then 7
          else if (c.ordFoldPrime == 47) = true then 14 else 0) = 0 := by
          simp [hneb, beq_false_of_ne h19, beq_false_of_ne h47]
        have hpos := hfd.1; lia
  have hfold_cfg4 : c.ordFoldPrime ≠ 0 →
      ((c.stepInv = 16 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47)) ∨
       (c.stepInv = 8 ∧ (c.ordFoldPrime = 19 ∨ c.ordFoldPrime = 47))) := fun hne => by
    rcases (hfold_cfg hne).1 with h16 | h8
    · exact Or.inl ⟨h16, hfold19_47 hne⟩
    · exact Or.inr ⟨h8, hfold19_47 hne⟩
  refine
    { hPlainLower := ?_
      hPlainUpper := ?_
      hFoldedLower1 := fun h1 => absurd h1 hlm_ne1
      hFoldedLower2 := ?_
      hFoldedUpper := ?_
      hPrunedUpper := ?_ }
  · -- `hPlainLower`
    intro _
    have hcoeff_nn_and_bd : 0 ≤ ordCoeffAt grid c c.lowerCap := by
      exact (plain_ordCoeffAt_bound hGRH hstep_eq hsi hbDen ha42 haN hNb hextra_q
        (fun hm => ⟨le_max_left _ _, hbetaTab hm⟩) one_pos odd_one (Nat.coprime_one_right N)
        (by rw [Nat.cast_one]; exact Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        hloCap_le).1
    refine ⟨hcoeff_nn_and_bd, fun d hd => ?_⟩
    have hprimes : ∀ r ∈ (allPrimesOfBins c.stepInv c.zBin).filter (fun r => decide (¬ r.1 ∣ N)),
        Odd r.1 ∧ 0 < r.1 ∧ Nat.Coprime r.1 N ∧ (r.1 : ℝ) ≤ Real.exp ((r.2 : ℝ) / (c.stepInv : ℝ)) := by
      intro r hr
      have hm := List.mem_filter.mp hr
      have hpr := allPrimesOfBins_primes3 hm.1
      have hnd : ¬ r.1 ∣ N := of_decide_eq_true hm.2
      exact ⟨hpr.1.odd_of_ne_two (by lia), hpr.1.pos, hpr.1.coprime_iff_not_dvd.mpr hnd, allPrimesOfBins_cost_le hm.1⟩
    exact (plain_ordCoeffAt_bound hGRH hstep_eq hsi hbDen ha42 haN hNb hextra_q
      (fun hm => ⟨le_max_left _ _, hbetaTab hm⟩)
      (hd.pos fun r hr => (hprimes r hr).2.1)
      (hd.odd fun r hr => (hprimes r hr).1)
      (hd.coprime fun r hr => (hprimes r hr).2.2.1).symm
      (hd.le_exp hsi fun r hr => (hprimes r hr).2.2.2)
      hloCap_le).2
  · -- `hPlainUpper`
    intro j pPower k hj hpPow hkj
    have hkj_comm : k + pPower * j ≤ c.ordCap := by lia
    have hkj_a : ((k + pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hkj_comm) (Nat.cast_pos.mpr hsi).le).trans hordCap_le
    have hcoeff_nn : 0 ≤ ordCoeffAt grid c (k + pPower * j) :=
      (plain_ordCoeffAt_bound hGRH hstep_eq hsi hbDen ha42 haN hNb hextra_q
        (fun hm => ⟨hkj_comm.trans (le_max_right _ _), hbetaTab hm⟩) one_pos odd_one (Nat.coprime_one_right N)
        (by rw [Nat.cast_one]; exact Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        hkj_a).1
    refine ⟨hcoeff_nn, fun q hq d hd => ?_⟩
    have hqp := primeBinSet_elem_props heven hsi hj hpPow hq
    have hprimes : ∀ r ∈ (allPrimesOfBins c.stepInv c.zBin).filter (fun r => decide (¬ r.1 ∣ N)),
        Odd r.1 ∧ 0 < r.1 ∧ Nat.Coprime r.1 N ∧ (r.1 : ℝ) ≤ Real.exp ((r.2 : ℝ) / (c.stepInv : ℝ)) := by
      intro r hr
      have hm := List.mem_filter.mp hr
      have hpr := allPrimesOfBins_primes3 hm.1
      have hnd : ¬ r.1 ∣ N := of_decide_eq_true hm.2
      exact ⟨hpr.1.odd_of_ne_two (by lia), hpr.1.pos, hpr.1.coprime_iff_not_dvd.mpr hnd, allPrimesOfBins_cost_le hm.1⟩
    have hqd_le : ((q ^ pPower * d : ℕ) : ℝ) ≤ Real.exp (((k + pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)) := by
      have hq_exp : ((q ^ pPower : ℕ) : ℝ) ≤ Real.exp (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)) :=
        (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hqp.2.2.2.1)).mp hqp.2.2.2.2.2.2.2.2.1
      have hd_exp : (d : ℝ) ≤ Real.exp ((k : ℝ) / (c.stepInv : ℝ)) :=
        hd.le_exp hsi fun r hr => (hprimes r hr).2.2.2
      calc ((q ^ pPower * d : ℕ) : ℝ) = ((q ^ pPower : ℕ) : ℝ) * (d : ℝ) := by push_cast; rfl
        _ ≤ Real.exp (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)) * Real.exp ((k : ℝ) / (c.stepInv : ℝ)) :=
            mul_le_mul hq_exp hd_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((k + pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
    exact (plain_ordCoeffAt_bound hGRH hstep_eq hsi hbDen ha42 haN hNb hextra_q
      (fun hm => ⟨hkj_comm.trans (le_max_right _ _), hbetaTab hm⟩)
      (mul_pos hqp.2.2.2.1 (hd.pos fun r hr => (hprimes r hr).2.1))
      (hqp.2.2.1.mul (hd.odd fun r hr => (hprimes r hr).1))
      (hqp.2.2.2.2.1.mul_right (hd.coprime fun r hr => (hprimes r hr).2.2.1).symm)
      hqd_le hkj_a).2
  · -- `hFoldedLower2`
    intro hlm2 hmQ
    have hfoldNe : c.ordFoldPrime ≠ 0 := hlm2_fold hlm2
    have hcfg4 := hfold_cfg4 hfoldNe
    dsimp only [build_primeGridHyp]
    rw [hmQ]
    exact build_prog_foldedLower2 hGRH heven hsi hloCap hbins18 ha42 haN hNb hloCap_le
      hlm2 hmQ hfoldNe hcfg4 (hfold_cfg hfoldNe).2.1 ((hfold_cfg hfoldNe).2.2.2 hmQ)
      hv18_pos (hextra_q hmQ) (hlm2_ok hlm2).1 (hlm2_ok hlm2).2
  · -- `hFoldedUpper`
    intro j box rowIdx dpId k md gapHi fCountSci fDegSci pPower hj hpPow hgetBox hgetRow
      hdpId hkj hfoldNe hmd_le hmd1Q hmd2Q
    have hrow := checkDpTabForCfg_sound hdp hgetRow hdpId
    have hgapDP := runGapDp18_sound hsi h2z hbins18
    have hk_cap : k ≤ cap := by
      by_contra hgt; push Not at hgt
      have hge : (runGapDp18 bins18 c.zBin cap).1.length ≤ k := by rw [hgapDP.1]; lia
      rw [List.getD_eq_default _ _ hge] at hrow
      linarith [hrow.2.1]
    exact build_prog_foldedUpper hGRH heven hstep_eq hsi hbDen hZ1 hk_cap hj hpPow hkj hfoldNe
      hmd_le hmd1Q hmd2Q hbins18 ha42 haN hNb hordCap_le (hfold_cfg4 hfoldNe)
      (hfold_cfg hfoldNe).2.1 (hfold_cfg hfoldNe).2.2.1 (hfold_cfg hfoldNe).2.2.2
      hv18_pos hextra_q (fun hmQ => hquadBins hmQ j box hgetBox (by lia)) hbetaTab
      (fun h2 => ⟨(hrow.2.2.2.1 h2).2.1, (hrow.2.2.2.1 h2).2.2⟩)
      (fun h1 => hrow.2.2.2.2.1 h1)
      (fun h0 => hrow.2.2.2.2.2 (by lia) (by lia))
  · -- `hPrunedUpper`
    intro j box rowIdx treeIdx tm md totNoExtraHi pPower hj hpPow _ hgetBox hgetRow huse hgetTm
      _ hmd_le hmd2Q hnp_eq
    have h_out := build_prog_prunedUpper hGRH heven hstep_eq hsi hbDen hZ1 hj hpPow hgetRow huse hgetTm
      hmd_le hmd2Q hnp_eq hbins18 ha42 haN hNb hv18_pos hextra_q
      (fun hmQ => hquadBins hmQ j box hgetBox (by lia)) htreeTab htreeBound hpruned
      (htreeCap_le pPower j rowIdx md treeIdx totNoExtraHi huse hgetRow)
    exact h_out

end

end BuchstabSwitchingK2.FiniteSlabs
