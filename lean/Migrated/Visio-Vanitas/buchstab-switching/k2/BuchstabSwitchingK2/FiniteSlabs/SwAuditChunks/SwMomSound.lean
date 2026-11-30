import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajAll
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSoundCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSoundArith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Full Soundness of the Certified Tilted-SWAR Moment DP (`SwMomSound`)

Glues together:
- `SwMomTrajAll`: kernel-checked tilted-SWAR trajectories (`momTraj_eq_tag`) and per-group
  evaluations across all 18 chunks (`momAll18_ok`),
- `SwMomSoundCore`: pure-math soundness of the Rosser conductor-moment DP (`momDp_sound`)
  and truncation invariance on side `false` (`momMassR_drop_big`, `momDegR_drop_big`),
- `SwMomSoundArith` (`SwMomSoundSwar` + `SwMomSoundSci` + `SwBinValidSound`): soundness of
  SWAR bin steps, tilted bin coefficients, initial rows, and final untilt/subtraction/scaling,
- abstract `AllSwHeadSeedsValid` (matching `SwHeadInterface.SwHeadSeedValid`),

to export `swMoments_valid_of_grh`: for every cell `c`, switch group `g`, and active moment
`sn ≤ 4` across all 18 chunks, the exact nonprincipal conductor moment and both degree- and
`log`-weighted conductor moments over `swTailPrimes c.stepInv c.swFoldPrime ((g.cap - 1) / 3)`
and `(headBlockFor c.stepInv c.swFoldPrime).reverse` are upper-bounded by `swGroupMomentTarget g sn`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Public Definitions & Abstract Head-Seed Bundle -/

/-- Sorted list of odd primes in bin `j` at grid resolution `si`. -/
noncomputable def swBinList (si j : ℕ) : List ℕ :=
  (swBinPrimes si j).sort (· ≤ ·)

/-- Tail `(prime, cost)` list for bins `headBinsFor si fp + 1 .. cut` (descending by cost). -/
noncomputable def swTailPrimes (si fp cut : ℕ) : List (ℕ × ℕ) :=
  momTailR (swBinList si) (headBinsFor si fp) (cut - headBinsFor si fp)

/-- Principal `(∅, ∅)` conductor mass contribution on the head block (`= 1` when `fp = 0`). -/
noncomputable def swMomPrincipal (si fp cap : ℕ) : ℝ :=
  |upperConductorCoeff (headRosserCoeff si fp false cap)
    ((headBlockFor si fp).map Prod.fst).toFinset ∅|

/-- Exact `log`-weighted conductor moment over tail `T` and head `H`. -/
noncomputable def momLogDegR (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℝ :=
  ∑ D_t ∈ (T.map Prod.fst).toFinset.powerset, ∑ U_h ∈ (H.map Prod.fst).toFinset.powerset,
    (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h| *
      ((∑ ℓ ∈ D_t, Real.log (ℓ : ℝ)) + ∑ p ∈ U_h, Real.log (p : ℝ))

/-- Abstract soundness bundle for the 4 folded-head configurations `(16,47,T)`, `(8,47,T)`,
    `(8,47,F)`, `(8,19,F)` across `sn ∈ 0..4` (discharged by `SwHeadSound`). -/
structure AllSwHeadSeedsValid : Prop where
  h16_47_T : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 16 47 true sn 290 = some sd ∧
    SwHeadSeedValid 16 47 true sn 290 sd.rows0 sd.rows1 (momPrincLo 16 47 true sn)
  h8_47_T : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 47 true sn 270 = some sd ∧
    SwHeadSeedValid 8 47 true sn 270 sd.rows0 sd.rows1 (momPrincLo 8 47 true sn)
  h8_47_F : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 47 false sn 286 = some sd ∧
    SwHeadSeedValid 8 47 false sn 286 sd.rows0 sd.rows1 (momPrincLo 8 47 false sn)
  h8_19_F : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 19 false sn 566 = some sd ∧
    SwHeadSeedValid 8 19 false sn 566 sd.rows0 sd.rows1 (momPrincLo 8 19 false sn)

private theorem getSwHeadSeed_isSome_of_cfg {si fp sn : ℕ} {prim : Bool}
    (hcfg : (si, fp, prim) = (16, 47, true) ∨ (si, fp, prim) = (8, 47, true) ∨
            (si, fp, prim) = (8, 47, false) ∨ (si, fp, prim) = (8, 19, false))
    (hsn : sn ≤ 4) (k : ℕ) :
    ∃ sd, SwAuditData.getSwHeadSeed si fp prim sn k = some sd := by
  rcases hcfg with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;>
    (match sn, hsn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨_, rfl⟩ | _ + 5, h => lia)

/-- One-step constructor discharging `AllSwHeadSeedsValid` directly from `swHeadSeed_all_valid`
    (works for any `princLoOf` agreeing with `sd.princLo` on `getSwHeadSeed = some sd`). -/
theorem AllSwHeadSeedsValid.of_forall
    (princLoOf : ℕ → ℕ → Bool → ℕ → ℕ → ℤ)
    (hprinc : ∀ si fp prim sn cap sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd →
      sd.princLo = princLoOf si fp prim sn cap)
    (hvalid : ∀ si fp prim sn cap sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd →
      SwHeadSeedValid si fp prim sn
        (if si == 16 && fp == 47 && prim then 290
         else if si == 8 && fp == 47 && prim then 270
         else if si == 8 && fp == 47 && !prim then 286
         else if si == 8 && fp == 19 && !prim then 566 else 0)
        sd.rows0 sd.rows1 (princLoOf si fp prim sn)) :
    AllSwHeadSeedsValid := by
  have mk : ∀ si fp prim cap,
      ((si, fp, prim) = (16, 47, true) ∨ (si, fp, prim) = (8, 47, true) ∨
       (si, fp, prim) = (8, 47, false) ∨ (si, fp, prim) = (8, 19, false)) →
      (if si == 16 && fp == 47 && prim then 290
       else if si == 8 && fp == 47 && prim then 270
       else if si == 8 && fp == 47 && !prim then 286
       else if si == 8 && fp == 19 && !prim then 566 else 0) = cap →
      ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd ∧
        SwHeadSeedValid si fp prim sn cap sd.rows0 sd.rows1 (momPrincLo si fp prim sn) := by
    intro si fp prim cap hcfg hcapEq sn hsn
    obtain ⟨sd, hsd⟩ := getSwHeadSeed_isSome_of_cfg hcfg hsn cap
    have hpeq : princLoOf si fp prim sn = momPrincLo si fp prim sn := by
      funext k
      obtain ⟨sd', hsd'⟩ := getSwHeadSeed_isSome_of_cfg hcfg hsn k
      rw [← hprinc si fp prim sn k sd' hsd']
      simp [momPrincLo, hsd']
    have hv := hvalid si fp prim sn cap sd hsd
    rw [hcapEq, hpeq] at hv
    exact ⟨sd, hsd, hv⟩
  exact ⟨mk 16 47 true 290 (Or.inl rfl) rfl,
         mk 8 47 true 270 (Or.inr (Or.inl rfl)) rfl,
         mk 8 47 false 286 (Or.inr (Or.inr (Or.inl rfl))) rfl,
         mk 8 19 false 566 (Or.inr (Or.inr (Or.inr rfl))) rfl⟩

/-! ## 2. Normalization & Bin-Domain Helpers -/

private def BinInDomain (si j : ℕ) : Prop :=
  (si = 16 ∧ 1 ≤ j ∧ j ≤ 96) ∨ (si = 8 ∧ 1 ≤ j ∧ j ≤ 265) ∨
  (si = 4 ∧ 1 ≤ j ∧ j ≤ 211) ∨ (si = 2 ∧ 1 ≤ j ∧ j ≤ 286) ∨
  (si = 1 ∧ 1 ≤ j ∧ j ≤ 603)

private theorem swBinOf_valid_of_dom (hGRH : CitedPremises.UpstreamGRHPremise)
    {si j : ℕ} (hdom : BinInDomain si j) : SwBinFullValid si j (swBinOf si j) := by
  rcases hdom with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact swBinOf_valid hGRH h1 (Or.inl ⟨rfl, by lia⟩)
  · exact swBinOf_valid hGRH h1 (Or.inr (Or.inl ⟨rfl, by lia⟩))
  · exact swBinOf_valid hGRH h1 (Or.inr (Or.inr (Or.inl ⟨rfl, by lia⟩)))
  · exact swBinOf_valid hGRH h1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by lia⟩))))
  · exact swBinOf_valid hGRH h1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by lia⟩))))

private theorem swBinNorm_of_dom {si j : ℕ} (hdom : BinInDomain si j) :
    let b := swBinOf si j
    b.exactCount ≤ 10 ^ 9 ∧ b.small.length ≤ 10 ^ 6 ∧
    SwSci18.Norm b.restCountSci ∧ b.restCountSci.exp10 < 10 ^ 6 := by
  have hall := allSwBinsNorm_ok
  unfold allSwBinsNormOk at hall
  have extract : ∀ mx, (si, mx) ∈ ([(16, 96), (8, 265), (4, 211), (2, 286), (1, 603)] : List (ℕ × ℕ)) →
      1 ≤ j → j ≤ mx → swBinNormOk (swBinOf si j) = true := fun mx hmem hj1 hj2 => by
    have h1 := List.all_eq_true.mp hall (si, mx) hmem
    have h2 := List.all_eq_true.mp h1 (j - 1) (List.mem_range.mpr (by lia))
    simpa [show j - 1 + 1 = j by lia] using h2
  have hok : swBinNormOk (swBinOf si j) = true := by
    rcases hdom with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact extract 96 (by simp) h1 h2
    · exact extract 265 (by simp) h1 h2
    · exact extract 211 (by simp) h1 h2
    · exact extract 286 (by simp) h1 h2
    · exact extract 603 (by simp) h1 h2
  unfold swBinNormOk at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, bleInt_eq, bltInt_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1.1, hok.1.1.1.2, ⟨hok.1.1.2, hok.1.2⟩, hok.2⟩

private theorem list_getLastD_mem {α : Type*} (d : α) :
    ∀ {l : List α}, l ≠ [] → l.getLastD d ∈ l
  | [a], _ => by simp
  | a :: b :: l, _ => List.mem_cons_of_mem _ (list_getLastD_mem d (List.cons_ne_nil _ _))

private theorem headRowAt_norm_of_ok {rows : List (SwSci18 × SwSci18)}
    (hne : rows ≠ [])
    (hall : rows.all (fun r => bleInt 0 r.1.mant && bltInt r.1.mant SWSCI18_HI && bltInt r.1.exp10 1000000 &&
                               bleInt 0 r.2.mant && bltInt r.2.mant SWSCI18_HI && bltInt r.2.exp10 1000000) = true)
    (k : ℕ) :
    SwSci18.Norm (headRowAt rows k).1 ∧ (headRowAt rows k).1.exp10 < 10 ^ 6 ∧
    SwSci18.Norm (headRowAt rows k).2 ∧ (headRowAt rows k).2.exp10 < 10 ^ 6 := by
  have hmem : headRowAt rows k ∈ rows := by
    unfold headRowAt
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < rows.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk
    · rw [List.getElem?_eq_none (by lia), Option.getD_none]
      exact list_getLastD_mem _ hne
  have h1 := List.all_eq_true.mp hall _ hmem
  simp only [Bool.and_eq_true, bleInt_eq, bltInt_eq, decide_eq_true_eq] at h1
  exact ⟨⟨h1.1.1.1.1.1, h1.1.1.1.1.2⟩, h1.1.1.1.2, ⟨h1.1.1.2, h1.1.2⟩, h1.2⟩

private theorem headSeedNorm_of_ok {si fp sn cap : ℕ} {prim : Bool} {sd : SwHeadSeed}
    (hcfg : (si, fp, prim, cap) ∈ ([(16, 47, true, 290), (8, 47, true, 270),
                                    (8, 47, false, 286), (8, 19, false, 566)] : List (ℕ × ℕ × Bool × ℕ)))
    (hsn : sn ≤ 4)
    (hsd : SwAuditData.getSwHeadSeed si fp prim sn cap = some sd)
    (hr0 : sd.rows0 ≠ []) (hr1 : sd.rows1 ≠ []) :
    ∀ k ≤ cap,
      SwSci18.Norm (headRowAt sd.rows0 k).1 ∧ (headRowAt sd.rows0 k).1.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows0 k).2 ∧ (headRowAt sd.rows0 k).2.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows1 k).1 ∧ (headRowAt sd.rows1 k).1.exp10 < 10 ^ 6 ∧
      SwSci18.Norm (headRowAt sd.rows1 k).2 ∧ (headRowAt sd.rows1 k).2.exp10 < 10 ^ 6 := by
  have hall := allHeadSeedsNorm_ok
  unfold allHeadSeedsNormOk at hall
  have h1 := List.all_eq_true.mp hall (si, fp, prim, cap) hcfg
  have hsn_mem : sn ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    match sn with | 0 | 1 | 2 | 3 | 4 => simp | _ + 5 => lia
  have h2 := List.all_eq_true.mp h1 sn hsn_mem
  rw [hsd] at h2
  unfold headSeedNormOk at h2
  simp only [Bool.and_eq_true] at h2
  intro k _
  have a0 := headRowAt_norm_of_ok hr0 h2.1 k
  have a1 := headRowAt_norm_of_ok hr1 h2.2 k
  exact ⟨a0.1, a0.2.1, a0.2.2.1, a0.2.2.2, a1.1, a1.2.1, a1.2.2.1, a1.2.2.2⟩

/-! ## 3. Prime-Bin Disjointness, Head-Block Disjointness, and Log Bounds -/

private theorem swBinList_toFinset (si j : ℕ) : (swBinList si j).toFinset = swBinPrimes si j := by
  ext p; simp [swBinList]

private theorem swBinList_nodup (si j : ℕ) : (swBinList si j).Nodup :=
  Finset.sort_nodup _ _

private theorem swBinPrimes_le_exp {si j ℓ : ℕ} (hℓ : ℓ ∈ swBinPrimes si j) :
    (ℓ : ℝ) ≤ Real.exp ((j : ℝ) / (si : ℝ)) := by
  have hmem := Finset.mem_filter.mp hℓ
  have h1 : ℓ ≤ Nat.floor (Real.exp ((j : ℝ) / (si : ℝ))) := by
    have := Finset.mem_range.mp hmem.1; lia
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos _).le)

private theorem swBinPrimes_ge3 {si j ℓ : ℕ} (hℓ : ℓ ∈ swBinPrimes si j) : 3 ≤ ℓ :=
  (Finset.mem_filter.mp hℓ).2.2.1

private theorem swBinPrimes_gt_exp {si j ℓ : ℕ} (hj : 2 ≤ j) (hℓ : ℓ ∈ swBinPrimes si j) :
    Real.exp (((j - 1 : ℕ) : ℝ) / (si : ℝ)) < (ℓ : ℝ) := by
  have hmem := (Finset.mem_filter.mp hℓ).2.2.2
  have hnj : ¬ j ≤ 1 := by lia
  simpa [hnj] using hmem

private theorem swBinList_disjoint {si i j : ℕ} (hsi : 0 < si) (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j) :
    ∀ ℓ ∈ swBinList si i, ℓ ∉ swBinList si j := by
  have hsiR : (0 : ℝ) < (si : ℝ) := Nat.cast_pos.mpr hsi
  have hlt_case : ∀ a b, 1 ≤ a → a < b → ∀ ℓ ∈ swBinPrimes si a, ℓ ∉ swBinPrimes si b := by
    intro a b ha hab ℓ hℓa hℓb
    have h1 := swBinPrimes_le_exp hℓa
    have h2 := swBinPrimes_gt_exp (by lia : 2 ≤ b) hℓb
    have h3 : Real.exp ((a : ℝ) / (si : ℝ)) ≤ Real.exp (((b - 1 : ℕ) : ℝ) / (si : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show a ≤ b - 1 by lia)) hsiR.le
    linarith
  intro ℓ hℓi hℓj
  have h1 : ℓ ∈ swBinPrimes si i := (Finset.mem_sort (· ≤ ·)).mp hℓi
  have h2 : ℓ ∈ swBinPrimes si j := (Finset.mem_sort (· ≤ ·)).mp hℓj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_case i j hi h ℓ h1 h2
  · exact hlt_case j i hj h ℓ h2 h1

private def checkExpLoGe (p cost si : ℕ) : Bool :=
  let (mLo, eLo) := swExpPosLo20 cost si
  bleInt eLo 0 && bleInt ((p : ℤ) * swPow10Int (-eLo).toNat) mLo && Nat.ble (-eLo).toNat 60

private def checkAllHeadExpBounds : Bool :=
  let checkBlk (si fp : ℕ) : Bool :=
    (headBlockFor si fp).all (fun pc => checkExpLoGe pc.1 pc.2 si)
  checkBlk 16 47 && checkBlk 8 47 && checkBlk 8 19 &&
  checkExpLoGe 47 62 16 && checkExpLoGe 47 31 8 && checkExpLoGe 19 24 8

private theorem allHeadExpBounds_ok : checkAllHeadExpBounds = true := by decide +kernel

private theorem nat_le_exp_of_checkExpLoGe {p cost si : ℕ} (hsi : 0 < si)
    (hchk : checkExpLoGe p cost si = true) :
    (p : ℝ) ≤ Real.exp ((cost : ℝ) / (si : ℝ)) := by
  unfold checkExpLoGe at hchk
  simp only [Bool.and_eq_true, bleInt_eq, Nat.ble_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨he0, hmul⟩, h60⟩ := hchk
  have hs := swExpPosLo20_sound cost hsi
  set negE := (-(swExpPosLo20 cost si).2).toNat
  have hnegE_eq : (negE : ℤ) = -(swExpPosLo20 cost si).2 := Int.toNat_of_nonneg (by lia)
  have hlt64 : negE < 2 ^ 64 := Nat.lt_of_le_of_lt h60 (by decide)
  have hp10_R : (swPow10Int negE : ℝ) = (10 : ℝ) ^ negE := swPow10Int_real hlt64
  have hmulR : (p : ℝ) * (10 : ℝ) ^ negE ≤ ((swExpPosLo20 cost si).1 : ℝ) := by
    have h1 : ((p : ℤ) : ℝ) * (swPow10Int negE : ℝ) ≤ ((swExpPosLo20 cost si).1 : ℝ) := by
      exact_mod_cast hmul
    simpa [hp10_R] using h1
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ negE := by positivity
  have h2 : (p : ℝ) ≤ ((swExpPosLo20 cost si).1 : ℝ) * (10 : ℝ) ^ (swExpPosLo20 cost si).2 := by
    have hexp : (swExpPosLo20 cost si).2 = -(negE : ℤ) := by lia
    rw [hexp, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h10_pos]
    exact hmulR
  exact h2.trans hs.2

private theorem swBinList_disjoint_headBlock {si fp j : ℕ} (hsi : 0 < si)
    (hj : headBinsFor si fp < j) :
    ∀ ℓ ∈ swBinList si j, ℓ ∉ (headBlockFor si fp).map Prod.fst := by
  intro ℓ hℓ hmem
  have hℓP : ℓ ∈ swBinPrimes si j := (Finset.mem_sort (· ≤ ·)).mp hℓ
  have hall := allHeadExpBounds_ok
  unfold checkAllHeadExpBounds at hall
  simp only [Bool.and_eq_true] at hall
  have hsiR : (0 : ℝ) < (si : ℝ) := Nat.cast_pos.mpr hsi
  have hbound : ∀ bound, ℓ ≤ bound → 1 ≤ headBinsFor si fp →
      (bound : ℝ) ≤ Real.exp ((headBinsFor si fp : ℝ) / (si : ℝ)) → False := by
    intro bound hℓb hh1 hexpB
    have hgt := swBinPrimes_gt_exp (by lia : 2 ≤ j) hℓP
    have hmono : Real.exp ((headBinsFor si fp : ℝ) / (si : ℝ)) ≤
        Real.exp (((j - 1 : ℕ) : ℝ) / (si : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show headBinsFor si fp ≤ j - 1 by lia)) hsiR.le
    have hℓR : (ℓ : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hℓb
    linarith
  unfold headBlockFor at hmem
  by_cases h1 : (si == 16 && fp == 47) = true
  · rw [ite_eq_left h1] at hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    have hle : ℓ ≤ 47 := by
      simp only [List.mem_map, Prod.exists] at hmem
      rcases hmem with ⟨a, b, hab, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    exact hbound 47 hle (by decide) (nat_le_exp_of_checkExpLoGe (by decide) hall.1.1.2)
  · rw [ite_eq_right h1] at hmem
    by_cases h2 : (si == 8 && fp == 47) = true
    · rw [ite_eq_left h2] at hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      have hle : ℓ ≤ 47 := by
        simp only [List.mem_map, Prod.exists] at hmem
        rcases hmem with ⟨a, b, hab, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      exact hbound 47 hle (by decide) (nat_le_exp_of_checkExpLoGe (by decide) hall.1.2)
    · rw [ite_eq_right h2] at hmem
      by_cases h3 : (si == 8 && fp == 19) = true
      · rw [ite_eq_left h3] at hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨rfl, rfl⟩
        have hle : ℓ ≤ 19 := by
          simp only [List.mem_map, Prod.exists] at hmem
          rcases hmem with ⟨a, b, hab, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        exact hbound 19 hle (by decide) (nat_le_exp_of_checkExpLoGe (by decide) hall.2)
      · rw [ite_eq_right h3] at hmem; simp at hmem

private theorem headBlock_nodup (si fp : ℕ) :
    ((headBlockFor si fp).map Prod.fst).Nodup := by
  unfold headBlockFor
  split
  · decide
  · split
    · decide
    · split
      · decide
      · decide

private theorem headBlock_log_le {si fp p : ℕ} (hsi : 0 < si)
    (hp : p ∈ ((headBlockFor si fp).map Prod.fst).toFinset) :
    Real.log (p : ℝ) ≤ (headCostOf (headBlockFor si fp) p : ℝ) / (si : ℝ) := by
  have hall := allHeadExpBounds_ok
  unfold checkAllHeadExpBounds at hall
  simp only [Bool.and_eq_true] at hall
  have hmem : p ∈ (headBlockFor si fp).map Prod.fst := List.mem_toFinset.mp hp
  have hnd : ((headBlockFor si fp).map Prod.fst).Nodup := headBlock_nodup si fp
  obtain ⟨c, hpc⟩ : ∃ c, (p, c) ∈ headBlockFor si fp := by
    simp only [List.mem_map, Prod.exists] at hmem
    obtain ⟨a, b, hab, rfl⟩ := hmem; exact ⟨b, hab⟩
  have hlook : (headBlockFor si fp).lookup p = some c := by
    have h1 : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).Nodup → (p, c) ∈ L → L.lookup p = some c := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro hL hmem'
        obtain ⟨hnot, htl⟩ := List.nodup_cons.mp hL
        rcases List.mem_cons.mp hmem' with rfl | htl_m
        · simp [List.lookup]
        · have hne : p ≠ hd.1 := fun heq => by
            rw [heq] at htl_m; exact hnot (List.mem_map.mpr ⟨(hd.1, c), htl_m, rfl⟩)
          simp [List.lookup, beq_false_of_ne hne, ih htl htl_m]
    exact h1 _ hnd hpc
  have hcost : headCostOf (headBlockFor si fp) p = c := by simp [headCostOf, hlook]
  rw [hcost]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hge1 : 1 ≤ p := by
      unfold headBlockFor at hpc
      split at hpc
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpc
        rcases hpc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      · split at hpc
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpc
          rcases hpc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        · split at hpc
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpc
            rcases hpc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
          · cases hpc
    exact_mod_cast hge1
  rw [Real.log_le_iff_le_exp hp_pos]
  have hchk : checkExpLoGe p c si = true := by
    by_cases h1 : (si == 16 && fp == 47) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
      exact List.all_eq_true.mp hall.1.1.1.1.1 (p, c) hpc
    · by_cases h2 : (si == 8 && fp == 47) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨rfl, rfl⟩
        exact List.all_eq_true.mp hall.1.1.1.1.2 (p, c) hpc
      · by_cases h3 : (si == 8 && fp == 19) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨rfl, rfl⟩
          exact List.all_eq_true.mp hall.1.1.1.2 (p, c) hpc
        · unfold headBlockFor at hpc
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hpc; cases hpc
  exact nat_le_exp_of_checkExpLoGe hsi hchk

private theorem momTailR_lookup_eq {si h n ℓ : ℕ} (hsi : 0 < si)
    (hℓ : ℓ ∈ ((momTailR (swBinList si) h n).map Prod.fst).toFinset) :
    ∃ j, h < j ∧ j ≤ h + n ∧ ℓ ∈ swBinPrimes si j ∧
      (momTailR (swBinList si) h n).lookup ℓ = some j := by
  have hmem : ℓ ∈ (momTailR (swBinList si) h n).map Prod.fst := List.mem_toFinset.mp hℓ
  have hnd : ((momTailR (swBinList si) h n).map Prod.fst).Nodup :=
    momTailR_nodup (swBinList si) h n
      (fun j _ _ => swBinList_nodup si j)
      (fun i j hi1 _ hj1 _ hne => swBinList_disjoint hsi (by lia) (by lia) hne)
  have hex : ∀ m, ℓ ∈ (momTailR (swBinList si) h m).map Prod.fst →
      ∃ j, (ℓ, j) ∈ momTailR (swBinList si) h m ∧ h < j ∧ j ≤ h + m ∧ ℓ ∈ swBinPrimes si j := by
    intro m
    induction m with
    | zero => intro hm; simp [momTailR] at hm
    | succ m ih =>
      intro hm
      simp only [momTailR, List.map_append, List.mem_append] at hm
      rcases hm with hhead | htail
      · obtain ⟨⟨a, b⟩, hab, haeq⟩ := List.mem_map.mp hhead
        dsimp only at haeq
        subst haeq
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hab
        simp only [Prod.mk.injEq] at hqeq
        rcases hqeq with ⟨rfl, rfl⟩
        refine ⟨h + m + 1, List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩),
          by lia, by lia, (Finset.mem_sort (· ≤ ·)).mp hq⟩
      · obtain ⟨j, hmemj, h1, h2, h3⟩ := ih htail
        exact ⟨j, List.mem_append_right _ hmemj, h1, by lia, h3⟩
  obtain ⟨j, hpair, h1, h2, h3⟩ := hex n hmem
  have hlook : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).Nodup → (ℓ, j) ∈ L → L.lookup ℓ = some j := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro hL hm
      obtain ⟨hnot, htl⟩ := List.nodup_cons.mp hL
      rcases List.mem_cons.mp hm with rfl | htl_m
      · simp [List.lookup]
      · have hne : ℓ ≠ hd.1 := fun heq => by
          rw [heq] at htl_m; exact hnot (List.mem_map.mpr ⟨(hd.1, j), htl_m, rfl⟩)
        simp [List.lookup, beq_false_of_ne hne, ih htl htl_m]
  exact ⟨j, h1, h2, h3, hlook _ hnd hpair⟩

private theorem headBlock_rev_ge3 {si fp : ℕ} {U_h : Finset ℕ}
    (hUh : U_h ∈ ((headBlockFor si fp).reverse.map Prod.fst).toFinset.powerset) :
    ∀ ℓ ∈ U_h, 3 ≤ ℓ := fun ℓ hℓ => by
  have h1 := Finset.mem_powerset.mp hUh hℓ
  exact momHeadBlock_keys si fp ℓ (by simpa [List.map_reverse] using h1)

/-- Exact `log`-weighted conductor moment is bounded by `momDegR / si`. -/
theorem momLogDegR_le_div_stepInv {si fp cut : ℕ} (hsi : 0 < si) (prim : Bool) (σ : ℝ)
    (s : Bool) (k : ℕ) :
    momLogDegR prim σ (swTailPrimes si fp cut) (headBlockFor si fp).reverse s k ≤
      momDegR prim σ (swTailPrimes si fp cut) (headBlockFor si fp).reverse s k / (si : ℝ) := by
  have hsiR : (0 : ℝ) < (si : ℝ) := Nat.cast_pos.mpr hsi
  unfold momLogDegR momDegR
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun D_t hDt => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun U_h hUh => ?_
  rw [mul_div_assoc]
  have hwt_nn : 0 ≤ (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s k
          (swTailPrimes si fp cut ++ (headBlockFor si fp).reverse) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ))
        ((headBlockFor si fp).reverse.map Prod.fst).toFinset U_h| := by
    refine mul_nonneg (mul_nonneg ?_ ?_) (abs_nonneg _)
    · exact effInterpWeight_nonneg prim (headBlock_rev_ge3 hUh)
    · exact Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _
  refine mul_le_mul_of_nonneg_left ?_ hwt_nn
  rw [add_div, Finset.sum_div]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hℓT : ℓ ∈ ((swTailPrimes si fp cut).map Prod.fst).toFinset := Finset.mem_powerset.mp hDt hℓ
    obtain ⟨j, _, _, hℓP, hlook⟩ := momTailR_lookup_eq hsi hℓT
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
      have := swBinPrimes_ge3 hℓP; exact_mod_cast (show 0 < ℓ by lia)
    dsimp only [swTailPrimes]
    rw [hlook]; dsimp only [Option.getD]
    rw [Real.log_le_iff_le_exp hℓ_pos]
    exact swBinPrimes_le_exp hℓP
  · rw [List.reverse_reverse]
    unfold headDegOf
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpH : p ∈ ((headBlockFor si fp).map Prod.fst).toFinset := by
      have := Finset.mem_powerset.mp hUh hp
      simpa [List.map_reverse] using this
    exact headBlock_log_le hsi hpH

/-! ## 4. Tilted-SWAR Loop Soundness (`mMomLoop_sound`) -/

private def TiltedDom (β : ℝ) (cap : ℕ) (R : MomRows) (b0 b1 d0 d1 : ℕ) : Prop :=
  MWF (cap + 1) b0 ∧ MWF (cap + 1) b1 ∧ MWF (cap + 1) d0 ∧ MWF (cap + 1) d1 ∧
  ∀ k ≤ cap,
    Real.exp (-β * (k : ℝ)) * momRowB R false k ≤ (mLaneRaw b0 k : ℝ) / (MONE : ℝ) ∧
    Real.exp (-β * (k : ℝ)) * momRowB R true k ≤ (mLaneRaw b1 k : ℝ) / (MONE : ℝ) ∧
    Real.exp (-β * (k : ℝ)) * momRowD R false k ≤ (mLaneRaw d0 k : ℝ) / (MONE : ℝ) ∧
    Real.exp (-β * (k : ℝ)) * momRowD R true k ≤ (mLaneRaw d1 k : ℝ) / (MONE : ℝ)

private theorem momFoldR_succ_left (cap h : ℕ) (c : ℕ → ℕ → ℝ) (R : MomRows) (n : ℕ) :
    momFoldR cap h c R (n + 1) =
      momFoldR cap (h + 1) c (momStepRows (h + 1) (cap / (h + 1)) (c (h + 1)) R) n := by
  induction n with
  | zero => simp [momFoldR]
  | succ n ih =>
    unfold momFoldR
    rw [ih, show h + 1 + n + 1 = h + (n + 1) + 1 by lia]

/-- Untilted real bin coefficient extracted from `mBinCoeffs` (zero on empty bins). -/
private noncomputable def momCoeffR (si cap sn j r : ℕ) : ℝ :=
  let b := swBinOf si j
  if mBinEmpty b then 0
  else match mBinCoeffs si j cap sn b with
  | none => 0
  | some cs =>
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    Real.exp (β * ((r * j : ℕ) : ℝ)) * ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ))

private theorem momStep_tilted_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {si cap sn j : ℕ} {R : MomRows} {b0 b1 d0 d1 n0 n1 n2 n3 : ℕ}
    (hsi : 0 < si) (hsn : sn ≤ 4) (hcap : cap < 2048) (hdom_j : BinInDomain si j)
    (hdom : TiltedDom (((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))) cap R b0 b1 d0 d1)
    (hstep :
      (let b := swBinOf si j
       if mBinEmpty b then some (b0, b1, d0, d1)
       else match mBinCoeffs si j cap sn b with
       | none => none
       | some cs => mBinStep (mkMMasks (cap + 1)) j cs b0 b1 d0 d1) = some (n0, n1, n2, n3)) :
    TiltedDom (((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))) cap
      (momStepRows j (cap / j) (momCoeffR si cap sn j) R) n0 n1 n2 n3 ∧
    ∀ r, 1 ≤ r → r ≤ cap / j →
      ∑ S ∈ (swBinList si j).toFinset.powersetCard r, ∏ ℓ ∈ S, momOmega ((sn : ℝ) / 4) ℓ ≤
        momCoeffR si cap sn j r := by
  set β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
  have hj1 : 1 ≤ j := by
    rcases hdom_j with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> exact h1
  have hv := swBinOf_valid_of_dom hGRH hdom_j
  have hbn := swBinNorm_of_dom hdom_j
  dsimp only at hstep
  by_cases hemp : mBinEmpty (swBinOf si j) = true
  · rw [ite_eq_left hemp] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
    have hc0 : ∀ r, momCoeffR si cap sn j r = 0 := fun r => by unfold momCoeffR; simp [hemp]
    refine ⟨⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, fun k hk => ?_⟩, fun r hr1 _ => ?_⟩
    · have hdk := hdom.2.2.2.2 k hk
      simp only [momStepRows, momBinStepR, momRowB, momRowD, hc0, zero_mul, ite_self,
        Finset.sum_const_zero, add_zero] at hdk ⊢
      exact hdk
    · rw [swBinList_toFinset, swBinPrimes_eq_empty_of_mBinEmpty hv hemp, hc0]
      exact le_of_eq (Finset.sum_eq_zero fun S hS => by
        have h1 := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hS).1
        have h2 := (Finset.mem_powersetCard.mp hS).2
        rw [h1, Finset.card_empty] at h2; lia)
  · rw [ite_eq_right hemp] at hstep
    cases hcs : mBinCoeffs si j cap sn (swBinOf si j) with
    | none => rw [hcs] at hstep; cases hstep
    | some cs =>
      rw [hcs] at hstep
      have hcoeff := mBinCoeffs_sound hsi hj1 hsn hcap hv hbn.1 hbn.2.1 hbn.2.2.1 hbn.2.2.2 hcs
      have hsp := mBinStep_spec hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1 hcoeff.1 hstep
      have hcoeff_eq : ∀ r, momCoeffR si cap sn j r =
          Real.exp (β * ((r * j : ℕ) : ℝ)) * ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) := fun r => by
        unfold momCoeffR; simp [hemp, hcs, β]
      have hexp_shift : ∀ (k r : ℕ), r * j ≤ k →
          Real.exp (-β * (k : ℝ)) * Real.exp (β * ((r * j : ℕ) : ℝ)) =
            Real.exp (-β * ((k - r * j : ℕ) : ℝ)) := fun k r hrk => by
        rw [← Real.exp_add]; congr 1
        rw [Nat.cast_sub hrk]; ring
      refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun k hk => ?_⟩, fun r hr1 hrm => ?_⟩
      · have hsk := hsp.2.2.2.2 k (Nat.lt_succ_of_le hk)
        have hdk := hdom.2.2.2.2 k hk
        have hcr_nn : ∀ r, 0 ≤ (cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ) := fun r =>
          div_nonneg (Nat.cast_nonneg _) mone_pos_real.le
        have hrearr : ∀ (r : ℕ) (x : ℝ), r * j ≤ k →
            Real.exp (-β * (k : ℝ)) * (momCoeffR si cap sn j r * x) =
              ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) * (Real.exp (-β * ((k - r * j : ℕ) : ℝ)) * x) :=
          fun r x hrk => by
            rw [hcoeff_eq r]
            calc Real.exp (-β * (k : ℝ)) *
                    (Real.exp (β * ((r * j : ℕ) : ℝ)) * ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) * x)
                = ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) *
                    ((Real.exp (-β * (k : ℝ)) * Real.exp (β * ((r * j : ℕ) : ℝ))) * x) := by ring
              _ = ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) *
                    (Real.exp (-β * ((k - r * j : ℕ) : ℝ)) * x) := by rw [hexp_shift k r hrk]
        have htermB : ∀ (s : Bool) (r : ℕ), 1 ≤ r → swMinCap s.toNat r j ≤ k →
            Real.exp (-β * (k : ℝ)) * (momCoeffR si cap sn j r *
              (if r % 2 = 1 then momRowB R (!s) (k - r * j) else momRowB R s (k - r * j))) ≤
            ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) *
              (if r % 2 = 1 then (mLaneRaw (if s then b0 else b1) (k - r * j) : ℝ) / (MONE : ℝ)
               else (mLaneRaw (if s then b1 else b0) (k - r * j) : ℝ) / (MONE : ℝ)) := by
          intro s r hr1 hmin
          have hrk : r * j ≤ k := Nat.le_trans (momSwMinCap_ge s r j hr1) hmin
          have hsub_le : k - r * j ≤ cap := Nat.le_trans (Nat.sub_le k _) hk
          rw [hrearr r _ hrk]
          refine mul_le_mul_of_nonneg_left ?_ (hcr_nn r)
          have hds := hdom.2.2.2.2 (k - r * j) hsub_le
          cases s <;> by_cases hp : r % 2 = 1 <;> simp [hp, momRowB] at hds ⊢
          · exact hds.2.1
          · exact hds.1
          · exact hds.1
          · exact hds.2.1
        have htermD : ∀ (s : Bool) (r : ℕ), 1 ≤ r → swMinCap s.toNat r j ≤ k →
            Real.exp (-β * (k : ℝ)) * (momCoeffR si cap sn j r *
              ((if r % 2 = 1 then momRowD R (!s) (k - r * j) else momRowD R s (k - r * j)) +
               ((r * j : ℕ) : ℝ) * (if r % 2 = 1 then momRowB R (!s) (k - r * j) else momRowB R s (k - r * j)))) ≤
            ((cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)) *
              ((if r % 2 = 1 then (mLaneRaw (if s then d0 else d1) (k - r * j) : ℝ) / (MONE : ℝ)
                else (mLaneRaw (if s then d1 else d0) (k - r * j) : ℝ) / (MONE : ℝ)) +
               ((r * j : ℕ) : ℝ) *
               (if r % 2 = 1 then (mLaneRaw (if s then b0 else b1) (k - r * j) : ℝ) / (MONE : ℝ)
                else (mLaneRaw (if s then b1 else b0) (k - r * j) : ℝ) / (MONE : ℝ))) := by
          intro s r hr1 hmin
          have hrk : r * j ≤ k := Nat.le_trans (momSwMinCap_ge s r j hr1) hmin
          have hsub_le : k - r * j ≤ cap := Nat.le_trans (Nat.sub_le k _) hk
          rw [hrearr r _ hrk, mul_add]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hcr_nn r)
          · have hds := hdom.2.2.2.2 (k - r * j) hsub_le
            cases s <;> by_cases hp : r % 2 = 1 <;> simp [hp, momRowD] at hds ⊢
            · exact hds.2.2.2
            · exact hds.2.2.1
            · exact hds.2.2.1
            · exact hds.2.2.2
          · rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hds := hdom.2.2.2.2 (k - r * j) hsub_le
            cases s <;> by_cases hp : r % 2 = 1 <;> simp [hp, momRowB] at hds ⊢
            · exact hds.2.1
            · exact hds.1
            · exact hds.1
            · exact hds.2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine le_trans ?_ hsk.1
          simp only [momStepRows, momBinStepR, momRowB, Bool.false_eq_true, ↓reduceIte]
          rw [mul_add, Finset.mul_sum]
          refine add_le_add hdk.1 (Finset.sum_le_sum fun r hr => ?_)
          by_cases hmin : swMinCap 0 r j ≤ k
          · simp only [hmin, ↓reduceIte]
            by_cases hp : r % 2 = 1 <;> simpa [hp, momRowB] using htermB false r (Finset.mem_Icc.mp hr).1 hmin
          · simp [hmin]
        · refine le_trans ?_ hsk.2.1
          simp only [momStepRows, momBinStepR, momRowB, ↓reduceIte]
          rw [mul_add, Finset.mul_sum]
          refine add_le_add hdk.2.1 (Finset.sum_le_sum fun r hr => ?_)
          by_cases hmin : swMinCap 1 r j ≤ k
          · simp only [hmin, ↓reduceIte]
            by_cases hp : r % 2 = 1 <;> simpa [hp, momRowB] using htermB true r (Finset.mem_Icc.mp hr).1 hmin
          · simp [hmin]
        · refine le_trans ?_ hsk.2.2.1
          simp only [momStepRows, momBinStepR, momRowD, Bool.false_eq_true, ↓reduceIte]
          rw [mul_add, Finset.mul_sum]
          refine add_le_add hdk.2.2.1 (Finset.sum_le_sum fun r hr => ?_)
          by_cases hmin : swMinCap 0 r j ≤ k
          · simp only [hmin, ↓reduceIte]
            by_cases hp : r % 2 = 1 <;> simpa [hp, momRowB, momRowD] using htermD false r (Finset.mem_Icc.mp hr).1 hmin
          · simp [hmin]
        · refine le_trans ?_ hsk.2.2.2
          simp only [momStepRows, momBinStepR, momRowD, ↓reduceIte]
          rw [mul_add, Finset.mul_sum]
          refine add_le_add hdk.2.2.2 (Finset.sum_le_sum fun r hr => ?_)
          by_cases hmin : swMinCap 1 r j ≤ k
          · simp only [hmin, ↓reduceIte]
            by_cases hp : r % 2 = 1 <;> simpa [hp, momRowB, momRowD] using htermD true r (Finset.mem_Icc.mp hr).1 hmin
          · simp [hmin]
      · rw [swBinList_toFinset, hcoeff_eq r]
        have h1 := hcoeff.2 r hr1 hrm
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * ((r * j : ℕ) : ℝ))).le
        have hcan : Real.exp (β * ((r * j : ℕ) : ℝ)) * Real.exp (-β * ((r * j : ℕ) : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [← mul_assoc, hcan, one_mul] at h2
        exact h2

private theorem mMomLoop_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {si cap sn : ℕ} (hsi : 0 < si) (hsn : sn ≤ 4) (hcap : cap < 2048) :
    ∀ (n h : ℕ) (R : MomRows) (b0 b1 d0 d1 f0 f1 g0 g1 : ℕ),
      (∀ j, h < j → j ≤ h + n → BinInDomain si j) →
      TiltedDom (((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))) cap R b0 b1 d0 d1 →
      mMomLoop si cap sn (mkMMasks (cap + 1)) n (h + 1) b0 b1 d0 d1 = some (f0, f1, g0, g1) →
      TiltedDom (((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))) cap
        (momFoldR cap h (momCoeffR si cap sn) R n) f0 f1 g0 g1 ∧
      ∀ j, h < j → j ≤ h + n → ∀ r, 1 ≤ r → r ≤ cap / j →
        ∑ S ∈ (swBinList si j).toFinset.powersetCard r, ∏ ℓ ∈ S, momOmega ((sn : ℝ) / 4) ℓ ≤
          momCoeffR si cap sn j r := by
  intro n
  induction n with
  | zero =>
    intro h R b0 b1 d0 d1 f0 f1 g0 g1 _ hdom hrun
    simp only [mMomLoop, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hdom, fun j h1 h2 => by lia⟩
  | succ n ih =>
    intro h R b0 b1 d0 d1 f0 f1 g0 g1 hdoms hdom hrun
    cases hst : (let b := swBinOf si (h + 1)
        if mBinEmpty b then some (b0, b1, d0, d1)
        else match mBinCoeffs si (h + 1) cap sn b with
        | none => none
        | some cs => mBinStep (mkMMasks (cap + 1)) (h + 1) cs b0 b1 d0 d1) with
    | none =>
      have hbad : mMomLoop si cap sn (mkMMasks (cap + 1)) (n + 1) (h + 1) b0 b1 d0 d1 = none := by
        unfold mMomLoop; dsimp only
        by_cases he : mBinEmpty (swBinOf si (h + 1)) = true
        · simp [he] at hst
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          cases hcs : mBinCoeffs si (h + 1) cap sn (swBinOf si (h + 1)) with
          | none => simp
          | some cs => rw [hcs] at hst; simp [hst]
      rw [hbad] at hrun; cases hrun
    | some nxt =>
      rcases nxt with ⟨n0, n1, n2, n3⟩
      unfold mMomLoop at hrun; dsimp only at hrun
      have hnext_run : mMomLoop si cap sn (mkMMasks (cap + 1)) n (h + 2) n0 n1 n2 n3 = some (f0, f1, g0, g1) := by
        by_cases he : mBinEmpty (swBinOf si (h + 1)) = true
        · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst hrun
          rcases hst with ⟨rfl, rfl, rfl, rfl⟩; exact hrun
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hst hrun
          cases hcs : mBinCoeffs si (h + 1) cap sn (swBinOf si (h + 1)) with
          | none => rw [hcs] at hst; cases hst
          | some cs => rw [hcs] at hst hrun; dsimp only at hst hrun; rw [hst] at hrun; exact hrun
      have hs1 := momStep_tilted_sound hGRH hsi hsn hcap (hdoms (h + 1) (by lia) (by lia)) hdom hst
      have hrec := ih (h + 1) (momStepRows (h + 1) (cap / (h + 1)) (momCoeffR si cap sn (h + 1)) R)
        n0 n1 n2 n3 f0 f1 g0 g1
        (fun j h1 h2 => hdoms j (by lia) (by lia)) hs1.1 hnext_run
      rw [momFoldR_succ_left]
      refine ⟨hrec.1, fun j h1 h2 r hr1 hrm => ?_⟩
      by_cases hj : j = h + 1
      · subst hj; exact hs1.2 r hr1 hrm
      · exact hrec.2 j (by lia) (by lia) r hr1 hrm

/-! ## 5. Tail Truncation & Empty-Head Helpers -/

private theorem momTailR_split (P : ℕ → List ℕ) (h : ℕ) :
    ∀ m n, m ≤ n →
      ∃ T₁ : List (ℕ × ℕ),
        momTailR P h n = T₁ ++ momTailR P h m ∧
        ∀ x ∈ T₁, h + m < x.2 ∧ x.2 ≤ h + n ∧ x.1 ∈ P x.2 := by
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by lia
    subst hm0; exact ⟨[], rfl, fun _ hx => by cases hx⟩
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; exact ⟨[], rfl, fun _ hx => by cases hx⟩
    · obtain ⟨T₁, heqT, hT⟩ := ih (by lia)
      refine ⟨(P (h + n + 1)).map (fun ℓ => (ℓ, h + n + 1)) ++ T₁, ?_, ?_⟩
      · simp only [momTailR, heqT, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp h1
          exact ⟨by lia, by lia, hℓ⟩
        · obtain ⟨a, b, c⟩ := hT x h2
          exact ⟨a, by lia, c⟩

private theorem effInterpWeight_empty (prim : Bool) (σ : ℝ) : effInterpWeight prim σ ∅ = 1 := by
  unfold effInterpWeight effDiagFactor effSpaceFactor primDiagFactor primSpaceFactor
  cases prim <;> simp

private theorem head_empty_eval (si : ℕ) (prim : Bool) (σ : ℝ) (s : Bool) (k : ℕ) :
    let E_h := ((headBlockFor si 0).map Prod.fst).toFinset
    fullConductorSum (upperConductorCoeff (headRosserCoeff si 0 s k) E_h) (effInterpWeight prim σ) E_h = 1 ∧
    fullConductorSum (upperConductorCoeff (headRosserCoeff si 0 s k) E_h)
      (fun U => effInterpWeight prim σ U * headDegOf (headBlockFor si 0) U) E_h = 0 := by
  have hblk : headBlockFor si 0 = [] := by unfold headBlockFor; simp
  simp [hblk, fullConductorSum, upperConductorCoeff, headRosserCoeff, rosserSubsetWeight,
    effInterpWeight_empty, headDegOf]

private theorem swMomPrincipal_fp0 (si cap : ℕ) : swMomPrincipal si 0 cap = 1 := by
  have hblk : headBlockFor si 0 = [] := by unfold headBlockFor; simp
  simp [swMomPrincipal, hblk, upperConductorCoeff, headRosserCoeff, rosserSubsetWeight]

private theorem momMassR_nonneg {si fp : ℕ} (prim : Bool) (σ : ℝ) (T : List (ℕ × ℕ)) (s : Bool) (k : ℕ) :
    0 ≤ momMassR prim σ T (headBlockFor si fp).reverse s k := by
  unfold momMassR
  refine Finset.sum_nonneg fun D_t _ => Finset.sum_nonneg fun U_h hUh => ?_
  exact mul_nonneg (mul_nonneg (effInterpWeight_nonneg prim (headBlock_rev_ge3 hUh))
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)) (abs_nonneg _)

private theorem momDegR_nonneg {si fp : ℕ} (prim : Bool) (σ : ℝ) (T : List (ℕ × ℕ)) (s : Bool) (k : ℕ) :
    0 ≤ momDegR prim σ T (headBlockFor si fp).reverse s k := by
  unfold momDegR
  refine Finset.sum_nonneg fun D_t _ => Finset.sum_nonneg fun U_h hUh => ?_
  refine mul_nonneg (mul_nonneg (mul_nonneg (effInterpWeight_nonneg prim (headBlock_rev_ge3 hUh))
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)) (abs_nonneg _)) ?_
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem rosserSubsetWeight_append_disj (s : Bool) (k : ℕ) (T H : List (ℕ × ℕ)) {D : Finset ℕ}
    (hdisj : ∀ x ∈ T, x.1 ∉ D) :
    rosserSubsetWeight s k (T ++ H) D = rosserSubsetWeight s k H D := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
    have hnot : hd.1 ∉ D := hdisj hd (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 ∉ D := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    cases s <;> simp only [List.cons_append, rosserSubsetWeight, hnot, ↓reduceIte, ih htl]

/-- Exact nonprincipal conductor moment identity: `momMassR - swMomPrincipal` equals the sum over
    all `(D_t, U_h) ≠ (∅, ∅)` (whenever `T` is disjoint from `headBlockFor si fp`). -/
theorem momMassR_sub_principal_eq {si fp cut : ℕ} (hsi : 0 < si) (prim : Bool) (σ : ℝ) (k : ℕ) :
    let T := swTailPrimes si fp cut
    let H := (headBlockFor si fp).reverse
    momMassR prim σ T H false k - swMomPrincipal si fp k =
      ∑ D_t ∈ (T.map Prod.fst).toFinset.powerset, ∑ U_h ∈ (H.map Prod.fst).toFinset.powerset,
        if D_t = ∅ ∧ U_h = ∅ then 0
        else (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false k (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h| := by
  intro T H
  set ET := (T.map Prod.fst).toFinset
  set EH := (H.map Prod.fst).toFinset
  have hEh_eq : EH = ((headBlockFor si fp).map Prod.fst).toFinset := by
    simp [EH, H, List.map_reverse]
  have hT_disj_H : ∀ x ∈ T, x.1 ∉ EH := by
    intro x hx hxE
    have hxT : x.1 ∈ ET := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨j, hj1, _, hjP, _⟩ := momTailR_lookup_eq hsi hxT
    rw [hEh_eq, List.mem_toFinset] at hxE
    exact swBinList_disjoint_headBlock hsi hj1 x.1 ((Finset.mem_sort (· ≤ ·)).mpr hjP) hxE
  have h00 : (effInterpWeight prim σ ∅ * (∏ ℓ ∈ (∅ : Finset ℕ), (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight false k (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) EH ∅| = swMomPrincipal si fp k := by
    have heff0 : effInterpWeight prim σ ∅ = 1 := effInterpWeight_empty prim σ
    have hcoeff_eq : upperConductorCoeff (fun D_h => rosserSubsetWeight false k (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) EH ∅ =
        upperConductorCoeff (headRosserCoeff si fp false k) ((headBlockFor si fp).map Prod.fst).toFinset ∅ := by
      unfold upperConductorCoeff headRosserCoeff
      rw [hEh_eq]
      refine Finset.sum_congr rfl fun D_h hDh => ?_
      have hDh_sub : D_h ⊆ EH := by rw [hEh_eq]; exact Finset.mem_powerset.mp hDh
      have hdisj : ∀ x ∈ T, x.1 ∉ D_h := fun x hx hmem => hT_disj_H x hx (hDh_sub hmem)
      dsimp only
      rw [Finset.empty_union, rosserSubsetWeight_append_disj false k T H hdisj]
    rw [heff0, Finset.prod_empty, Real.one_rpow, mul_one, one_mul, hcoeff_eq]
    rfl
  unfold momMassR
  have hsplit : ∀ (F : Finset ℕ → Finset ℕ → ℝ),
      (∑ D_t ∈ ET.powerset, ∑ U_h ∈ EH.powerset, F D_t U_h) =
        F ∅ ∅ + ∑ D_t ∈ ET.powerset, ∑ U_h ∈ EH.powerset, if D_t = ∅ ∧ U_h = ∅ then 0 else F D_t U_h := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset ET),
        ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset EH)]
    have h1 : ∑ D_t ∈ ET.powerset, ∑ U_h ∈ EH.powerset, (if D_t = ∅ ∧ U_h = ∅ then 0 else F D_t U_h) =
        (∑ U_h ∈ EH.powerset.erase ∅, F ∅ U_h) +
        ∑ D_t ∈ ET.powerset.erase ∅, ∑ U_h ∈ EH.powerset, F D_t U_h := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset ET)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset EH)]
        simp only [and_self, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun U_h hUh => ?_
        have hne : U_h ≠ ∅ := (Finset.mem_erase.mp hUh).1
        simp [hne]
      · refine Finset.sum_congr rfl fun D_t hDt => Finset.sum_congr rfl fun U_h _ => ?_
        have hne : D_t ≠ ∅ := (Finset.mem_erase.mp hDt).1
        simp [hne]
    rw [h1]; ring
  rw [hsplit, h00]; ring

/-! ## 6. Master Moment-Soundness Theorem (`swMoments_valid_of_grh`) -/

private theorem tag_traj_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    (hHeads : AllSwHeadSeedsValid) (t : MomTag) :
    let (si, fp, prim, sn) := momParamsOfTag t
    let (maxCap, _, _) := momSpecOfTag t
    let fin := momFinalOfTag t
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    let σ : ℝ := (sn : ℝ) / 4
    0 < si ∧ sn ≤ 4 ∧ maxCap < 2048 ∧
    MWF (maxCap + 1) fin.1 ∧ MWF (maxCap + 1) fin.2.2.1 ∧
    ∀ k, 1 ≤ k → k ≤ maxCap →
      let T := swTailPrimes si fp ((k - 1) / 3)
      let H := (headBlockFor si fp).reverse
      0 ≤ momPrincLo si fp prim sn k ∧
      (momPrincLo si fp prim sn k : ℝ) / (SW18 : ℝ) ≤ swMomPrincipal si fp k ∧
      Real.exp (-β * (k : ℝ)) * momMassR prim σ T H false k ≤ (mLaneRaw fin.1 k : ℝ) / (MONE : ℝ) ∧
      Real.exp (-β * (k : ℝ)) * momDegR prim σ T H false k ≤ (mLaneRaw fin.2.2.1 k : ℝ) / (MONE : ℝ) := by
  have htr := momTraj_eq_tag t
  have hpr := momSpecOfTag_props t
  rcases hpm : momParamsOfTag t with ⟨si, fp, prim, sn⟩
  rcases hsp : momSpecOfTag t with ⟨maxCap, bj, nBins⟩
  rcases hfn : momFinalOfTag t with ⟨f0, f1, g0, g1⟩
  simp only [hpm, hsp, hfn] at htr hpr ⊢
  obtain ⟨hsi, hsn, hcap, hbins_eq, hcfg⟩ := hpr
  set β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
  set σ : ℝ := (sn : ℝ) / 4
  cases hinit : mInitRows si fp prim sn (maxCap + 1) with
  | none => rw [hinit] at htr; cases htr
  | some init =>
    rcases init with ⟨b0, b1, d0, d1⟩
    rw [hinit] at htr; simp only [Bind.bind, Option.bind] at htr
    have hbj_eq : bj = headBinsFor si fp + 1 := by
      rcases hcfg with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                       ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp [headBinsFor]
    have hdoms : ∀ j, headBinsFor si fp < j → j ≤ headBinsFor si fp + nBins → BinInDomain si j := by
      intro j h1 h2
      rcases hcfg with ⟨rfl, hbj1, hmc⟩ | ⟨rfl, rfl, rfl, hbj1, rfl⟩ | ⟨rfl, rfl, rfl, hbj1, rfl⟩ |
                       ⟨rfl, rfl, rfl, hbj1, rfl⟩ | ⟨rfl, rfl, rfl, hbj1, rfl⟩
      · have hsi_cases : si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1 := by
          cases t <;> simp_all [momParamsOfTag]
        rcases hsi_cases with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)))
      · exact Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩
      · exact Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)
      · exact Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)
      · exact Or.inr (Or.inl ⟨rfl, by lia, by unfold headBinsFor at *; lia⟩)
    -- Construct initial real rows R0 and prove TiltedDom + head domination + principal bounds!
    have hinit_all : ∃ R0 : MomRows,
        TiltedDom β maxCap R0 b0 b1 d0 d1 ∧
        (∀ s, ∀ k ≤ maxCap,
          fullConductorSum (upperConductorCoeff (headRosserCoeff si fp s k)
              ((headBlockFor si fp).map Prod.fst).toFinset)
            (effInterpWeight prim σ) ((headBlockFor si fp).map Prod.fst).toFinset ≤ momRowB R0 s k) ∧
        (∀ s, ∀ k ≤ maxCap,
          fullConductorSum (upperConductorCoeff (headRosserCoeff si fp s k)
              ((headBlockFor si fp).map Prod.fst).toFinset)
            (fun U => effInterpWeight prim σ U * headDegOf (headBlockFor si fp) U)
            ((headBlockFor si fp).map Prod.fst).toFinset ≤ momRowD R0 s k) ∧
        (∀ k ≤ maxCap, 0 ≤ momPrincLo si fp prim sn k ∧
          (momPrincLo si fp prim sn k : ℝ) / (SW18 : ℝ) ≤ swMomPrincipal si fp k) := by
      rcases hcfg with ⟨rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, rfl, _, rfl⟩ |
                       ⟨rfl, rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, rfl, _, rfl⟩
      · have hs0 := mInitRows_sound_fp0 hsi hsn hcap hinit
        refine ⟨(fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0),
          ⟨hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, fun k hk => ?_⟩,
          fun s k _ => by simp [momRowB, (head_empty_eval si prim σ s k).1],
          fun s k _ => by simp [momRowD, (head_empty_eval si prim σ s k).2],
          fun k _ => ?_⟩
        · have h := hs0.2.2.2.2 k hk
          simp only [momRowB, momRowD, ite_self, mul_one, mul_zero]; exact h
        · have hp : momPrincLo si 0 prim sn k = SW18 := by
            unfold momPrincLo SwAuditData.getSwHeadSeed; simp
          rw [hp, swMomPrincipal_fp0]
          exact ⟨by unfold SW18; decide, le_of_eq (div_self (by unfold SW18; norm_num))⟩
      · obtain ⟨sd, hsd, hv⟩ := hHeads.h16_47_T sn hsn
        have hnm := headSeedNorm_of_ok (by simp) hsn hsd hv.rows0_ne hv.rows1_ne
        have hsf := mInitRows_sound_fp hsi (by decide) hsn hcap hsd hnm hinit
        refine ⟨(fun k => (headRowAt sd.rows0 k).1.val, fun k => (headRowAt sd.rows1 k).1.val,
                 fun k => (headRowAt sd.rows0 k).2.val, fun k => (headRowAt sd.rows1 k).2.val),
          ⟨hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, fun k hk => hsf.2.2.2.2 k hk⟩,
          fun s k hk => by cases s; exact (hv.upper_mass_ge k hk).2; exact (hv.lower_mass_ge k hk).2,
          fun s k hk => by cases s; exact (hv.upper_deg_ge k hk).2; exact (hv.lower_deg_ge k hk).2,
          fun k hk => ⟨hv.princLo_nn k hk, hv.princLo_le k hk⟩⟩
      · obtain ⟨sd, hsd, hv⟩ := hHeads.h8_47_T sn hsn
        have hnm := headSeedNorm_of_ok (by simp) hsn hsd hv.rows0_ne hv.rows1_ne
        have hsf := mInitRows_sound_fp hsi (by decide) hsn hcap hsd hnm hinit
        refine ⟨(fun k => (headRowAt sd.rows0 k).1.val, fun k => (headRowAt sd.rows1 k).1.val,
                 fun k => (headRowAt sd.rows0 k).2.val, fun k => (headRowAt sd.rows1 k).2.val),
          ⟨hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, fun k hk => hsf.2.2.2.2 k hk⟩,
          fun s k hk => by cases s; exact (hv.upper_mass_ge k hk).2; exact (hv.lower_mass_ge k hk).2,
          fun s k hk => by cases s; exact (hv.upper_deg_ge k hk).2; exact (hv.lower_deg_ge k hk).2,
          fun k hk => ⟨hv.princLo_nn k hk, hv.princLo_le k hk⟩⟩
      · obtain ⟨sd, hsd, hv⟩ := hHeads.h8_47_F sn hsn
        have hnm := headSeedNorm_of_ok (by simp) hsn hsd hv.rows0_ne hv.rows1_ne
        have hsf := mInitRows_sound_fp hsi (by decide) hsn hcap hsd hnm hinit
        refine ⟨(fun k => (headRowAt sd.rows0 k).1.val, fun k => (headRowAt sd.rows1 k).1.val,
                 fun k => (headRowAt sd.rows0 k).2.val, fun k => (headRowAt sd.rows1 k).2.val),
          ⟨hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, fun k hk => hsf.2.2.2.2 k hk⟩,
          fun s k hk => by cases s; exact (hv.upper_mass_ge k hk).2; exact (hv.lower_mass_ge k hk).2,
          fun s k hk => by cases s; exact (hv.upper_deg_ge k hk).2; exact (hv.lower_deg_ge k hk).2,
          fun k hk => ⟨hv.princLo_nn k hk, hv.princLo_le k hk⟩⟩
      · obtain ⟨sd, hsd, hv⟩ := hHeads.h8_19_F sn hsn
        have hnm := headSeedNorm_of_ok (by simp) hsn hsd hv.rows0_ne hv.rows1_ne
        have hsf := mInitRows_sound_fp hsi (by decide) hsn hcap hsd hnm hinit
        refine ⟨(fun k => (headRowAt sd.rows0 k).1.val, fun k => (headRowAt sd.rows1 k).1.val,
                 fun k => (headRowAt sd.rows0 k).2.val, fun k => (headRowAt sd.rows1 k).2.val),
          ⟨hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, fun k hk => hsf.2.2.2.2 k hk⟩,
          fun s k hk => by cases s; exact (hv.upper_mass_ge k hk).2; exact (hv.lower_mass_ge k hk).2,
          fun s k hk => by cases s; exact (hv.upper_deg_ge k hk).2; exact (hv.lower_deg_ge k hk).2,
          fun k hk => ⟨hv.princLo_nn k hk, hv.princLo_le k hk⟩⟩
    obtain ⟨R0, hdom0, hB0, hD0, hprinc⟩ := hinit_all
    rw [hbj_eq] at htr
    have hloop := mMomLoop_sound hGRH hsi hsn hcap nBins (headBinsFor si fp) R0
      b0 b1 d0 d1 f0 f1 g0 g1 hdoms hdom0 htr
    have hdp := momDp_sound si fp prim σ maxCap (headBinsFor si fp) (swBinList si)
      (momCoeffR si maxCap sn) R0 nBins
      (fun j _ _ => swBinList_nodup si j)
      (fun i j hi1 _ hj1 _ hne => swBinList_disjoint hsi (by lia) (by lia) hne)
      (fun j hj1 _ => swBinList_disjoint_headBlock hsi hj1)
      hloop.2 hB0 hD0
    refine ⟨hsi, hsn, hcap, hloop.1.1, hloop.1.2.2.1, fun k hk1 hkm => ?_⟩
    set cut := (k - 1) / 3
    have hcut_le : cut - headBinsFor si fp ≤ nBins := by
      have : cut ≤ (maxCap - 1) / 3 := Nat.div_le_div_right (by lia)
      lia
    obtain ⟨T₁, hT_eq, hT₁⟩ := momTailR_split (swBinList si) (headBinsFor si fp)
      (cut - headBinsFor si fp) nBins hcut_le
    have hbig : ∀ x ∈ T₁, k ≤ 3 * x.2 := fun x hx => by
      have hx2 := (hT₁ x hx).1
      have : cut + 1 ≤ x.2 := by lia
      have : k - 1 < 3 * (cut + 1) := by dsimp [cut]; lia
      lia
    have hT_disj : ∀ x ∈ T₁, ∀ y ∈ swTailPrimes si fp cut, x.1 ≠ y.1 := by
      intro x hx y hy hxy
      obtain ⟨hx1, _, hxP⟩ := hT₁ x hx
      have hy_mem : y.1 ∈ ((swTailPrimes si fp cut).map Prod.fst).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      obtain ⟨j, hj1, hj2, hjP, _⟩ := momTailR_lookup_eq hsi hy_mem
      have hne : x.2 ≠ j := by lia
      exact swBinList_disjoint hsi (by lia) (by lia) hne x.1 hxP (by rw [hxy]; exact (Finset.mem_sort (· ≤ ·)).mpr hjP)
    have hH_disj : ∀ x ∈ T₁, ∀ y ∈ (headBlockFor si fp).reverse, x.1 ≠ y.1 := by
      intro x hx y hy hxy
      obtain ⟨hx1, _, hxP⟩ := hT₁ x hx
      have hy' : y.1 ∈ (headBlockFor si fp).map Prod.fst :=
        List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, rfl⟩
      rw [← hxy] at hy'
      exact swBinList_disjoint_headBlock hsi (by lia) x.1 hxP hy'
    have hM_eq : momMassR prim σ (momTailR (swBinList si) (headBinsFor si fp) nBins)
          (headBlockFor si fp).reverse false k =
        momMassR prim σ (swTailPrimes si fp cut) (headBlockFor si fp).reverse false k := by
      rw [hT_eq]; exact momMassR_drop_big prim σ T₁ _ _ k hbig hT_disj hH_disj
    have hD_eq : momDegR prim σ (momTailR (swBinList si) (headBinsFor si fp) nBins)
          (headBlockFor si fp).reverse false k =
        momDegR prim σ (swTailPrimes si fp cut) (headBlockFor si fp).reverse false k := by
      rw [hT_eq]; exact momDegR_drop_big prim σ T₁ _ _ k hbig hT_disj hH_disj
    have hdpk := hdp false k hkm
    have hlk := hloop.1.2.2.2.2 k hkm
    rw [hM_eq, hD_eq] at hdpk
    exact ⟨(hprinc k hkm).1, (hprinc k hkm).2,
      le_trans (mul_le_mul_of_nonneg_left hdpk.1 (Real.exp_pos _).le) hlk.1,
      le_trans (mul_le_mul_of_nonneg_left hdpk.2 (Real.exp_pos _).le) hlk.2.2.1⟩

/-- **Master Soundness Theorem (`swMoments_valid_of_grh`)**:
    Under `UpstreamGRHPremise` and abstract `AllSwHeadSeedsValid`, for every cell `c`, switch group
    `g`, and active moment `sn ≤ 4` across all 18 chunks (`swMomChunks`):
    1. `swGroupMomentTarget g sn |>.1` upper-bounds the exact nonprincipal conductor moment
       `momMassR prim (sn/4) T H false g.cap - swMomPrincipal si fp g.cap`,
    2. `swGroupMomentTarget g sn |>.2` upper-bounds `momDegR prim (sn/4) T H false g.cap / si`, and
    3. `swGroupMomentTarget g sn |>.2` upper-bounds the exact `log`-weighted conductor moment
       `momLogDegR prim (sn/4) T H false g.cap`. -/
theorem swMoments_valid_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hHeads : AllSwHeadSeedsValid) :
    ∀ ch ∈ swMomChunks, ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, ∀ sn ≤ 4,
      momTargetNonzero (swGroupMomentTarget g sn) = true →
      let si := c.stepInv
      let fp := c.swFoldPrime
      let prim := c.swPrimMoments
      let σ : ℝ := (sn : ℝ) / 4
      let cut := (g.cap - 1) / 3
      let T := swTailPrimes si fp cut
      let H := (headBlockFor si fp).reverse
      let tgt := swGroupMomentTarget g sn
      SciHi.MemUpper (momMassR prim σ T H false g.cap - swMomPrincipal si fp g.cap) tgt.1 ∧
      SciHi.MemUpper (momDegR prim σ T H false g.cap / (si : ℝ)) tgt.2 ∧
      SciHi.MemUpper (momLogDegR prim σ T H false g.cap) tgt.2 := by
  intro ch hch c hc g hg sn hsn hnz
  obtain ⟨t, ht, hcap1, hcap_le, hchk1, hchk2⟩ := momAll18_ok ch hch c hc g hg sn hsn hnz
  have hts := tag_traj_sound hGRH hHeads t
  rw [momTagOf_params ht] at hts
  dsimp only at hts
  obtain ⟨hsi, _, _, hwfB, hwfD, hkall⟩ := hts
  obtain ⟨hp_nn, hp_le, hB_le, hD_le⟩ := hkall g.cap hcap1 hcap_le
  have hmem := momEvalPowAt_sound hsi
    (hwfB.2 g.cap (Nat.lt_succ_of_le hcap_le))
    (hwfD.2 g.cap (Nat.lt_succ_of_le hcap_le))
    (momMassR_nonneg _ _ _ _ _)
    (momDegR_nonneg _ _ _ _ _)
    hp_nn hp_le hB_le hD_le hchk1 hchk2
  refine ⟨hmem.1, hmem.2, ⟨hmem.2.1, le_trans (momLogDegR_le_div_stepInv hsi _ _ _ _) hmem.2.2⟩⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
