import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStrips
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Assemble the per-cell mass bounds from a sharp centre estimate and the verified family guards. -/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private lemma tm_bleInt_eq {a b : ℤ} : bleInt a b = true ↔ a ≤ b := by
  exact bleInt_iff

private lemma tm_ratEq_of_val {x y : RatQ} (hx : x.WF) (hy : y.WF) (h : x.val = y.val) :
    ratEq x y = true := by
  unfold ratEq
  rw [beq_iff_eq]
  unfold RatQ.val at h
  have hx' : (x.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hx).ne'
  have hy' : (y.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hy).ne'
  have heq : (x.num : ℝ) * (y.den : ℝ) = (y.num : ℝ) * (x.den : ℝ) := by
    have hmul := congrArg (fun t => t * ((x.den : ℝ) * (y.den : ℝ))) h
    field_simp [hx', hy'] at hmul
    linarith
  have hcast : ((x.num * (y.den : ℤ) : ℤ) : ℝ) = ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
    push_cast; exact heq
  exact Int.cast_injective hcast

private lemma tm_maxSwBinOf_pos {s : ℕ} (h : maxSwBinOf s ≠ 0) : 0 < s := by
  by_contra h0
  have hs : s = 0 := by lia
  subst hs
  simp [maxSwBinOf] at h

private lemma mem_pairsOfFW_of_mem : ∀ {l : List FamilyWitness}, l.length % 2 = 0 →
    ∀ f ∈ l, ∃ pr ∈ pairsOfFW l, f = pr.1 ∨ f = pr.2
  | [], _, _, hf => nomatch hf
  | [_], hlen, _, _ => by simp at hlen
  | a :: b :: rest, hlen, f, hf => by
    have hrest : rest.length % 2 = 0 := by simp at hlen; lia
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact ⟨(f, b), by simp [pairsOfFW], Or.inl rfl⟩
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact ⟨(a, f), by simp [pairsOfFW], Or.inr rfl⟩
      · obtain ⟨pr, hpr, hor⟩ := mem_pairsOfFW_of_mem hrest f hf2
        exact ⟨pr, List.mem_cons_of_mem (a, b) hpr, hor⟩

private lemma goPairs_qHi_le_10000 (k : ℕ) (yQ : RatQ) :
    ∀ (ps : List (FamilyWitness × FamilyWitness)) (hasOne : Bool) (prevHi : RatQ) (hasZero : Bool),
      checkGroupDisjointAndBnd.goPairs k yQ (RatQ.ofNat 10000) ps hasOne prevHi hasZero = true →
      ∀ pr ∈ ps, ∀ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) →
        RatQ.le sp.qHi (RatQ.ofNat 10000) = true := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ h; exact nomatch h
  | cons p rest ih =>
    intro hasOne prevHi hasZero hgo pr hpr sp mp hget
    rcases p with ⟨f0, f1⟩
    rw [checkGroupDisjointAndBnd.goPairs.eq_def] at hgo
    cases hq0 : (qrTreeOfChunk k).get (fwQrIdx f0) with
    | none => simp [hq0] at hgo
    | some qv =>
      cases hw0 : envLookupBMax k (fwSWinIdx f0) with
      | none => simp [hq0, hw0] at hgo
      | some w0v =>
        cases hw1 : envLookupBMax k (fwSWinIdx f1) with
        | none => simp [hq0, hw0, hw1] at hgo
        | some w1v =>
          simp only [hq0, hw0, hw1] at hgo
          set okBnd := RatQ.le qv.1.qHi (RatQ.ofNat 10000) &&
            RatQ.le qv.1.rHi (RatQ.ofNat 10000) &&
            RatQ.le (w0v.1.2.2.1.add w0v.1.2.2.2.2) (RatQ.ofNat 10000) &&
            RatQ.le w1v.1.2.1 (RatQ.ofNat 10000)
          have hok : okBnd = true := by
            cases h1 : okBnd
            · simp [h1] at hgo
            · rfl
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
          rcases List.mem_cons.mp hpr with rfl | hmem
          · have hqv : qv = (sp, mp) := Option.some.inj (hq0.symm.trans hget)
            simp only [okBnd, hqv, Bool.and_eq_true] at hok
            exact hok.1.1.1
          · by_cases hZ : ratEq qv.1.qLo yQ = true
            · simp only [hZ] at hgo
              cases hh : hasZero
              · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hgo
                exact ih hasOne prevHi true hgo pr hmem sp mp hget
              · simp [hh] at hgo
            · simp only [hZ] at hgo
              by_cases hbad : (hasOne && !RatQ.le prevHi qv.1.qLo) = true
              · simp [hbad] at hgo
              · simp only [hbad] at hgo
                exact ih true qv.1.qHi hasZero hgo pr hmem sp mp hget

private lemma groupQSpan_wf_of_pairs {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    (hsi : 0 < c.stepInv)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true) :
    let span := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    span.1 = true →
      span.2.1.WF ∧ span.2.2.1.WF ∧
      ((⟨c.zBin, c.stepInv⟩ : RatQ).val) ≤ span.2.1.val ∧
      span.2.1.val ≤ span.2.2.1.val ∧
      span.2.2.1.val ≤ ((⟨c.yBin, c.stepInv⟩ : RatQ).val) := by
  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  set yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hinv : ∀ (l : List (FamilyWitness × FamilyWitness))
      (ho : Bool) (lo hi : RatQ) (iZ ok : Bool),
      (ho = true → lo.WF ∧ hi.WF ∧ zQ.val ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ yQ.val) →
      (∀ pr ∈ l, ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
        sp.qLo.WF ∧ sp.qHi.WF ∧
        (ratEq sp.qLo yQ = false → zQ.val ≤ sp.qLo.val ∧ sp.qLo.val ≤ sp.qHi.val ∧ sp.qHi.val ≤ yQ.val)) →
      let res := groupQSpan.go k yQ l ho lo hi iZ ok
      res.1 = true →
        res.2.1.WF ∧ res.2.2.1.WF ∧ zQ.val ≤ res.2.1.val ∧ res.2.1.val ≤ res.2.2.1.val ∧ res.2.2.1.val ≤ yQ.val := by
    intro l
    induction l with
    | nil =>
      intro ho lo hi iZ ok hbase _ res hr
      dsimp only [res] at hr ⊢
      rw [groupQSpan.go.eq_def] at hr ⊢
      exact hbase hr
    | cons p rest ihl =>
      intro ho lo hi iZ ok hbase hall res hr
      obtain ⟨sp, mp, hg, hqL, hqH, hzy_sp⟩ := hall p (by simp)
      have hrest := fun q hq => hall q (List.mem_cons_of_mem _ hq)
      dsimp only [res] at hr ⊢
      rw [groupQSpan.go.eq_def] at hr ⊢
      simp only [hg] at hr ⊢
      by_cases hz : ratEq sp.qLo yQ = true
      · simp only [hz, ↓reduceIte] at hr ⊢
        exact ihl ho lo hi true ok hbase hrest hr
      · have hzf : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hz
        simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        obtain ⟨h1, h2, h3⟩ := hzy_sp hzf
        cases ho with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hr ⊢
          exact ihl true sp.qLo sp.qHi iZ ok (fun _ => ⟨hqL, hqH, h1, h2, h3⟩) hrest hr
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          obtain ⟨hlo_wf, hhi_wf, hz_lo, hlo_hi, hhi_y⟩ := hbase rfl
          by_cases hc : RatQ.le hi sp.qHi = true
          · simp only [hc, ↓reduceIte] at hr ⊢
            have hhi_le : hi.val ≤ sp.qHi.val := (RatQ.le_iff hhi_wf hqH).mp hc
            exact ihl true lo sp.qHi iZ _ (fun _ => ⟨hlo_wf, hqH, hz_lo, hlo_hi.trans hhi_le, h3⟩) hrest hr
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            exact ihl true lo hi iZ _ hbase hrest hr
  refine hinv (pairsOfFW g.families) false ⟨0, 1⟩ ⟨0, 1⟩ false true
    (fun h => False.elim (Bool.false_ne_true h)) (fun pr hpr => ?_)
  rcases pr with ⟨f0, f1⟩
  have hp := List.all_eq_true.mp hpairs (f0, f1) hpr
  have hm := mem_of_mem_pairsOfFW hpr
  have he0 := List.all_eq_true.mp hextra f0 hm.1
  unfold checkFamPair at hp
  cases hq0 : (qrTreeOfChunk k).get (fwQrIdx f0) with
  | none => simp [hq0] at hp
  | some p0 =>
    cases hq1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
    | none => simp [hq0, hq1] at hp
    | some p1 =>
      rcases p0 with ⟨sp, mp⟩
      have hokSp := checkFamDecompExtra_okSp hq0 he0
      have hqL : sp.qLo.WF := RatQ.wf_of_isPos hokSp.1
      have hqH : sp.qHi.WF := RatQ.wf_of_isPos hokSp.2.1
      refine ⟨sp, mp, rfl, hqL, hqH, fun hzf => ?_⟩
      simp only [hq0, hq1] at hp
      simp only [← show yQ = (⟨c.yBin, c.stepInv⟩ : RatQ) from rfl] at hp
      simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hp
      split at hp
      · exact False.elim (Bool.false_ne_true hp)
      · split at hp
        · exact False.elim (Bool.false_ne_true hp)
        · cases hw0 : envLookupBMax k (fwSWinIdx f0) with
          | none => simp [hw0] at hp
          | some w0v =>
            cases hw1 : envLookupBMax k (fwSWinIdx f1) with
            | none => simp [hw0, hw1] at hp
            | some w1v =>
              simp only [hw0, hw1, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hokT⟩, _⟩, _⟩, _⟩, _⟩, _⟩
              exact ⟨(RatQ.le_iff hzQ_wf hqL).mp hokT.2.1.1,
                (RatQ.le_iff hqL hqH).mp hokT.2.1.2,
                (RatQ.le_iff hqH hyQ_wf).mp hokT.2.2⟩

private lemma checkCellValid_extract {k N : ℕ} {c : FiniteCellCert}
    (hCell : CellCheckValid inv128Val k c)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ)) :
    0 < c.stepInv ∧ 0 < c.aDen ∧ 0 < c.bDen ∧ 2 ≤ N ∧
    4283 * c.aDen ≤ 100 * c.aNum ∧ c.aNum * c.bDen ≤ c.bNum * c.aDen ∧
    4 * c.stepInv ≤ c.zBin ∧ c.zBin ≤ c.yBin ∧ 8 * c.stepInv ≤ c.yBin ∧
    c.primeLogSteps ≤ 4 ∧
    harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ) ∧
    (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) ∧
    ∀ g ∈ c.switchGroups,
      c.zBin ≤ (g.cap - 1) / 3 ∧ (g.cap - 1) / 3 < c.yBin ∧
      0 ≤ g.sieveGapHi ∧ 0 ≤ g.volumeRatioHi ∧ g.families.length % 2 = 0 ∧
      (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true := by
  obtain ⟨fsiQ, fsiR, kStart, kEnd, gMpIds, _, _, _, _, _, _, _, hFull⟩ := hCell
  unfold checkCellFull at hFull
  dsimp only at hFull
  have hcond_f : (!checkCellBasic c || !checkCellTiling k c || fsiQ % c.stepInv != 0 ||
      ((buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0)) = false := by
    cases h : (!checkCellBasic c || !checkCellTiling k c || fsiQ % c.stepInv != 0 ||
        ((buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0))
    · rfl
    · simp [h] at hFull
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hFull
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond_f
  have hBasic : checkCellBasic c = true := hcond_f.1.1.1
  unfold checkCellBasic at hBasic
  dsimp only at hBasic
  have hnz : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0) = false := by
    cases h : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0)
    · rfl
    · simp [h] at hBasic
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hBasic
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  have hsi : 0 < c.stepInv := tm_maxSwBinOf_pos hnz.1.1
  have haDen : 0 < c.aDen := Nat.pos_of_ne_zero hnz.1.2
  have hbDen : 0 < c.bDen := Nat.pos_of_ne_zero hnz.2
  rcases hBasic with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha42, hab⟩, _⟩, _⟩, hz4⟩, hzy⟩, hy8⟩, _⟩, hsteps4⟩, _⟩, _⟩, _⟩, _⟩
  have hlogN_ge : (42 : ℝ) ≤ Real.log (N : ℝ) := by
    have ha_ge : (42 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr haDen)]
      have h42' : (4283 : ℝ) * (c.aDen : ℝ) ≤ 100 * (c.aNum : ℝ) := by exact_mod_cast ha42
      have hda : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen
      linarith
    exact ha_ge.trans hlo
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hle1 : N ≤ 1 := by lia
    have hlog0 : Real.log (N : ℝ) = 0 := by interval_cases N <;> simp
    linarith
  have hH_le : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ) := by
    have h4 : harmonicSum c.primeLogSteps ≤ 4 := by
      unfold harmonicSum
      calc ∑ x ∈ Finset.Icc 1 c.primeLogSteps, (1 : ℝ) / (x : ℝ)
          ≤ ∑ _x ∈ Finset.Icc 1 c.primeLogSteps, (1 : ℝ) :=
            Finset.sum_le_sum fun x hx => by
              have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
              exact div_le_one_of_le₀ hx1 (by linarith)
        _ = (c.primeLogSteps : ℝ) := by simp
        _ ≤ 4 := by exact_mod_cast hsteps4
    linarith
  have hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hJ4R : (c.primeLogSteps : ℝ) ≤ 4 := by exact_mod_cast hsteps4
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hgo : ∀ (gs : List SwitchGroupCert) (ms : List ℕ),
      checkCellFull.goGroups k fsiQ c
        (evalCellProfs inv128Val (buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)) c fsiQ)
        gs ms = true →
      ∀ g ∈ gs, ∃ mpId : ℕ,
        checkGroupFull k fsiQ c
          (evalCellProfs inv128Val (buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)) c fsiQ)
          g mpId = true := by
    intro gs
    induction gs with
    | nil => intro _ _ _ hg; exact nomatch hg
    | cons g rest ih =>
      intro ms h g' hg'
      cases ms with
      | nil =>
        simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg' with rfl | hr
        · exact ⟨0, h.1⟩
        · exact ih [] h.2 g' hr
      | cons m ms' =>
        simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg' with rfl | hr
        · exact ⟨m, h.1⟩
        · exact ih ms' h.2 g' hr
  refine ⟨hsi, haDen, hbDen, hN2, ha42, hab, hz4, hzy, hy8, hsteps4, hH_le, hK, fun g hg => ?_⟩
  obtain ⟨mpId, hGrp⟩ := hgo c.switchGroups gMpIds hFull g hg
  unfold checkGroupFull at hGrp
  dsimp only at hGrp
  set okG := (decide (1 ≤ g.cap) && decide (c.zBin ≤ (g.cap - 1) / 3) &&
    decide ((g.cap - 1) / 3 < c.yBin) && decide (3 * ((g.cap - 1) / 3) < g.cap) &&
    decide (16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64) &&
    decide ((g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv) &&
    bleInt 0 g.sieveGapHi && bleInt 0 g.smoothedMassHi &&
    bleInt 0 g.volumeRatioHi && bleInt 0 g.endHi &&
    (g.families.length % 2 == 0))
  have hokG : okG = true := by
    cases h : okG
    · simp [h] at hGrp
    · rfl
  simp only [hokG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hGrp
  set mp := missPrimesById mpId
  have h3c : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
      !checkMissConsec c.zBin c.stepInv mp) = false := by
    cases h : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
        !checkMissConsec c.zBin c.stepInv mp)
    · rfl
    · simp [h] at hGrp
  simp only [h3c, Bool.false_eq_true, ↓reduceIte] at hGrp
  have hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true := by
    cases h : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2)
    · simp [h] at hGrp
    · rfl
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, tm_bleInt_eq, beq_iff_eq] at hokG
  rcases hokG with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hcut_z⟩, hcut_y⟩, _⟩, _⟩, _⟩, hgap_nn⟩, _⟩, hvr_nn⟩, _⟩, heven_len⟩
  exact ⟨hcut_z, hcut_y, hgap_nn, hvr_nn, heven_len, hpairs⟩

/-- The centre bound consumed by the family decomposition. -/
def GroupCentreEstimate (k N : ℕ) (c : FiniteCellCert) : Prop :=
  ∀ {g : SwitchGroupCert} {fsiQ fsiR kStart kEnd : ℕ} {ctr18 : ℤ},
    2 ≤ N → 0 < c.stepInv → 0 < c.aDen → 0 < c.bDen →
    0 < fsiQ → 0 < fsiR → fsiQ ∣ 128 → fsiR ∣ 128 →
    c.stepInv ∣ fsiQ → c.stepInv ∣ fsiR → 8 * fsiR + 1 ≤ kStart →
    kStart ≤ 5000 * fsiR + 1 → kStart ≤ kEnd → kEnd ≤ 10000 * fsiR →
    profileYBounds c fsiR kStart kEnd →
    4283 * c.aDen ≤ 100 * c.aNum → c.aNum * c.bDen ≤ c.bNum * c.aDen →
    c.bNum ≤ 10000 * c.bDen → 4 * c.stepInv ≤ c.zBin → c.zBin ≤ c.yBin →
    8 * c.stepInv ≤ c.yBin → c.zBin ≤ (g.cap - 1) / 3 → (g.cap - 1) / 3 < c.yBin →
    c.primeLogSteps ≤ 4 → (c.mode = .quad → c.primeLogSteps = 4) →
    (c.aNum : ℝ) / c.aDen ≤ Real.log N → Real.log N ≤ (c.bNum : ℝ) / c.bDen →
    harmonicSum c.primeLogSteps ≤ Real.log N → (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log N →
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let span := groupQSpan k yQ g
    span.2.2.2.2 = true →
    (span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ zQ.val ≤ span.2.1.val ∧
      span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ yQ.val) →
    (let rt' := buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)
          let profs' := evalCellProfs inv128Val rt' c fsiQ
          let span' := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
          let yf' := (c.yBin * fsiQ) / c.stepInv
          let (fq', lq') := if !span'.1 then (0, 0) else
            ((span'.2.1.num.toNat * fsiQ) / span'.2.1.den,
             min yf' ((span'.2.2.1.num.toNat * fsiQ + span'.2.2.1.den - 1) / span'.2.2.1.den))
          let cutF' := (((g.cap - 1) / 3) * fsiQ) / c.stepInv
          groupCentreFromProfsRounded c profs' fsiQ fq' lq' cutF' span'.2.2.2.1 = (true, ctr18)) →
    0 ≤ ctr18 ∧ groupSharpCentreMass k c g N
      (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / c.stepInv)) ≤
      ((ctr18 : ℝ) / (SW18 : ℝ)) *
        Real.exp (2 * (match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000))

/-- The sharp centre estimate suffices for both required group bounds. -/
theorem checkCellFull_smoothed_of_centre
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (k : ℕ) (c : FiniteCellCert) (N : ℕ) (centreBound : GroupCentreEstimate k N c)
    (_hk1 : 1 ≤ k) (_hk18 : k ≤ 18)
    (hCell : CellCheckValid inv128Val k c)
    (hF1 : CellSmoothedF1RoundedValid inv128Val k c)
    (hDisj : checkCellDisjointAndBnd k c = true)
    (hExtra : checkCellDecompExtra k c = true)
    (_heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ)) :
    ∀ g ∈ c.switchGroups,
      GroupSmoothedMassHyp k c g N
        ((g.volumeRatioHi : ℝ) / (SCALE : ℝ))
        ((g.sieveGapHi : ℝ) / (SCALE : ℝ)) := by
  obtain ⟨hsi, haDen, hbDen, hN2, ha42, hab, hz4, hzy, hy8, hsteps4, hH, hK, hGrpAll⟩ :=
    checkCellValid_extract hCell hlo
  obtain ⟨hGuards, fsiQ, fsiR, kStart, kEnd, hfsiQ, hfsiR, hq128, hr128, hdivQ, hdivR, hkStart, hkStartHi, hkLe, hkEnd, hyBounds, hF1Full⟩ := hF1
  have hGuards' := hGuards
  unfold checkCellGuardsF1 at hGuards'
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hGuards'
  obtain ⟨⟨hquad4_raw, hb10k⟩, hDbl8All⟩ := hGuards'
  have hquad4 : c.mode = .quad → c.primeLogSteps = 4 := fun hq => by
    rcases hquad4_raw with hne | heq
    · exact absurd hq hne
    · exact heq
  have hF1Groups : c.switchGroups.all (checkGroupF1Rounded k fsiQ c
      (evalCellProfs inv128Val (buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)) c fsiQ)) = true := by
    unfold checkCellF1RoundedFull at hF1Full
    have hqMod : (fsiQ % c.stepInv != 0) = false := by
      simp [bne, Nat.mod_eq_zero_of_dvd hdivQ]
    have hrMod : ((buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0) = false := by
      have hrf : (buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)).fsiR = fsiR := rfl
      simp [hrf, bne, Nat.mod_eq_zero_of_dvd hdivR]
    simp only [hGuards, hqMod, hrMod, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hF1Full
    exact hF1Full
  have hExtraGroups : c.switchGroups.all (checkGroupDecompExtra k c) = true := by
    unfold checkCellDecompExtra at hExtra
    exact (Bool.and_eq_true _ _ |>.mp hExtra).2
  intro g hg
  obtain ⟨hcut_z, hcut_y, hgap_nn, hvr_nn, heven_len, hpairs⟩ := hGrpAll g hg
  have hF1_g : checkGroupF1Rounded k fsiQ c
      (evalCellProfs inv128Val (buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)) c fsiQ) g = true :=
    List.all_eq_true.mp hF1Groups g hg
  have hDisj_g : checkGroupDisjointAndBnd k c g = true :=
    List.all_eq_true.mp hDisj g hg
  have hExtra_g : checkGroupDecompExtra k c g = true :=
    List.all_eq_true.mp hExtraGroups g hg
  have hDbl8_g := List.all_eq_true.mp hDbl8All g hg
  refine ⟨?_, ?_⟩
  · -- `core_le`: `evalCellProfs_groupCentreFromProfsRounded_sound` → `groupSmoothedMass18WithF1_sound` → `tm_le18ScaleHi_sound`
    unfold checkGroupF1Rounded at hF1_g
    dsimp only at hF1_g
    set span := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    have hspan_ok : span.2.2.2.2 = true := by
      cases hs : span.2.2.2.2
      · simp [hs] at hF1_g
      · rfl
    simp only [hspan_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF1_g
    set rt := buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)
    set profs := evalCellProfs inv128Val rt c fsiQ
    set yf := (c.yBin * fsiQ) / c.stepInv
    set fq := if !span.1 then 0 else (span.2.1.num.toNat * fsiQ) / span.2.1.den
    set lq := if !span.1 then 0 else
      min yf ((span.2.2.1.num.toNat * fsiQ + span.2.2.1.den - 1) / span.2.2.1.den)
    set cutF := (((g.cap - 1) / 3) * fsiQ) / c.stepInv
    have hfq_lq : (if !span.1 then (0, 0) else
        ((span.2.1.num.toNat * fsiQ) / span.2.1.den,
         min yf ((span.2.2.1.num.toNat * fsiQ + span.2.2.1.den - 1) / span.2.2.1.den))) = (fq, lq) := by
      cases hs : span.1 <;> simp [fq, lq, hs]
    rw [hfq_lq] at hF1_g
    dsimp only at hF1_g
    cases hgc : groupCentreFromProfsRounded c profs fsiQ fq lq cutF span.2.2.2.1 with
    | mk okC ctr18 =>
      rw [hgc] at hF1_g
      dsimp only at hF1_g
      rw [Bool.and_eq_true] at hF1_g
      obtain ⟨rfl, hle_sm⟩ := hF1_g
      have hctr_spec :
          let rt' := buildRTable inv128Val fsiR kStart kEnd (c.mode == .linear)
          let profs' := evalCellProfs inv128Val rt' c fsiQ
          let span' := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
          let yf' := (c.yBin * fsiQ) / c.stepInv
          let (fq', lq') := if !span'.1 then (0, 0) else
            ((span'.2.1.num.toNat * fsiQ) / span'.2.1.den,
             min yf' ((span'.2.2.1.num.toNat * fsiQ + span'.2.2.1.den - 1) / span'.2.2.1.den))
          let cutF' := (((g.cap - 1) / 3) * fsiQ) / c.stepInv
          groupCentreFromProfsRounded c profs' fsiQ fq' lq' cutF' span'.2.2.2.1 = (true, ctr18) := by
        dsimp only
        rw [hfq_lq]
        exact hgc
      obtain ⟨hctr_nn, hctr_le⟩ := centreBound
        hN2 hsi haDen hbDen hfsiQ hfsiR hq128 hr128 hdivQ hdivR hkStart hkStartHi hkLe hkEnd hyBounds
        ha42 hab hb10k hz4 hzy hy8 hcut_z hcut_y hsteps4 hquad4 hlo hhi hH hK
        hspan_ok (groupQSpan_wf_of_pairs hsi hpairs hExtra_g) hctr_spec
      have hcore := groupSmoothedMass18WithF1_sound hGRH hN2 hsi hbDen hz4 hzy hy8
        hcut_z hcut_y heven_len hhi hH hK hpairs hExtra_g hDisj_g hctr_nn hctr_le
      exact hcore.trans (tm_le18ScaleHi_sound hle_sm)
  · -- `dbl_extra_le`: extract `.double` witness from `pairsOfFW g.families` and invoke `dblMiddleRampMass18_extra_le`
    intro _ f hf fd qi rIdx sIdx exHi hfeq sp mp hqr
    subst hfeq
    set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    set yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    set cutQ : RatQ := ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩
    have hzQ_wf : zQ.WF := hsi
    have hyQ_wf : yQ.WF := hsi
    have hcutQ_wf : cutQ.WF := hsi
    -- Unpack `checkFamDecompExtra` on `f` (`sp` positivity + `rIdx`/`sIdx` window WF & cut lower bound)
    have hEx_f : checkFamDecompExtra k yQ cutQ g (.double fd qi rIdx sIdx exHi) = true :=
      List.all_eq_true.mp hExtra_g _ hf
    have hsp_ok := checkFamDecompExtra_okSp (f := .double fd qi rIdx sIdx exHi) hqr hEx_f
    have hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧
        sp.rHi.isPos = true ∧ sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true :=
      ⟨hsp_ok.1, hsp_ok.2.1, hsp_ok.2.2.1, hsp_ok.2.2.2.1, hsp_ok.2.2.2.2.1, hsp_ok.2.2.2.2.2.1⟩
    have hsp_qLo_wf : sp.qLo.WF := RatQ.wf_of_isPos hsp_pos.1
    have hsp_qHi_wf : sp.qHi.WF := RatQ.wf_of_isPos hsp_pos.2.1
    have hsp_rLo_wf : sp.rLo.WF := RatQ.wf_of_isPos hsp_pos.2.2.1
    have hsp_rHi_wf : sp.rHi.WF := RatQ.wf_of_isPos hsp_pos.2.2.2.1
    have hsp_tr_wf : sp.trans.WF := RatQ.wf_of_isNonneg hsp_pos.2.2.2.2.1
    have hcutR_chk : checkEnvCutLo k rIdx cutQ = true := by
      unfold checkFamDecompExtra at hEx_f
      simp only [fwQrIdx, hqr, Bool.and_eq_true] at hEx_f
      exact hEx_f.1.1.1.2
    have hcutS_chk : checkEnvCutLo k sIdx cutQ = true :=
      checkFamDecompExtra_sWin (f := .double fd qi rIdx sIdx exHi) hEx_f
    obtain ⟨wR, ciR, mdR, hwR_get⟩ : ∃ wR ciR mdR, envLookupBMax k rIdx = some (wR, ciR, mdR) := by
      unfold checkEnvCutLo at hcutR_chk
      cases h : envLookupBMax k rIdx with
      | none => simp [h] at hcutR_chk
      | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
    obtain ⟨wS, ciS, mdS, hwS_get⟩ : ∃ wS ciS mdS, envLookupBMax k sIdx = some (wS, ciS, mdS) := by
      unfold checkEnvCutLo at hcutS_chk
      cases h : envLookupBMax k sIdx with
      | none => simp [h] at hcutS_chk
      | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
    have hwR_ex := checkEnvCutLo_spec hcutQ_wf hwR_get hcutR_chk
    have hwS_ex := checkEnvCutLo_spec hcutQ_wf hwS_get hcutS_chk
    have hwR_wf : wR.2.1.WF ∧ wR.2.2.1.WF ∧ wR.2.2.2.1.WF ∧ wR.2.2.2.2.WF :=
      ⟨hwR_ex.2.1, hwR_ex.2.2.1, hwR_ex.2.2.2.1, hwR_ex.2.2.2.2.1⟩
    have hwS_wf : wS.2.1.WF ∧ wS.2.2.1.WF ∧ wS.2.2.2.1.WF ∧ wS.2.2.2.2.WF :=
      ⟨hwS_ex.2.1, hwS_ex.2.2.1, hwS_ex.2.2.2.1, hwS_ex.2.2.2.2.1⟩
    have hrLo_sub_ge : (4 : ℝ) ≤ (wR.2.1.sub wR.2.2.2.1).val := by
      rw [RatQ.sub_val hwR_wf.1 hwR_wf.2.2.1]
      have hz4R : (4 : ℝ) ≤ zQ.val := by
        dsimp [zQ]; unfold RatQ.val; dsimp only
        rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
      have hz_cut : zQ.val ≤ cutQ.val := by
        dsimp [zQ, cutQ]; unfold RatQ.val; dsimp only
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcut_z) (Nat.cast_nonneg _)
      linarith [hwR_ex.2.2.2.2.2]
    have hfl8 : (8 : ℝ) ≤ (wS.2.1.sub wS.2.2.2.1).val := by
      have h8 := List.all_eq_true.mp hDbl8_g _ hf
      simp only [hwS_get] at h8
      have h8R := (RatQ.le_iff (RatQ.ofNat_wf 8) (RatQ.sub_wf wS.2.1 wS.2.2.2.1)).mp h8
      simpa [RatQ.ofNat, RatQ.val] using h8R
    have hDisj_g' := hDisj_g
    unfold checkGroupDisjointAndBnd at hDisj_g'
    rw [Bool.and_eq_true] at hDisj_g'
    obtain ⟨hgoPairs, hokDbl⟩ := hDisj_g'
    have hrHi_add_le : (wR.2.2.1.add wR.2.2.2.2).val ≤ 10000 := by
      have h10k := List.all_eq_true.mp hokDbl _ hf
      simp only [hwR_get] at h10k
      have h10kR := (RatQ.le_iff (RatQ.add_wf wR.2.2.1 wR.2.2.2.2) (RatQ.ofNat_wf 10000)).mp h10k
      simpa [RatQ.ofNat, RatQ.val] using h10kR
    -- Locate the pair `pr ∈ pairsOfFW g.families` containing `f`, and unpack `checkFamPair` + `checkFamVariant`
    obtain ⟨⟨f0, f1⟩, hpr, hor⟩ := mem_pairsOfFW_of_mem heven_len _ hf
    have hp := List.all_eq_true.mp hpairs (f0, f1) hpr
    have hm := mem_of_mem_pairsOfFW hpr
    have hEx0 := List.all_eq_true.mp hExtra_g f0 hm.1
    unfold checkFamPair at hp
    cases hq0 : (qrTreeOfChunk k).get (fwQrIdx f0) with
    | none => simp [hq0] at hp
    | some p0 =>
      cases hq1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
      | none => simp [hq0, hq1] at hp
      | some p1 =>
        rcases p0 with ⟨sp0, mp0⟩
        rcases p1 with ⟨sp1, mp1⟩
        simp only [hq0, hq1] at hp
        have hspEq : spEq sp0 sp1 = true := by
          cases h : spEq sp0 sp1
          · simp [h] at hp
          · rfl
        simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        simp only [← show yQ = (⟨c.yBin, c.stepInv⟩ : RatQ) from rfl] at hp
        have hfd_chk : (fwFacDen f0 != (if ratEq sp0.qLo yQ then 6 else 4) ||
            fwFacDen f1 != 2) = false := by
          cases h : (fwFacDen f0 != (if ratEq sp0.qLo yQ then 6 else 4) || fwFacDen f1 != 2)
          · rfl
          · simp [h] at hp
        simp only [hfd_chk, Bool.false_eq_true, ↓reduceIte] at hp
        cases hw0 : envLookupBMax k (fwSWinIdx f0) with
        | none => simp [hw0] at hp
        | some w0v =>
          cases hw1 : envLookupBMax k (fwSWinIdx f1) with
          | none => simp [hw0, hw1] at hp
          | some w1v =>
            simp only [hw0, hw1, Bool.and_eq_true] at hp
            rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hokT⟩, _⟩, _⟩, _⟩, hcv0⟩, hcv1⟩
            have hsp0_ok := checkFamDecompExtra_okSp hq0 hEx0
            have hsp0_qLo_wf : sp0.qLo.WF := RatQ.wf_of_isPos hsp0_ok.1
            have hsp0_qHi_wf : sp0.qHi.WF := RatQ.wf_of_isPos hsp0_ok.2.1
            have hsp0_rLo_wf : sp0.rLo.WF := RatQ.wf_of_isPos hsp0_ok.2.2.1
            have hsp0_rHi_wf : sp0.rHi.WF := RatQ.wf_of_isPos hsp0_ok.2.2.2.1
            have hsp0_tr_wf : sp0.trans.WF := RatQ.wf_of_isNonneg hsp0_ok.2.2.2.2.1
            have hz_le_sp0 : zQ.val ≤ sp0.qLo.val := by
              by_cases hZ : ratEq sp0.qLo yQ = true
              · have hzyR : zQ.val ≤ yQ.val := by
                  dsimp [zQ, yQ]; unfold RatQ.val; dsimp only
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_nonneg _)
                rw [ratEq_val hsp0_qLo_wf hyQ_wf hZ]; exact hzyR
              · have hZF : ratEq sp0.qLo yQ = false := Bool.eq_false_iff.mpr hZ
                have hT2 := hokT.2
                simp only [hZF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hT2
                exact (RatQ.le_iff hzQ_wf hsp0_qLo_wf).mp hT2.1.1
            have hqHi0_le : sp0.qHi.val ≤ 10000 := by
              have hle := goPairs_qHi_le_10000 k yQ (pairsOfFW g.families) false ⟨0, 1⟩ false
                hgoPairs (f0, f1) hpr sp0 mp0 hq0
              simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hsp0_qHi_wf (RatQ.ofNat_wf 10000)).mp hle
            -- Unify `f0 = f` vs `f1 = f` via `spEq sp0 sp`!
            have hvar_and_eq :
                0 < fd ∧
                sp0.qLo.val = sp.qLo.val ∧ sp0.qHi.val = sp.qHi.val ∧
                sp0.rLo.val = sp.rLo.val ∧ sp0.rHi.val = sp.rHi.val ∧
                sp0.trans.val = sp.trans.val ∧
                ∃ wS_arg, checkFamVariant k c g sp0 wS_arg (.double fd qi rIdx sIdx exHi) = true := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfd_chk
              rcases hor with heq1 | heq2
              · have hf0 : f0 = .double fd qi rIdx sIdx exHi := heq1.symm
                have hq_eq : sp0 = sp := by
                  rw [hf0] at hq0; simp only [fwQrIdx] at hq0; rw [hqr] at hq0
                  exact (Prod.mk.inj (Option.some.inj hq0)).1.symm
                subst hq_eq
                have hfd_pos : 0 < fd := by
                  have h1 := hfd_chk.1; rw [hf0] at h1; simp only [fwFacDen] at h1
                  split_ifs at h1 <;> lia
                refine ⟨hfd_pos, rfl, rfl, rfl, rfl, rfl, w0v.1, ?_⟩
                rwa [hf0] at hcv0
              · have hf1 : f1 = .double fd qi rIdx sIdx exHi := heq2.symm
                have hq_eq : sp1 = sp := by
                  rw [hf1] at hq1; simp only [fwQrIdx] at hq1; rw [hqr] at hq1
                  exact (Prod.mk.inj (Option.some.inj hq1)).1.symm
                subst hq_eq
                have hfd_pos : 0 < fd := by
                  have h2 := hfd_chk.2; rw [hf1] at h2; simp only [fwFacDen] at h2; lia
                unfold spEq at hspEq
                simp only [Bool.and_eq_true] at hspEq
                rcases hspEq with ⟨⟨⟨⟨⟨hsqL, hsqH⟩, hsrL⟩, hsrH⟩, _⟩, hstr⟩
                refine ⟨hfd_pos,
                  ratEq_val hsp0_qLo_wf hsp_qLo_wf hsqL,
                  ratEq_val hsp0_qHi_wf hsp_qHi_wf hsqH,
                  ratEq_val hsp0_rLo_wf hsp_rLo_wf hsrL,
                  ratEq_val hsp0_rHi_wf hsp_rHi_wf hsrH,
                  ratEq_val hsp0_tr_wf hsp_tr_wf hstr, w1v.1, ?_⟩
                rwa [hf1] at hcv1
            obtain ⟨hfd_pos, hqLo_eq, hqHi_eq, hrLo_val_eq, hrHi_val_eq, htr_val_eq, wS_arg, hcv⟩ := hvar_and_eq
            unfold checkFamVariant at hcv
            simp only [hwR_get, Bool.and_eq_true] at hcv
            rcases hcv with ⟨⟨hokR, hex_nn⟩, hle_ex⟩
            rcases hokR with ⟨⟨⟨⟨⟨_, hwR_pos⟩, hrLo0_eq⟩, hrHi0_eq⟩, _⟩, htr0_eq⟩
            have hrLo_eq : ratEq wR.2.1 sp.rLo = true :=
              tm_ratEq_of_val hwR_wf.1 hsp_rLo_wf
                ((ratEq_val hwR_wf.1 hsp0_rLo_wf hrLo0_eq).trans hrLo_val_eq)
            have hrHi_eq : ratEq wR.2.2.1 sp.rHi = true :=
              tm_ratEq_of_val hwR_wf.2.1 hsp_rHi_wf
                ((ratEq_val hwR_wf.2.1 hsp0_rHi_wf hrHi0_eq).trans hrHi_val_eq)
            have htr_eq : if sp.trans.isPos = true then ratEq wR.2.2.2.2 sp.trans = true else True := by
              split_ifs with htrp
              · have htrp0 : sp0.trans.isPos = true := by
                  have hpos : 0 < sp0.trans.val := by rw [htr_val_eq]; exact RatQ.isPos_val htrp
                  have hnum : 0 < sp0.trans.num := by
                    unfold RatQ.val at hpos
                    have h1 : (0 : ℝ) < (sp0.trans.num : ℝ) := by
                      have hden : (0 : ℝ) < (sp0.trans.den : ℝ) := Nat.cast_pos.mpr hsp0_tr_wf
                      have := mul_pos hpos hden
                      rwa [div_mul_cancel₀ _ hden.ne'] at this
                    exact_mod_cast h1
                  exact RatQ.isPos_iff.mpr ⟨hnum, hsp0_tr_wf⟩
                simp only [htrp0, ↓reduceIte] at htr0_eq
                exact tm_ratEq_of_val hwR_wf.2.2.2 hsp_tr_wf
                  ((ratEq_val hwR_wf.2.2.2 hsp0_tr_wf htr0_eq).trans htr_val_eq)
            have hex : (exHi.toNat : ℤ) = exHi := Int.toNat_of_nonneg (bleInt_iff.mp hex_nn)
            rw [← hex] at hle_ex ⊢
            exact dblMiddleRampMass18_extra_le hGRH hN2 hsi hbDen hz4 hhi hH hK
              hqr hwR_get hwS_get hsp_pos hwR_wf hwS_wf hwR_pos hrLo_eq hrHi_eq htr_eq
              hfd_pos (hqLo_eq ▸ hz_le_sp0) (hqHi_eq ▸ hqHi0_le) hrLo_sub_ge hrHi_add_le hfl8
              hvr_nn hgap_nn hle_ex _

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
