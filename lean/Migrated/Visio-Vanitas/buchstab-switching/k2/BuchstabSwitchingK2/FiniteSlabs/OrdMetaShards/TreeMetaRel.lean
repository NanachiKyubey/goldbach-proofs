import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaFast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

/-- Relative-shift sparse packer: shifts each entry only relative to `base` so leaves are ~8 bytes
    instead of 131 KB, cutting kernel WHNF cache memory by ~100x. -/
def packRelFold (valFn : SparseEntry → Nat) (base : Nat) : List SparseEntry → Nat
  | [] => 0
  | e :: rest => packRelFold valFn base rest + (valFn e <<< (W * (e.lane - base)))

def packRelDC (valFn : SparseEntry → Nat) : Nat → Nat → List SparseEntry → Nat
  | 0, base, xs => packRelFold valFn base xs
  | f + 1, base, xs =>
    match xs with
    | [] => 0
    | [e] => valFn e <<< (W * (e.lane - base))
    | _ =>
      let h := xs.length / 2
      let lo := xs.take h
      let hi := xs.drop h
      let vLo := match lo with
        | [] => 0
        | e0 :: _ => packRelDC valFn f e0.lane lo <<< (W * (e0.lane - base))
      let vHi := match hi with
        | [] => 0
        | e1 :: _ => packRelDC valFn f e1.lane hi <<< (W * (e1.lane - base))
      vLo + vHi

theorem packRelFold_shift (valFn : SparseEntry → Nat) (b1 b2 : Nat) (h12 : b1 ≤ b2) :
    ∀ (xs : List SparseEntry), (∀ e ∈ xs, b2 ≤ e.lane) →
      packRelFold valFn b2 xs <<< (W * (b2 - b1)) = packRelFold valFn b1 xs
  | [], _ => by simp [packRelFold]
  | e :: rest, hge => by
    have he : b2 ≤ e.lane := hge e (List.Mem.head _)
    have ih := packRelFold_shift valFn b1 b2 h12 rest (fun x hx => hge x (List.Mem.tail _ hx))
    simp only [packRelFold, Nat.shiftLeft_eq] at ih ⊢
    rw [Nat.add_mul, ih, Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add]
    have hsub : e.lane - b2 + (b2 - b1) = e.lane - b1 := by omega
    rw [hsub]

theorem packRelFold_append (valFn : SparseEntry → Nat) (base : Nat) :
    ∀ (xs ys : List SparseEntry),
      packRelFold valFn base (xs ++ ys) = packRelFold valFn base xs + packRelFold valFn base ys
  | [], ys => by simp [packRelFold]
  | e :: xs, ys => by
    simp only [List.cons_append, packRelFold, packRelFold_append valFn base xs ys]
    omega

theorem sorted_all_ge : ∀ (lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true → ∀ e ∈ xs, lo ≤ e.lane
  | _, [], _, _, h => nomatch h
  | lo, e :: rest, hs, x, hx => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hs
    cases hx with
    | head => exact hs.1.1
    | tail _ ht =>
      have h := sorted_all_ge (e.lane + 1) rest hs.2 x ht
      omega

theorem sorted_head_le : ∀ (lo : Nat) (e0 : SparseEntry) (rest : List SparseEntry),
    isSortedLanes lo (e0 :: rest) = true → ∀ e ∈ e0 :: rest, e0.lane ≤ e.lane
  | lo, e0, rest, hs, e, he => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hs
    cases he with
    | head => exact Nat.le_refl _
    | tail _ ht =>
      have h := sorted_all_ge (e0.lane + 1) rest hs.2 e ht
      omega

theorem isSortedLanes_take : ∀ (n lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true → isSortedLanes lo (xs.take n) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, lo, e :: rest, hs => by
    simp only [List.take_succ_cons, isSortedLanes, Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, isSortedLanes_take n (e.lane + 1) rest hs.2⟩

theorem isSortedLanes_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (ys : List SparseEntry), isSortedLanes b ys = true → isSortedLanes a ys = true
  | [], _ => rfl
  | y :: yt, hy => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hy ⊢
    exact ⟨⟨by omega, hy.1.2⟩, hy.2⟩

theorem isSortedLanes_drop : ∀ (n lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true → isSortedLanes lo (xs.drop n) = true
  | 0, _, _, hs => hs
  | _ + 1, _, [], _ => rfl
  | n + 1, lo, e :: rest, hs => by
    simp only [List.drop_succ_cons]
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hs
    exact isSortedLanes_drop n lo rest (isSortedLanes_mono (by omega) rest hs.2)

theorem packRelDC_eq_fold (valFn : SparseEntry → Nat) :
    ∀ (f base : Nat) (xs : List SparseEntry),
      isSortedLanes base xs = true → packRelDC valFn f base xs = packRelFold valFn base xs
  | 0, _, _, _ => rfl
  | f + 1, base, xs, hs => by
    cases xs with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => simp [packRelDC, packRelFold]
      | cons b rest =>
        unfold packRelDC
        dsimp only
        have hslo : isSortedLanes base ((a :: b :: rest).take ((a :: b :: rest).length / 2)) = true :=
          isSortedLanes_take _ base _ hs
        have hshi : isSortedLanes base ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) = true :=
          isSortedLanes_drop _ base _ hs
        have hlo_eq : (match (a :: b :: rest).take ((a :: b :: rest).length / 2) with
            | [] => 0
            | e0 :: _ => packRelDC valFn f e0.lane ((a :: b :: rest).take ((a :: b :: rest).length / 2)) <<< (W * (e0.lane - base))) =
            packRelFold valFn base ((a :: b :: rest).take ((a :: b :: rest).length / 2)) := by
          cases hlo : (a :: b :: rest).take ((a :: b :: rest).length / 2) with
          | nil => rfl
          | cons e0 tl0 =>
            rw [hlo] at hslo
            have he0 : base ≤ e0.lane := sorted_all_ge base (e0 :: tl0) hslo e0 (List.Mem.head _)
            have hs0 : isSortedLanes e0.lane (e0 :: tl0) = true := by
              simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hslo ⊢
              exact ⟨⟨Nat.le_refl _, hslo.1.2⟩, hslo.2⟩
            dsimp only
            rw [packRelDC_eq_fold valFn f e0.lane (e0 :: tl0) hs0]
            exact packRelFold_shift valFn base e0.lane he0 (e0 :: tl0) (sorted_head_le base e0 tl0 hslo)
        have hhi_eq : (match (a :: b :: rest).drop ((a :: b :: rest).length / 2) with
            | [] => 0
            | e1 :: _ => packRelDC valFn f e1.lane ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) <<< (W * (e1.lane - base))) =
            packRelFold valFn base ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) := by
          cases hhi : (a :: b :: rest).drop ((a :: b :: rest).length / 2) with
          | nil => rfl
          | cons e1 tl1 =>
            rw [hhi] at hshi
            have he1 : base ≤ e1.lane := sorted_all_ge base (e1 :: tl1) hshi e1 (List.Mem.head _)
            have hs1 : isSortedLanes e1.lane (e1 :: tl1) = true := by
              simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hshi ⊢
              exact ⟨⟨Nat.le_refl _, hshi.1.2⟩, hshi.2⟩
            dsimp only
            rw [packRelDC_eq_fold valFn f e1.lane (e1 :: tl1) hs1]
            exact packRelFold_shift valFn base e1.lane he1 (e1 :: tl1) (sorted_head_le base e1 tl1 hshi)
        rw [hlo_eq, hhi_eq, ← packRelFold_append, List.take_append_drop]

theorem packRelFold_zero_eq_packSparseFold : ∀ (xs : List SparseEntry),
    packRelFold (fun e => posPart e.val) 0 xs = (packSparseFold xs).1 ∧
    packRelFold (fun e => negPart e.val) 0 xs = (packSparseFold xs).2.1 ∧
    packRelFold (fun _ => 1) 0 xs = (packSparseFold xs).2.2
  | [] => ⟨rfl, rfl, rfl⟩
  | e :: rest => by
    obtain ⟨h1, h2, h3⟩ := packRelFold_zero_eq_packSparseFold rest
    simp only [packRelFold, packSparseFold, Nat.sub_zero]
    exact ⟨by rw [h1], by rw [h2], by rw [h3]⟩

def addBranchRel (st : PState) (bd : BranchData) : PState :=
  ⟨st.cnt + bd.cnt, st.rejW + bd.rejW, st.rejCnt + bd.rejCnt,
   st.maxAbs + maxAbsSparse bd.xs,
   st.posVec + packRelDC (fun e => posPart e.val) 10 0 bd.xs,
   st.negVec + packRelDC (fun e => negPart e.val) 10 0 bd.xs,
   st.presBit ||| packRelDC (fun _ => 1) 10 0 bd.xs⟩

theorem addBranchRel_eq {st : PState} {bd : BranchData} (hs : isSortedLanes 0 bd.xs = true) :
    addBranchRel st bd = st.addBranch bd := by
  obtain ⟨h1, h2, h3⟩ := packRelFold_zero_eq_packSparseFold bd.xs
  unfold addBranchRel PState.addBranch
  rw [packSparseDC_eq_fold 10 bd.xs,
      packRelDC_eq_fold (fun e => posPart e.val) 10 0 bd.xs hs,
      packRelDC_eq_fold (fun e => negPart e.val) 10 0 bd.xs hs,
      packRelDC_eq_fold (fun _ => 1) 10 0 bd.xs hs,
      h1, h2, h3]

def checkPlanRel (st : PState) : PlanTree → Bool
  | .done => true
  | .check aM lA pM lP rejW rejCnt next =>
    checkPackedMomentsFast st.cnt st.maxAbs st.posVec st.negVec st.presBit aM lA pM lP &&
    (st.rejW == rejW) && (st.rejCnt == rejCnt) &&
    checkPlanRel st next
  | .push _ _ bd sub next =>
    Nat.blt ((st.rejCnt + bd.rejCnt) * OrdS18.toNat) (2 ^ RW) &&
    checkPlanRel (addBranchRel st bd) sub &&
    checkPlanRel st next

theorem checkPlanRel_eq : ∀ (pt : PlanTree) (st : PState),
    PlanBranchesValid lt6548 pt → checkPlanRel st pt = checkPlanTree rev4Fast st pt
  | .done, _, _ => rfl
  | .check aM lA pM lP rejW rejCnt next, st, hbr => by
    simp only [checkPlanRel, checkPlanTree, checkPackedMomentsFast_eq, checkPlanRel_eq next st hbr]
  | .push j subs bd sub next, st, hbr => by
    have hab : addBranchRel st bd = st.addBranch bd := addBranchRel_eq hbr.1.2.2
    simp only [checkPlanRel, checkPlanTree, hab, checkPlanRel_eq sub (st.addBranch bd) hbr.2.1,
               checkPlanRel_eq next st hbr.2.2]

theorem checkPlanRel_sound {pt : PlanTree}
    (hbr : PlanBranchesValid lt6548 pt)
    (hchk : checkPlanRel PState.rootInit pt = true) :
    PlanBoundsHold [] pt :=
  checkPlanTree_sound lt6548_wf lt6548_rSum lt6548_lgSum lt6548_rlSum rev4Fast_eq
    pt [] PState.rootInit (pStateMatches_root lt6548_unique lt6548_lookup0) hbr
    (checkPlanRel_eq pt PState.rootInit hbr ▸ hchk)

end BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore
