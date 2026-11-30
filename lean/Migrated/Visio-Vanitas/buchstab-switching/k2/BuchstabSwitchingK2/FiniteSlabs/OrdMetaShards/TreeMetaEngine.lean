import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init `LaneTrie` WF, Reversed Weight Packing, Sparse DAG & `PrefixPlan` Engine (`TreeMetaEngine.lean`)

Zero-Mathlib (`Init` + `TreeMetaCore` only) executable checkers and soundness theorems connecting
depth-1 sparse evaluations `(j, k, sub)`, branch sparse merges `(j, dl)`, and `PrefixPlan` batches
directly to `checkTreeMetaEntry` in `OrdinaryCertCheck.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

open BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 5A: `checkLaneTrieWF` Soundness (`MetaWF`, `LanesUnique`, Index Alignment) -/

def checkMetaSlice : Nat → List (Nat × Int × Nat × Nat) → Bool
  | _, [] => true
  | i, (ln, lg, ph, _pr) :: rest =>
    (ln == i) &&
    (if i == 0 then lg == 0 else true) &&
    Nat.ble 1 ph &&
    bleInt 0 lg &&
    bleInt lg (13 * OrdS18) &&
    checkMetaSlice (i + 1) rest

theorem checkLaneTrieWF_go_imp : ∀ (i : Nat) (xs : List (Nat × Int × Nat × Nat)),
    checkLaneTrieWF.go i xs = true → checkMetaSlice i xs = true ∧ i + xs.length = N_LANES
  | i, [], h => by
    simp only [checkLaneTrieWF.go, beq_iff_eq] at h
    exact ⟨rfl, by simp [h]⟩
  | i, (ln, lg, ph, pr) :: rest, h => by
    simp only [checkLaneTrieWF.go, Bool.and_eq_true] at h
    obtain ⟨hs, hlen⟩ := checkLaneTrieWF_go_imp (i + 1) rest h.2
    refine ⟨?_, by simp; omega⟩
    simp only [checkMetaSlice, Bool.and_eq_true]
    exact ⟨h.1, hs⟩

theorem checkMetaSlice_append : ∀ (i : Nat) (xs ys : List (Nat × Int × Nat × Nat)),
    checkMetaSlice i (xs ++ ys) = true ↔
      checkMetaSlice i xs = true ∧ checkMetaSlice (i + xs.length) ys = true
  | i, [], ys => by simp [checkMetaSlice]
  | i, (ln, lg, ph, pr) :: xs, ys => by
    simp only [List.cons_append, checkMetaSlice, Bool.and_eq_true, List.length_cons]
    rw [checkMetaSlice_append (i + 1) xs ys]
    have hidx : i + 1 + xs.length = i + (xs.length + 1) := by omega
    rw [hidx]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem checkMetaSlice_bounds : ∀ (i : Nat) (xs : List (Nat × Int × Nat × Nat)),
    checkMetaSlice i xs = true →
    ∀ x ∈ xs, i ≤ x.1 ∧ x.1 < i + xs.length ∧ 0 < x.2.2.1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 13 * OrdS18
  | _, [], _, _, hx => nomatch hx
  | i, (ln, lg, ph, pr) :: rest, h, x, hx => by
    simp only [checkMetaSlice, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, bleInt_eq_true_iff] at h
    rcases h with ⟨⟨⟨⟨⟨hln, _⟩, hph⟩, hlg0⟩, hlg13⟩, hrest⟩
    cases hx with
    | head => exact ⟨by omega, by simp; omega, hph, hlg0, hlg13⟩
    | tail _ hmem =>
      have hr := checkMetaSlice_bounds (i + 1) rest hrest x hmem
      exact ⟨by omega, by simp; omega, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

theorem checkMetaSlice_getD : ∀ (i : Nat) (xs : List (Nat × Int × Nat × Nat)),
    checkMetaSlice i xs = true →
    ∀ k < xs.length, (xs.getD k (0, 0, 1, 1)).1 = i + k ∧
      (i + k = 0 → (xs.getD k (0, 0, 1, 1)).2.1 = 0)
  | _, [], _, _, hk => by simp at hk
  | i, (ln, lg, ph, pr) :: rest, h, 0, _ => by
    simp only [checkMetaSlice, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.getD_cons_zero, Nat.add_zero]
    refine ⟨h.1.1.1.1.1, fun hi0 => ?_⟩
    have h0 := h.1.1.1.1.2
    rw [hi0] at h0; simpa using h0
  | i, (ln, lg, ph, pr) :: rest, h, k + 1, hk => by
    simp only [checkMetaSlice, Bool.and_eq_true] at h
    simp only [List.getD_cons_succ]
    have hr := checkMetaSlice_getD (i + 1) rest h.2 k (by simp at hk; omega)
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx] at hr; exact hr

theorem allLanesIn_of_collect (P : Nat → Prop) : ∀ (lt : LaneTrie),
    (∀ x ∈ lt.collect, P x.1) → AllLanesIn P lt
  | .empty, _ => trivial
  | .node oe b0 b1, h => by
    have hcol : LaneTrie.collect (.node oe b0 b1) = oeToList oe ++ (b0.collect ++ b1.collect) := by
      unfold LaneTrie.collect oeToList
      simp only [LaneTrie.collectAux]
      rw [collectAux_eq_append b0 (LaneTrie.collectAux b1 [])]
      cases oe <;> rfl
    rw [hcol] at h
    refine ⟨?_, allLanesIn_of_collect P b0 (fun x hx => h x (List.mem_append_right _ (List.mem_append_left _ hx))),
                allLanesIn_of_collect P b1 (fun x hx => h x (List.mem_append_right _ (List.mem_append_right _ hx)))⟩
    cases oe with
    | none => trivial
    | some x => exact h x (List.mem_append_left _ (List.Mem.head _))

theorem laneTrie_wf_of_slice : ∀ (lt : LaneTrie) (i : Nat),
    checkMetaSlice i lt.collect = true → MetaWF lt ∧ LanesUnique lt
  | .empty, _, _ => ⟨trivial, trivial⟩
  | .node oe b0 b1, i, h => by
    have hcol : LaneTrie.collect (.node oe b0 b1) = oeToList oe ++ (b0.collect ++ b1.collect) := by
      unfold LaneTrie.collect oeToList
      simp only [LaneTrie.collectAux]
      rw [collectAux_eq_append b0 (LaneTrie.collectAux b1 [])]
      cases oe <;> rfl
    rw [hcol, checkMetaSlice_append, checkMetaSlice_append] at h
    rcases h with ⟨hoe, hb0, hb1⟩
    obtain ⟨hm0, hu0⟩ := laneTrie_wf_of_slice b0 (i + (oeToList oe).length) hb0
    obtain ⟨hm1, hu1⟩ := laneTrie_wf_of_slice b1 (i + (oeToList oe).length + b0.collect.length) hb1
    have hb0_b := checkMetaSlice_bounds _ _ hb0
    have hb1_b := checkMetaSlice_bounds _ _ hb1
    refine ⟨⟨?_, hm0, hm1⟩, ⟨?_, ?_, hu0, hu1⟩⟩
    · cases oe with
      | none => trivial
      | some x =>
        have hx := checkMetaSlice_bounds i [x] hoe x (List.Mem.head _)
        exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    · cases oe with
      | none => trivial
      | some x =>
        have hx := checkMetaSlice_bounds i [x] hoe x (List.Mem.head _)
        simp only [List.length_cons, List.length_nil] at hx
        have hlen1 : (oeToList (some x)).length = 1 := rfl
        have hb0_b' := checkMetaSlice_bounds (i + 1) b0.collect (by simpa [hlen1] using hb0)
        have hb1_b' := checkMetaSlice_bounds (i + 1 + b0.collect.length) b1.collect (by simpa [hlen1] using hb1)
        refine ⟨allLanesIn_of_collect _ b0 (fun y hy => by have := hb0_b' y hy; omega),
                allLanesIn_of_collect _ b1 (fun y hy => by have := hb1_b' y hy; omega)⟩
    · intro k
      by_cases hk : k < i + (oeToList oe).length + b0.collect.length
      · exact Or.inr (allLanesIn_of_collect _ b1 (fun y hy => by have := hb1_b y hy; omega))
      · exact Or.inl (allLanesIn_of_collect _ b0 (fun y hy => by have := hb0_b y hy; omega))

theorem checkLaneTrieWF_sound {lt : LaneTrie} (h : checkLaneTrieWF lt = true) :
    MetaWF lt ∧ LanesUnique lt ∧ lt.collect.length = N_LANES ∧
    (∀ k < N_LANES, (lt.collect.getD k (0, 0, 1, 1)).1 = k) ∧
    (lt.collect.getD 0 (0, 0, 1, 1)).2.1 = 0 := by
  unfold checkLaneTrieWF at h
  obtain ⟨hs, hlen⟩ := checkLaneTrieWF_go_imp 0 lt.collect h
  rw [Nat.zero_add] at hlen
  obtain ⟨hm, hu⟩ := laneTrie_wf_of_slice lt 0 hs
  have hgd := checkMetaSlice_getD 0 lt.collect hs
  refine ⟨hm, hu, hlen, fun k hk => ?_, ?_⟩
  · have := (hgd k (hlen ▸ hk)).1; omega
  · exact (hgd 0 (hlen ▸ (show 0 < N_LANES by decide))).2 rfl

/-! ## Section 5B: Divide-and-Conquer Reversed Weight Packing (`packRevDC`, `buildRev4`) -/

def packRevFold : List Nat → Nat
  | [] => 0
  | x :: xs => packRevFold xs + (x <<< (W * xs.length))

def packRevDC : Nat → List Nat → Nat
  | _, [] => 0
  | _, [x] => x
  | 0, xs => packRevFold xs
  | f + 1, xs =>
    let half := xs.length / 2
    let lo := xs.take half
    let hi := xs.drop half
    packRevDC f hi + (packRevDC f lo <<< (W * hi.length))

theorem packRevFold_append : ∀ (xs ys : List Nat),
    packRevFold (xs ++ ys) = packRevFold ys + (packRevFold xs <<< (W * ys.length))
  | [], ys => by simp [packRevFold]
  | x :: xs, ys => by
    simp only [List.cons_append, packRevFold, List.length_append]
    rw [packRevFold_append xs ys, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_add, Nat.add_comm]

theorem packRevDC_eq_fold : ∀ (fuel : Nat) (xs : List Nat), packRevDC fuel xs = packRevFold xs
  | _, [] => by simp [packRevDC, packRevFold]
  | _, [x] => by simp [packRevDC, packRevFold]
  | 0, _ :: _ :: _ => by simp [packRevDC]
  | f + 1, x :: y :: xs => by
    unfold packRevDC
    dsimp only
    rw [packRevDC_eq_fold f, packRevDC_eq_fold f, ← packRevFold_append, List.take_append_drop]

theorem packRevFold_eq_packSum : ∀ (xs : List Nat),
    packRevFold xs = packSum W xs.length (fun j => xs.getD (xs.length - 1 - j) 0)
  | [] => rfl
  | x :: xs => by
    simp only [packRevFold, List.length_cons, packSum]
    rw [packRevFold_eq_packSum xs, Nat.shiftLeft_eq]
    have h0 : xs.length + 1 - 1 - xs.length = 0 := by omega
    rw [h0, List.getD_cons_zero]
    congr 1
    refine packSum_congr (fun j hj => ?_)
    have h1 : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
    rw [h1, List.getD_cons_succ]

structure Rev4 where
  onesRev : Nat
  logHiRev : Nat
  rRev : Nat
  rLogRev : Nat

def metaLogAt (xs : List (Nat × Int × Nat × Nat)) (i : Nat) : Nat :=
  (xs.getD i (0, 0, 1, 1)).2.1.toNat

def metaRAt (xs : List (Nat × Int × Nat × Nat)) (i : Nat) : Nat :=
  let e := xs.getD i (0, 0, 1, 1)
  (e.2.2.2 * OrdS18.toNat + (e.2.2.1 - 1)) / e.2.2.1

def metaRLogAt (xs : List (Nat × Int × Nat × Nat)) (i : Nat) : Nat :=
  let r := metaRAt xs i
  let lg := metaLogAt xs i
  (r * lg + (OrdS18.toNat - 1)) / OrdS18.toNat

def buildRev4 (xs : List (Nat × Int × Nat × Nat)) : Rev4 :=
  let logs := xs.map (fun e => e.2.1.toNat)
  let rs := xs.map (fun e => (e.2.2.2 * OrdS18.toNat + (e.2.2.1 - 1)) / e.2.2.1)
  let rLogs := xs.map (fun e =>
    let r := (e.2.2.2 * OrdS18.toNat + (e.2.2.1 - 1)) / e.2.2.1
    (r * e.2.1.toNat + (OrdS18.toNat - 1)) / OrdS18.toNat)
  ⟨repLane W N_LANES 1, packRevDC 14 logs, packRevDC 14 rs, packRevDC 14 rLogs⟩

theorem list_getD_map {α β : Type} (f : α → β) (dA : α) (dB : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i dB = f (xs.getD i dA)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getD_map f dA dB xs i (by simp at hi; omega)

theorem list_take_succ_getD {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length → xs.take (k + 1) = xs.take k ++ [xs.getD k d]
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
    congr 1
    exact list_take_succ_getD d xs k (by simp at hk; omega)

theorem buildRev4_spec {xs : List (Nat × Int × Nat × Nat)} (hlen : xs.length = N_LANES) :
    let rv := buildRev4 xs
    rv.onesRev = packSum W N_LANES (fun _ => 1) ∧
    rv.logHiRev = packSum W N_LANES (fun j => metaLogAt xs (N_LANES - 1 - j)) ∧
    rv.rRev = packSum W N_LANES (fun j => metaRAt xs (N_LANES - 1 - j)) ∧
    rv.rLogRev = packSum W N_LANES (fun j => metaRLogAt xs (N_LANES - 1 - j)) := by
  unfold buildRev4
  dsimp only
  have hW : 0 < W := by decide
  refine ⟨repLane_eq_packSum W N_LANES 1 hW, ?_, ?_, ?_⟩
  · rw [packRevDC_eq_fold, packRevFold_eq_packSum, List.length_map, hlen]
    refine packSum_congr (fun j hj => ?_)
    rw [list_getD_map _ (0, 0, 1, 1) 0 xs (N_LANES - 1 - j) (by omega)]; rfl
  · rw [packRevDC_eq_fold, packRevFold_eq_packSum, List.length_map, hlen]
    refine packSum_congr (fun j hj => ?_)
    rw [list_getD_map _ (0, 0, 1, 1) 0 xs (N_LANES - 1 - j) (by omega)]; rfl
  · rw [packRevDC_eq_fold, packRevFold_eq_packSum, List.length_map, hlen]
    refine packSum_congr (fun j hj => ?_)
    rw [list_getD_map _ (0, 0, 1, 1) 0 xs (N_LANES - 1 - j) (by omega)]; rfl

theorem sumEntriesMoments_eq_sumRange {xs : List (Nat × Int × Nat × Nat)} {p q b : Nat → Nat} {nc : Nat}
    (hlen : xs.length = N_LANES)
    (hidx : ∀ k < N_LANES, (xs.getD k (0, 0, 1, 1)).1 = k)
    (hb01 : ∀ k < N_LANES, b k ≤ 1)
    (hlg0 : (xs.getD 0 (0, 0, 1, 1)).2.1 = 0) :
    let r := sumEntriesMoments OrdS18.toNat p q b nc xs
    r.sAM = sumRange N_LANES (upNatAt p q b nc) ∧
    r.sLA = sumRange N_LANES (fun i => upNatAt p q b nc i * metaLogAt xs i) ∧
    r.sPM = sumRange N_LANES (fun i => upNatAt p q b nc i * metaRAt xs i) ∧
    r.sLP = sumRange N_LANES (fun i => upNatAt p q b nc i * metaRLogAt xs i) ∧
    r.nPres = sumRange N_LANES b ∧
    r.nNz ≤ sumRange N_LANES b - b 0 := by
  have hpref : ∀ k ≤ N_LANES,
      let r := sumEntriesMoments OrdS18.toNat p q b nc (xs.take k)
      r.sAM = sumRange k (upNatAt p q b nc) ∧
      r.sLA = sumRange k (fun i => upNatAt p q b nc i * metaLogAt xs i) ∧
      r.sPM = sumRange k (fun i => upNatAt p q b nc i * metaRAt xs i) ∧
      r.sLP = sumRange k (fun i => upNatAt p q b nc i * metaRLogAt xs i) ∧
      r.nPres = sumRange k b ∧
      r.nNz ≤ sumRange k b - (if 0 < k then b 0 else 0) := by
    intro k hk
    induction k with
    | zero => simp [sumEntriesMoments, MomentSums.zero, sumRange]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
      have hlt : k < xs.length := by omega
      rw [list_take_succ_getD (0, 0, 1, 1) xs k hlt, sumEntriesMoments_append]
      simp only [MomentSums.add, sumRange]
      let e := xs.getD k (0, 0, 1, 1)
      have he1 : e.1 = k := hidx k (by omega)
      have hbk : (if b k == 1 then 1 else 0) = b k := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb01 k (by omega)) with h0 | h1'
        · simp [h0]
        · simp [h1']
      have hsing : sumEntriesMoments OrdS18.toNat p q b nc [e] =
          ⟨upNatAt p q b nc k, upNatAt p q b nc k * metaLogAt xs k,
           upNatAt p q b nc k * metaRAt xs k, upNatAt p q b nc k * metaRLogAt xs k,
           b k, if b k == 1 && !(e.2.1.toNat == 0) then 1 else 0⟩ := by
        have he_eq : e = (e.1, e.2.1, e.2.2.1, e.2.2.2) := rfl
        rw [he_eq]
        simp only [sumEntriesMoments, MomentSums.zero, Nat.zero_add, he1, hbk]
        rfl
      rw [hsing]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega, ?_⟩
      dsimp only
      cases k with
      | zero =>
        simp only [List.take_zero, sumEntriesMoments, MomentSums.zero, Nat.lt_irrefl, ↓reduceIte,
                   Nat.sub_zero, Nat.zero_lt_succ, sumRange, Nat.zero_add] at h6 ⊢
        have hz : e.2.1.toNat = 0 := by dsimp only [e]; rw [hlg0]; rfl
        rw [hz]; simp
      | succ k' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte] at h6 ⊢
        have hnz_le : (if b (k' + 1) == 1 && !(e.2.1.toNat == 0) then 1 else 0) ≤ b (k' + 1) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb01 (k' + 1) (by omega)) with h0 | h1'
          · simp [h0]
          · simp [h1']; split <;> omega
        have hb0_le : b 0 ≤ sumRange (k' + 1) b := by
          have hgen : ∀ n, b 0 ≤ sumRange (n + 1) b := by
            intro n; induction n with
            | zero => simp [sumRange]
            | succ m ihm => change b 0 ≤ sumRange (m + 1) b + b (m + 1); omega
          exact hgen k'
        omega
  have hall := hpref N_LANES (Nat.le_refl N_LANES)
  have htake_all : xs.take N_LANES = xs := by rw [← hlen, List.take_length]
  rw [htake_all] at hall
  have hpos : 0 < N_LANES := by decide
  simp only [hpos, ↓reduceIte] at hall
  exact hall

def checkPackedMoments (rv : Rev4) (cnt maxAbs posVec negVec presBit : Nat)
    (aM lA pM lP : Int) : Bool :=
  Nat.blt (2 * maxAbs + cnt) HALF_BIAS &&
  Nat.ble cnt 16384 &&
  let upVec := computeUpVec posVec negVec presBit cnt
  let aM_v := dotPacked W N_LANES upVec rv.onesRev
  Nat.blt aM_v (1 <<< 78) &&
  let popPres := dotPacked W N_LANES presBit rv.onesRev
  let b0 := presBit &&& 1
  let nzLog := popPres - b0
  let lA_v := dotPacked W N_LANES upVec rv.logHiRev / OrdS18.toNat + nzLog
  let pM_v := dotPacked W N_LANES upVec rv.rRev / OrdS18.toNat + popPres
  let lP_v := dotPacked W N_LANES upVec rv.rLogRev / OrdS18.toNat + 14 * nzLog
  bleInt (aM_v : Int) aM &&
  bleInt (lA_v : Int) lA &&
  bleInt (pM_v : Int) pM &&
  bleInt (lP_v : Int) lP

theorem checkPackedMoments_sound {lt : LaneTrie} {tr : CondTrie}
    {p q b : Nat → Nat} {cnt maxAbs : Nat} {aM lA pM lP : Int}
    (hwf : checkLaneTrieWF lt = true)
    (hrSum : sumRange N_LANES (metaRAt lt.collect) < 1 <<< 76)
    (hlgSum : sumRange N_LANES (metaLogAt lt.collect) < 1 <<< 78)
    (hrlSum : sumRange N_LANES (metaRLogAt lt.collect) < 1 <<< 78)
    (hc : Conforms p q b tr lt)
    (hb01 : ∀ i < N_LANES, b i ≤ 1)
    (habs : ∀ i < N_LANES, b i = 0 → p i = 0 ∧ q i = 0)
    (hpMax : ∀ i < N_LANES, p i ≤ maxAbs)
    (hqMax : ∀ i < N_LANES, q i ≤ maxAbs)
    (hchk : checkPackedMoments (buildRev4 lt.collect) cnt maxAbs
      (packSum W N_LANES p) (packSum W N_LANES q) (packSum W N_LANES b) aM lA pM lP = true) :
    let m := CondTrie.foldMoments (cnt : Int) tr (0, 0, 0, 0)
    m.1 ≤ aM ∧ m.2.1 ≤ lA ∧ m.2.2.1 ≤ pM ∧ m.2.2.2 ≤ lP := by
  obtain ⟨hmwf, _hu, hlen, hidx, hlg0⟩ := checkLaneTrieWF_sound hwf
  obtain ⟨hrev1, hrev2, hrev3, hrev4⟩ := buildRev4_spec hlen
  unfold checkPackedMoments at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, bleInt_eq_true_iff] at hchk
  rcases hchk with ⟨⟨hHB, _hcnt⟩, haM_lt, ⟨⟨⟨hle1, hle2⟩, hle3⟩, hle4⟩⟩
  have hp_lt : ∀ i < N_LANES, 2 * p i + cnt < HALF_BIAS := fun i hi => by have := hpMax i hi; omega
  have hq_lt : ∀ i < N_LANES, 2 * q i < HALF_BIAS := fun i hi => by have := hqMax i hi; omega
  have hup_eq := computeUpVec_eq_packSum hb01 habs hp_lt hq_lt
  have hup_le : ∀ i < N_LANES, upNatAt p q b cnt i ≤ HALF_BIAS := fun i hi => by
    unfold upNatAt signedVal
    split
    · dsimp only; have := hp_lt i hi; have := hq_lt i hi; omega
    · exact Nat.zero_le _
  have hN1 : 1 ≤ N_LANES := by decide
  have hsum_ones : sumRange N_LANES (fun _ => 1) = N_LANES := by
    have : ∀ n, sumRange n (fun _ => 1) = n := by
      intro n; induction n with | zero => rfl | succ n ih => simp [sumRange, ih]
    exact this N_LANES
  have hsum_up_le : sumRange N_LANES (upNatAt p q b cnt) ≤ N_LANES * HALF_BIAS := by
    have h1 := sumRange_le_of_le hup_le
    have h2 : sumRange N_LANES (fun _ => HALF_BIAS) = N_LANES * HALF_BIAS := by
      have : ∀ n, sumRange n (fun _ => HALF_BIAS) = n * HALF_BIAS := by
        intro n; induction n with | zero => simp [sumRange] | succ n ih => simp [sumRange, ih, Nat.succ_mul]
      exact this N_LANES
    omega
  have hdot_am : dotPacked W N_LANES (packSum W N_LANES (upNatAt p q b cnt)) (buildRev4 lt.collect).onesRev =
      sumRange N_LANES (upNatAt p q b cnt) := by
    rw [hrev1]
    have h1 : sumRange N_LANES (upNatAt p q b cnt) * sumRange N_LANES (fun _ => 1) < 2 ^ W := by
      rw [hsum_ones]
      have hcap : (N_LANES * HALF_BIAS) * N_LANES < 2 ^ W := by decide
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right N_LANES hsum_up_le) hcap
    have hd := dotPacked_eq_sumRange (W := W) (N := N_LANES) (a := upNatAt p q b cnt) (w := fun _ => 1) hN1 h1
    rw [hd]
    exact sumRange_congr (fun _ _ => Nat.mul_one _)
  have hsum_up_lt78 : sumRange N_LANES (upNatAt p q b cnt) < 1 <<< 78 := by
    rw [hup_eq, hdot_am] at haM_lt; exact haM_lt
  have hdot_pres : dotPacked W N_LANES (packSum W N_LANES b) (buildRev4 lt.collect).onesRev =
      sumRange N_LANES b := by
    rw [hrev1]
    have hsb : sumRange N_LANES b ≤ N_LANES :=
      Nat.le_trans (sumRange_le_of_le hb01) (Nat.le_of_eq hsum_ones)
    have h1 : sumRange N_LANES b * sumRange N_LANES (fun _ => 1) < 2 ^ W := by
      rw [hsum_ones]
      have hcap : N_LANES * N_LANES < 2 ^ W := by decide
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right N_LANES hsb) hcap
    have hd := dotPacked_eq_sumRange (W := W) (N := N_LANES) (a := b) (w := fun _ => 1) hN1 h1
    rw [hd]
    exact sumRange_congr (fun _ _ => Nat.mul_one _)
  have hb0_eq : (packSum W N_LANES b) &&& 1 = b 0 := by
    have hb0_lt : b 0 < 2 := by have := hb01 0 (by decide); omega
    have hsplit := packSum_split W N_LANES 1 b hN1
    rw [hsplit]
    simp only [packSum, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    rw [Nat.and_one_is_mod]
    have hpow : 2 ^ W = 2 ^ (W - 1) * 2 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb0_lt]
  have hprod_lt : ∀ {x y : Nat}, x < 1 <<< 78 → y < 1 <<< 78 → x * y < 2 ^ W := by
    intro x y hx hy
    have hcap : (1 <<< 78) * (1 <<< 78) ≤ 2 ^ W := by decide
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) hcap
  have hdot_la : dotPacked W N_LANES (packSum W N_LANES (upNatAt p q b cnt)) (buildRev4 lt.collect).logHiRev =
      sumRange N_LANES (fun i => upNatAt p q b cnt i * metaLogAt lt.collect i) := by
    rw [hrev2]
    exact dotPacked_eq_sumRange hN1 (hprod_lt hsum_up_lt78 hlgSum)
  have hdot_pm : dotPacked W N_LANES (packSum W N_LANES (upNatAt p q b cnt)) (buildRev4 lt.collect).rRev =
      sumRange N_LANES (fun i => upNatAt p q b cnt i * metaRAt lt.collect i) := by
    rw [hrev3]
    have hr78 : sumRange N_LANES (metaRAt lt.collect) < 1 <<< 78 := Nat.lt_trans hrSum (by decide)
    exact dotPacked_eq_sumRange hN1 (hprod_lt hsum_up_lt78 hr78)
  have hdot_lp : dotPacked W N_LANES (packSum W N_LANES (upNatAt p q b cnt)) (buildRev4 lt.collect).rLogRev =
      sumRange N_LANES (fun i => upNatAt p q b cnt i * metaRLogAt lt.collect i) := by
    rw [hrev4]
    exact dotPacked_eq_sumRange hN1 (hprod_lt hsum_up_lt78 hrlSum)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := foldMoments_le_collect (nc := cnt) hmwf hc
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := sumEntriesMoments_eq_sumRange
    (xs := lt.collect) (p := p) (q := q) (b := b) (nc := cnt) hlen hidx hb01 hlg0
  rw [hup_eq, hdot_am] at hle1
  rw [hup_eq, hdot_la, hdot_pres, hb0_eq] at hle2
  rw [hup_eq, hdot_pm, hdot_pres] at hle3
  rw [hup_eq, hdot_lp, hdot_pres, hb0_eq] at hle4
  rw [hs1] at hf1; rw [hs2] at hf2; rw [hs3, hs5] at hf3; rw [hs4] at hf4
  refine ⟨Int.le_trans hf1 hle1, ?_, Int.le_trans hf3 hle3, ?_⟩
  · have hstep : (((sumRange N_LANES (fun i => upNatAt p q b cnt i * metaLogAt lt.collect i) / OrdS18.toNat +
        (sumEntriesMoments OrdS18.toNat p q b cnt lt.collect).nNz : Nat) : Int)) ≤
        (((sumRange N_LANES (fun i => upNatAt p q b cnt i * metaLogAt lt.collect i) / OrdS18.toNat +
        (sumRange N_LANES b - b 0) : Nat) : Int)) := Int.ofNat_le.mpr (Nat.add_le_add_left hs6 _)
    exact Int.le_trans hf2 (Int.le_trans hstep hle2)
  · have hstep : (((sumRange N_LANES (fun i => upNatAt p q b cnt i * metaRLogAt lt.collect i) / OrdS18.toNat +
        14 * (sumEntriesMoments OrdS18.toNat p q b cnt lt.collect).nNz : Nat) : Int)) ≤
        (((sumRange N_LANES (fun i => upNatAt p q b cnt i * metaRLogAt lt.collect i) / OrdS18.toNat +
        14 * (sumRange N_LANES b - b 0) : Nat) : Int)) :=
      Int.ofNat_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left 14 hs6) _)
    exact Int.le_trans hf4 (Int.le_trans hstep hle4)

/-! ## Section 5C: Sparse Entry Lists, `mergeSparse`, `packSparseDC` -/

structure SparseEntry where
  lane : Nat
  val : Int
  deriving DecidableEq, Repr

def sparseValAt : List SparseEntry → Nat → Int
  | [], _ => 0
  | e :: rest, i => (if e.lane == i then e.val else 0) + sparseValAt rest i

def sparsePresAt : List SparseEntry → Nat → Nat
  | [], _ => 0
  | e :: rest, i => if e.lane == i then 1 else sparsePresAt rest i

theorem sparsePresAt_le_one : ∀ (xs : List SparseEntry) (i : Nat), sparsePresAt xs i ≤ 1
  | [], _ => Nat.zero_le 1
  | e :: rest, i => by
    simp only [sparsePresAt]
    split
    · exact Nat.le_refl 1
    · exact sparsePresAt_le_one rest i

theorem sparseValAt_zero_of_pres_zero : ∀ (xs : List SparseEntry) (i : Nat),
    sparsePresAt xs i = 0 → sparseValAt xs i = 0
  | [], _, _ => rfl
  | e :: rest, i, h => by
    simp only [sparsePresAt] at h
    by_cases he : e.lane = i
    · subst he; simp at h
    · have hne : (e.lane == i) = false := beq_false_of_ne he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      simp only [sparseValAt, hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact sparseValAt_zero_of_pres_zero rest i h

def insertSparse (lane : Nat) (v : Int) : List SparseEntry → List SparseEntry
  | [] => [⟨lane, v⟩]
  | e :: rest =>
    if lane < e.lane then ⟨lane, v⟩ :: e :: rest
    else if e.lane < lane then e :: insertSparse lane v rest
    else ⟨e.lane, e.val + v⟩ :: rest

theorem sparseValAt_insertSparse (lane : Nat) (v : Int) : ∀ (xs : List SparseEntry) (i : Nat),
    sparseValAt (insertSparse lane v xs) i = sparseValAt xs i + (if lane == i then v else 0)
  | [], i => by simp [insertSparse, sparseValAt]
  | e :: rest, i => by
    unfold insertSparse
    by_cases h1 : lane < e.lane
    · simp only [h1, ↓reduceIte, sparseValAt]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e.lane < lane
      · simp only [h2, ↓reduceIte, sparseValAt]
        rw [sparseValAt_insertSparse lane v rest i]; omega
      · have heq : e.lane = lane := by omega
        simp only [h2, ↓reduceIte, sparseValAt]
        rw [heq]
        by_cases hi : lane = i
        · subst hi; simp; omega
        · simp [beq_false_of_ne hi]

theorem sparsePresAt_insertSparse (lane : Nat) (v : Int) : ∀ (xs : List SparseEntry) (i : Nat),
    sparsePresAt (insertSparse lane v xs) i = if lane == i then 1 else sparsePresAt xs i
  | [], i => by simp [insertSparse, sparsePresAt]
  | e :: rest, i => by
    unfold insertSparse
    by_cases h1 : lane < e.lane
    · simp only [h1, ↓reduceIte, sparsePresAt]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e.lane < lane
      · simp only [h2, ↓reduceIte, sparsePresAt]
        rw [sparsePresAt_insertSparse lane v rest i]
        by_cases he : e.lane = i
        · subst he
          have hne : (lane == e.lane) = false := beq_false_of_ne (by omega)
          simp [hne]
        · simp [beq_false_of_ne he]
      · have heq : e.lane = lane := by omega
        simp only [h2, ↓reduceIte, sparsePresAt]
        rw [heq]
        by_cases hi : lane = i
        · subst hi; simp
        · simp [beq_false_of_ne hi]

def mergeSparseAux : Nat → List SparseEntry → List SparseEntry → List SparseEntry
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, a :: xs, b :: ys =>
    if a.lane < b.lane then a :: mergeSparseAux f xs (b :: ys)
    else if b.lane < a.lane then b :: mergeSparseAux f (a :: xs) ys
    else ⟨a.lane, a.val + b.val⟩ :: mergeSparseAux f xs ys

def mergeSparse (xs ys : List SparseEntry) : List SparseEntry :=
  mergeSparseAux (xs.length + ys.length) xs ys

theorem one_or_le_one {x : Nat} (hx : x ≤ 1) : 1 ||| x = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;> rfl

theorem le_one_or_one {x : Nat} (hx : x ≤ 1) : x ||| 1 = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;> rfl

theorem sparseValAt_append : ∀ (xs ys : List SparseEntry) (i : Nat),
    sparseValAt (xs ++ ys) i = sparseValAt xs i + sparseValAt ys i
  | [], _, _ => by simp [sparseValAt]
  | _ :: xs, ys, i => by simp only [List.cons_append, sparseValAt, sparseValAt_append xs ys i]; omega

theorem sparsePresAt_append : ∀ (xs ys : List SparseEntry) (i : Nat),
    sparsePresAt (xs ++ ys) i = sparsePresAt xs i ||| sparsePresAt ys i
  | [], ys, i => by simp [sparsePresAt]
  | e :: xs, ys, i => by
    simp only [List.cons_append, sparsePresAt]
    by_cases h : e.lane = i
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      exact (one_or_le_one (sparsePresAt_le_one ys e.lane)).symm
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, sparsePresAt_append xs ys i]

theorem sparseValAt_mergeSparseAux : ∀ (f : Nat) (xs ys : List SparseEntry) (i : Nat),
    sparseValAt (mergeSparseAux f xs ys) i = sparseValAt xs i + sparseValAt ys i
  | 0, xs, ys, i => sparseValAt_append xs ys i
  | _ + 1, [], ys, i => by simp [mergeSparseAux, sparseValAt]
  | _ + 1, xs, [], i => by cases xs <;> simp [mergeSparseAux, sparseValAt]
  | f + 1, a :: xs, b :: ys, i => by
    unfold mergeSparseAux
    by_cases h1 : a.lane < b.lane
    · simp only [h1, ↓reduceIte, sparseValAt, sparseValAt_mergeSparseAux f]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b.lane < a.lane
      · simp only [h2, ↓reduceIte, sparseValAt, sparseValAt_mergeSparseAux f]; omega
      · have heq : a.lane = b.lane := by omega
        simp only [h2, ↓reduceIte, sparseValAt, sparseValAt_mergeSparseAux f]
        rw [heq]
        by_cases hi : b.lane = i
        · subst hi; simp; omega
        · simp [beq_false_of_ne hi]

theorem sparsePresAt_mergeSparseAux : ∀ (f : Nat) (xs ys : List SparseEntry) (i : Nat),
    sparsePresAt (mergeSparseAux f xs ys) i = sparsePresAt xs i ||| sparsePresAt ys i
  | 0, xs, ys, i => sparsePresAt_append xs ys i
  | _ + 1, [], ys, i => by simp [mergeSparseAux, sparsePresAt]
  | _ + 1, xs, [], i => by cases xs <;> simp [mergeSparseAux, sparsePresAt]
  | f + 1, a :: xs, b :: ys, i => by
    unfold mergeSparseAux
    by_cases h1 : a.lane < b.lane
    · simp only [h1, ↓reduceIte, sparsePresAt, sparsePresAt_mergeSparseAux f]
      by_cases hi : a.lane = i
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte]
        exact (one_or_le_one (sparsePresAt_le_one (b :: ys) a.lane)).symm
      · simp [beq_false_of_ne hi]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b.lane < a.lane
      · simp only [h2, ↓reduceIte, sparsePresAt, sparsePresAt_mergeSparseAux f]
        by_cases hi : b.lane = i
        · subst hi; simp only [beq_self_eq_true, ↓reduceIte]
          exact (le_one_or_one (sparsePresAt_le_one (a :: xs) b.lane)).symm
        · simp [beq_false_of_ne hi]
      · have heq : a.lane = b.lane := by omega
        simp only [h2, ↓reduceIte, sparsePresAt, sparsePresAt_mergeSparseAux f]
        rw [heq]
        by_cases hi : b.lane = i
        · subst hi; simp
        · simp [beq_false_of_ne hi]

def isSortedLanes : Nat → List SparseEntry → Bool
  | _, [] => true
  | lo, e :: rest => Nat.ble lo e.lane && Nat.blt e.lane N_LANES && isSortedLanes (e.lane + 1) rest

def maxAbsSparse : List SparseEntry → Nat
  | [] => 0
  | e :: rest => max e.val.natAbs (maxAbsSparse rest)

def packSparseFold : List SparseEntry → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | e :: rest =>
    let r := packSparseFold rest
    let sh := W * e.lane
    (r.1 + (posPart e.val <<< sh), r.2.1 + (negPart e.val <<< sh), r.2.2 + (1 <<< sh))

def packSparseDC : Nat → List SparseEntry → Nat × Nat × Nat
  | _, [] => (0, 0, 0)
  | _, [e] =>
    let sh := W * e.lane
    (posPart e.val <<< sh, negPart e.val <<< sh, 1 <<< sh)
  | 0, xs => packSparseFold xs
  | f + 1, xs =>
    let half := xs.length / 2
    let r1 := packSparseDC f (xs.take half)
    let r2 := packSparseDC f (xs.drop half)
    (r1.1 + r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)

theorem packSparseFold_append : ∀ (xs ys : List SparseEntry),
    let rx := packSparseFold xs
    let ry := packSparseFold ys
    packSparseFold (xs ++ ys) = (rx.1 + ry.1, rx.2.1 + ry.2.1, rx.2.2 + ry.2.2)
  | [], ys => by simp [packSparseFold]
  | e :: xs, ys => by
    simp only [List.cons_append, packSparseFold, packSparseFold_append xs ys]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

theorem packSparseDC_eq_fold : ∀ (f : Nat) (xs : List SparseEntry),
    packSparseDC f xs = packSparseFold xs
  | _, [] => by simp [packSparseDC, packSparseFold]
  | _, [e] => by simp [packSparseDC, packSparseFold]
  | 0, _ :: _ :: _ => by simp [packSparseDC]
  | f + 1, a :: b :: xs => by
    unfold packSparseDC
    dsimp only
    rw [packSparseDC_eq_fold f, packSparseDC_eq_fold f, ← packSparseFold_append, List.take_append_drop]

theorem sparse_absent_of_sorted : ∀ (lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true → ∀ i < lo, sparseValAt xs i = 0 ∧ sparsePresAt xs i = 0
  | _, [], _, _, _ => ⟨rfl, rfl⟩
  | lo, e :: rest, h, i, hi => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    have hne : (e.lane == i) = false := beq_false_of_ne (by omega)
    have hr := sparse_absent_of_sorted (e.lane + 1) rest h.2 i (by omega)
    simp only [sparseValAt, sparsePresAt, hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact hr

theorem packSparseFold_spec : ∀ (lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true →
    packSparseFold xs =
      (packSum W N_LANES (fun i => posPart (sparseValAt xs i)),
       packSum W N_LANES (fun i => negPart (sparseValAt xs i)),
       packSum W N_LANES (sparsePresAt xs))
  | _, [], _ => by
    simp only [packSparseFold, sparseValAt, sparsePresAt]
    have hp0 : posPart 0 = 0 := rfl
    have hn0 : negPart 0 = 0 := rfl
    simp only [hp0, hn0, packSum_zero]
  | lo, e :: rest, h => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨hlo, hlt⟩, hrest⟩
    have ih := packSparseFold_spec (e.lane + 1) rest hrest
    have habs := sparse_absent_of_sorted (e.lane + 1) rest hrest e.lane (by omega)
    simp only [packSparseFold, ih, Nat.shiftLeft_eq]
    rw [← packSum_single (W := W) (n := N_LANES) hlt,
        ← packSum_single (W := W) (n := N_LANES) hlt,
        ← packSum_single (W := W) (n := N_LANES) hlt,
        packSum_add, packSum_add, packSum_add]
    refine Prod.ext (packSum_congr (fun i _ => ?_)) (Prod.ext (packSum_congr (fun i _ => ?_)) (packSum_congr (fun i _ => ?_)))
    · by_cases hi : i = e.lane
      · subst hi; simp [sparseValAt, habs.1]; rfl
      · simp [sparseValAt, beq_false_of_ne hi, beq_false_of_ne (Ne.symm hi)]
    · by_cases hi : i = e.lane
      · subst hi; simp [sparseValAt, habs.1]; rfl
      · simp [sparseValAt, beq_false_of_ne hi, beq_false_of_ne (Ne.symm hi)]
    · by_cases hi : i = e.lane
      · subst hi; simp [sparsePresAt, habs.2]
      · simp [sparsePresAt, beq_false_of_ne hi, beq_false_of_ne (Ne.symm hi)]

theorem maxAbsSparse_bound : ∀ (lo : Nat) (xs : List SparseEntry),
    isSortedLanes lo xs = true → ∀ i < N_LANES,
    posPart (sparseValAt xs i) ≤ maxAbsSparse xs ∧
    negPart (sparseValAt xs i) ≤ maxAbsSparse xs ∧
    sparsePresAt xs i ≤ 1 ∧
    (sparsePresAt xs i = 0 → posPart (sparseValAt xs i) = 0 ∧ negPart (sparseValAt xs i) = 0)
  | _, [], _, _, _ => by
    simp only [sparseValAt, sparsePresAt, maxAbsSparse]
    exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.zero_le 1, fun _ => ⟨rfl, rfl⟩⟩
  | lo, e :: rest, h, i, hi => by
    simp only [isSortedLanes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨hlo, hlt⟩, hrest⟩
    have hr := maxAbsSparse_bound (e.lane + 1) rest hrest i hi
    simp only [maxAbsSparse, sparseValAt, sparsePresAt]
    by_cases he : e.lane = i
    · subst he
      have habs := sparse_absent_of_sorted (e.lane + 1) rest hrest e.lane (by omega)
      simp only [beq_self_eq_true, ↓reduceIte, habs.1, Int.add_zero]
      have hpn : posPart e.val ≤ e.val.natAbs ∧ negPart e.val ≤ e.val.natAbs := by
        unfold posPart negPart
        cases h0 : bleInt 0 e.val with
        | true =>
          have := (bleInt_eq_true_iff 0 e.val).mp h0
          simp; omega
        | false =>
          have : ¬ (0 ≤ e.val) := fun hle => by rw [(bleInt_eq_true_iff 0 e.val).mpr hle] at h0; cases h0
          simp; omega
      exact ⟨Nat.le_trans hpn.1 (Nat.le_max_left _ _),
             Nat.le_trans hpn.2 (Nat.le_max_left _ _),
             Nat.le_refl 1, fun h1 => by omega⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ⟨Nat.le_trans hr.1 (Nat.le_max_right _ _),
             Nat.le_trans hr.2.1 (Nat.le_max_right _ _),
             hr.2.2.1, hr.2.2.2⟩

/-! ## Section 5D: `Conforms_val_eq`, `RejBound`, `VisitSpec`, & `evalTreeSparse` Soundness -/

theorem Conforms_val_eq {p1 q1 b1 p2 q2 b2 : Nat → Nat} {tr : CondTrie} {lt : LaneTrie}
    (hc : Conforms p1 q1 b1 tr lt)
    (heq : ∀ i, b1 i = b2 i ∧
      (b1 i = 1 → signedVal p1 q1 i = signedVal p2 q2 i) ∧
      (b1 i = 0 → p2 i = 0 ∧ q2 i = 0)) :
    Conforms p2 q2 b2 tr lt := by
  induction lt generalizing tr with
  | empty =>
    cases tr with
    | empty => trivial
    | node _ _ _ _ _ _ _ => exact hc
  | node oe lb0 lb1 ih0 ih1 =>
    cases tr with
    | empty =>
      rcases hc with ⟨h0, hc0, hc1⟩
      refine ⟨?_, ih0 hc0, ih1 hc1⟩
      cases oe with
      | none => trivial
      | some x =>
        rcases x with ⟨i, _, _, _⟩
        obtain ⟨hb, _, hz⟩ := heq i
        obtain ⟨h2p, h2q⟩ := hz h0.1
        exact ⟨hb ▸ h0.1, h2p, h2q⟩
    | node pres val logHi phi prim tb0 tb1 =>
      rcases hc with ⟨h0, hc0, hc1⟩
      refine ⟨?_, ih0 hc0, ih1 hc1⟩
      cases pres with
      | true =>
        simp only [↓reduceIte] at h0 ⊢
        rcases h0 with ⟨i, hoe, hbi, hsv⟩
        obtain ⟨hb, hv, _⟩ := heq i
        exact ⟨i, hoe, hb ▸ hbi, (hv hbi) ▸ hsv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        cases oe with
        | none => trivial
        | some x =>
          rcases x with ⟨i, _, _, _⟩
          obtain ⟨hb, _, hz⟩ := heq i
          obtain ⟨h2p, h2q⟩ := hz h0.1
          exact ⟨hb ▸ h0.1, h2p, h2q⟩

def RejBound (rejW rejCnt : Nat) (gapFn : List Int → Int) : Prop :=
  ∃ rw : Nat → Nat,
    rejW = packSum RW N_REJ rw ∧
    (∀ r < N_REJ, rw r ≤ rejCnt * OrdS18.toNat) ∧
    ∀ stops : List Int, (∀ s ∈ stops, 0 ≤ s) →
      gapFn stops ≤ rejDot stops rejW / OrdS18 + (rejCnt : Int)

theorem rejBound_zero : RejBound 0 0 (fun _ => 0) :=
  ⟨fun _ => 0, (packSum_zero RW N_REJ).symm, fun _ _ => Nat.zero_le _, fun stops hst => by
    have hnn := rejDot_nonneg_of_stops_nonneg 0 stops 0 hst
    have hd : 0 ≤ rejDot stops 0 / OrdS18 := Int.ediv_nonneg hnn (show (0 : Int) ≤ OrdS18 by decide)
    dsimp only; omega⟩

theorem rejBound_add {rw1 rc1 rw2 rc2 : Nat} {g1 g2 : List Int → Int}
    (h1 : RejBound rw1 rc1 g1) (h2 : RejBound rw2 rc2 g2)
    (hcap : (rc1 + rc2) * OrdS18.toNat < 2 ^ RW) :
    RejBound (rw1 + rw2) (rc1 + rc2) (fun stops => g1 stops + g2 stops) := by
  rcases h1 with ⟨f1, hf1, hb1, hg1⟩
  rcases h2 with ⟨f2, hf2, hb2, hg2⟩
  refine ⟨fun r => if r < N_REJ then f1 r + f2 r else 0, ?_, ?_, ?_⟩
  · rw [hf1, hf2, packSum_add]
    exact packSum_congr (fun i hi => by simp [hi])
  · intro r hr
    simp only [hr, ↓reduceIte]
    have := hb1 r hr; have := hb2 r hr
    rw [Nat.add_mul]; omega
  · intro stops hst
    have hfg_lt : ∀ i < N_REJ, (if i < N_REJ then f1 i else 0) + (if i < N_REJ then f2 i else 0) < 2 ^ RW := by
      intro i hi
      simp only [hi, ↓reduceIte]
      have := hb1 i hi; have := hb2 i hi
      rw [Nat.add_mul] at hcap; omega
    have h1eq : rw1 = packSum RW N_REJ (fun i => if i < N_REJ then f1 i else 0) := by
      rw [hf1]; exact packSum_congr (fun i hi => by simp [hi])
    have h2eq : rw2 = packSum RW N_REJ (fun i => if i < N_REJ then f2 i else 0) := by
      rw [hf2]; exact packSum_congr (fun i hi => by simp [hi])
    have hdot : rejDot stops (rw1 + rw2) = rejDot stops rw1 + rejDot stops rw2 := by
      unfold rejDot
      rw [h1eq, h2eq, packSum_add]
      exact rejDotAux_packSum_add 0 stops _ _ hfg_lt (fun i hi => by simp [show ¬ (i < N_REJ) by omega])
    have hnn1 := rejDot_nonneg_of_stops_nonneg 0 stops rw1 hst
    have hnn2 := rejDot_nonneg_of_stops_nonneg 0 stops rw2 hst
    have hd := int_div_add_le_nonneg (d := OrdS18.toNat) hnn1 hnn2 (by decide)
    change rejDot stops rw1 / OrdS18 + rejDot stops rw2 / OrdS18 ≤
      (rejDot stops rw1 + rejDot stops rw2) / OrdS18 at hd
    rw [hdot, Int.natCast_add]
    have := hg1 stops hst; have := hg2 stops hst
    dsimp only; omega

def VisitSpec (lt : LaneTrie) (cnt : Nat) (xs : List SparseEntry)
    (f : Nat × Int × CondTrie → Nat × Int × CondTrie) : Prop :=
  ∀ (c0 : Nat) (lg0 : Int) (tr0 : CondTrie) (p q b : Nat → Nat),
    (∀ i, b i ≤ 1) →
    (∀ i, b i = 0 → p i = 0 ∧ q i = 0) →
    Conforms p q b tr0 lt →
    let res := f (c0, lg0, tr0)
    res.1 = c0 + cnt ∧
    Conforms
      (fun i => p i + posPart (sparseValAt xs i))
      (fun i => q i + negPart (sparseValAt xs i))
      (fun i => b i ||| sparsePresAt xs i)
      res.2.2 lt

theorem visitSpec_id (lt : LaneTrie) : VisitSpec lt 0 [] id := by
  intro c0 lg0 tr0 p q b _ _ hc
  refine ⟨by simp, Conforms_congr hc ?_⟩
  have h0 : ∀ l, AllLanesIn (fun i => p i = p i + posPart 0 ∧ q i = q i + negPart 0 ∧ b i = (b i ||| 0)) l := by
    intro l; induction l with
    | empty => trivial
    | node oe l0 l1 ih0 ih1 =>
      refine ⟨?_, ih0, ih1⟩
      cases oe with
      | none => trivial
      | some x => exact ⟨by rfl, by rfl, (Nat.or_zero _).symm⟩
  exact h0 lt

theorem visitSpec_congr_sparse {lt : LaneTrie} {cnt : Nat} {xs ys : List SparseEntry}
    {f : Nat × Int × CondTrie → Nat × Int × CondTrie}
    (hf : VisitSpec lt cnt xs f)
    (hval : ∀ i, sparseValAt xs i = sparseValAt ys i)
    (hpres : ∀ i, sparsePresAt xs i = sparsePresAt ys i) :
    VisitSpec lt cnt ys f := by
  intro c0 lg0 tr0 p q b hb01 habs hc
  obtain ⟨h1, h2⟩ := hf c0 lg0 tr0 p q b hb01 habs hc
  refine ⟨h1, Conforms_congr h2 ?_⟩
  have htriv : ∀ l : LaneTrie, AllLanesIn (fun i =>
      p i + posPart (sparseValAt xs i) = p i + posPart (sparseValAt ys i) ∧
      q i + negPart (sparseValAt xs i) = q i + negPart (sparseValAt ys i) ∧
      (b i ||| sparsePresAt xs i) = (b i ||| sparsePresAt ys i)) l := by
    intro l; induction l with
    | empty => trivial
    | node oe l0 l1 ih0 ih1 =>
      refine ⟨?_, ih0, ih1⟩
      cases oe with
      | none => trivial
      | some x => simp [hval x.1, hpres x.1]
  exact htriv lt

theorem or_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

theorem or_eq_zero_iff {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

theorem visitSpec_comp {lt : LaneTrie} {c1 c2 : Nat} {xs1 xs2 : List SparseEntry}
    {f1 f2 : Nat × Int × CondTrie → Nat × Int × CondTrie}
    (h1 : VisitSpec lt c1 xs1 f1) (h2 : VisitSpec lt c2 xs2 f2) :
    VisitSpec lt (c1 + c2) (mergeSparse xs1 xs2) (fun st => f2 (f1 st)) := by
  intro c0 lg0 tr0 p q b hb01 habs hc
  obtain ⟨hc1, htr1⟩ := h1 c0 lg0 tr0 p q b hb01 habs hc
  have hb1 : ∀ i, b i ||| sparsePresAt xs1 i ≤ 1 := fun i => or_le_one (hb01 i) (sparsePresAt_le_one xs1 i)
  have habs1 : ∀ i, b i ||| sparsePresAt xs1 i = 0 →
      p i + posPart (sparseValAt xs1 i) = 0 ∧ q i + negPart (sparseValAt xs1 i) = 0 := by
    intro i h0
    obtain ⟨hbz, hsz⟩ := (or_eq_zero_iff (hb01 i) (sparsePresAt_le_one xs1 i)).mp h0
    obtain ⟨hp0, hq0⟩ := habs i hbz
    have hv0 := sparseValAt_zero_of_pres_zero xs1 i hsz
    simp [hp0, hq0, hv0, posPart, negPart]
  rcases hf1 : f1 (c0, lg0, tr0) with ⟨c1', lg1', tr1'⟩
  rw [hf1] at hc1 htr1
  dsimp only at hc1 htr1
  obtain ⟨hc2, htr2⟩ := h2 c1' lg1' tr1' _ _ _ hb1 habs1 htr1
  dsimp only at hc2 htr2 ⊢
  rw [hf1]
  refine ⟨by omega, Conforms_val_eq htr2 (fun i => ?_)⟩
  have hmv := sparseValAt_mergeSparseAux (xs1.length + xs2.length) xs1 xs2 i
  have hmp := sparsePresAt_mergeSparseAux (xs1.length + xs2.length) xs1 xs2 i
  unfold mergeSparse
  refine ⟨by rw [hmp, Nat.or_assoc], fun _ => ?_, fun h0 => ?_⟩
  · unfold signedVal
    dsimp only
    rw [hmv]
    have hpn1 := posPart_sub_negPart (sparseValAt xs1 i)
    have hpn2 := posPart_sub_negPart (sparseValAt xs2 i)
    have hpn12 := posPart_sub_negPart (sparseValAt xs1 i + sparseValAt xs2 i)
    simp only [Int.natCast_add]; omega
  · obtain ⟨h01, h02⟩ := (or_eq_zero_iff (hb1 i) (sparsePresAt_le_one xs2 i)).mp h0
    obtain ⟨hbz, hsz1⟩ := (or_eq_zero_iff (hb01 i) (sparsePresAt_le_one xs1 i)).mp h01
    obtain ⟨hp0, hq0⟩ := habs i hbz
    have hv1 := sparseValAt_zero_of_pres_zero xs1 i hsz1
    have hv2 := sparseValAt_zero_of_pres_zero xs2 i h02
    rw [hmv, hv1, hv2, Int.add_zero]
    simp [hp0, hq0, posPart, negPart]

/-- Emit `divs` into a sparse list checking every mask & metadata against `lt`! -/
def evalEmitSparse (lt : LaneTrie) (sign : Int) (phiD : Nat) :
    List DivRec → List SparseEntry → Option (List SparseEntry)
  | [], acc => some acc
  | (mask, phiF, logF, primF) :: rest, acc =>
    match lt.lookup 54 mask with
    | none => none
    | some (ln, lg, ph, pr) =>
      if lg == logF && ph == phiF && pr == primF then
        let v := (sign * OrdS18 * (phiF : Int)) / (phiD : Int)
        evalEmitSparse lt sign phiD rest (insertSparse ln v acc)
      else none

theorem evalEmitSparse_sound {lt : LaneTrie} (hu : LanesUnique lt) (sign : Int) (phiD : Nat) :
    ∀ (divs : List DivRec) (acc out : List SparseEntry),
      evalEmitSparse lt sign phiD divs acc = some out →
      ∀ (_c0 : Nat) (_lg0 : Int) (tr0 : CondTrie) (p q b : Nat → Nat),
        (∀ i, b i ≤ 1) →
        (∀ i, b i = 0 → p i = 0 ∧ q i = 0) →
        Conforms (fun i => p i + posPart (sparseValAt acc i))
                 (fun i => q i + negPart (sparseValAt acc i))
                 (fun i => b i ||| sparsePresAt acc i) tr0 lt →
        Conforms (fun i => p i + posPart (sparseValAt out i))
                 (fun i => q i + negPart (sparseValAt out i))
                 (fun i => b i ||| sparsePresAt out i)
                 (emitDivs sign phiD divs tr0) lt
  | [], acc, out, h, _, _, _, _, _, _, _, _, hc => by
    cases h; exact hc
  | (mask, phiF, logF, primF) :: rest, acc, out, h, c0, lg0, tr0, p, q, b, hb01, habs, hc => by
    unfold evalEmitSparse at h
    cases hl : lt.lookup 54 mask with
    | none => rw [hl] at h; cases h
    | some e =>
      rcases e with ⟨ln, lg, ph, pr⟩
      rw [hl] at h
      by_cases hm : (lg == logF && ph == phiF && pr == primF) = true
      · simp only [hm, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
        let v := (sign * OrdS18 * (ph : Int)) / (phiD : Int)
        have hstep := Conforms_addTerm hu hc hl (v := v)
        have hstep' : Conforms
            (fun i => p i + posPart (sparseValAt (insertSparse ln v acc) i))
            (fun i => q i + negPart (sparseValAt (insertSparse ln v acc) i))
            (fun i => b i ||| sparsePresAt (insertSparse ln v acc) i)
            (CondTrie.addTerm 54 mask v lg ph pr tr0) lt := by
          refine Conforms_val_eq hstep (fun i => ?_)
          by_cases hi : ln = i
          · subst hi
            refine ⟨?_, fun _ => ?_, fun h0 => by simp at h0⟩
            · simp only [beq_self_eq_true, ↓reduceIte, sparsePresAt_insertSparse]
              exact (le_one_or_one (hb01 ln)).symm
            · unfold signedVal
              dsimp only
              simp only [beq_self_eq_true, ↓reduceIte, sparseValAt_insertSparse]
              have hpn0 := posPart_sub_negPart (sparseValAt acc ln)
              have hpnv := posPart_sub_negPart v
              have hpn1 := posPart_sub_negPart (sparseValAt acc ln + v)
              simp only [Int.natCast_add]; omega
          · have hne : (ln == i) = false := beq_false_of_ne hi
            have hne' : (i == ln) = false := beq_false_of_ne (Ne.symm hi)
            refine ⟨?_, fun _ => ?_, fun h0 => ?_⟩
            · simp only [hne', ↓reduceIte, Bool.false_eq_true, sparsePresAt_insertSparse, hne]
            · unfold signedVal
              dsimp only
              simp only [hne', Bool.false_eq_true, ↓reduceIte, sparseValAt_insertSparse, hne, Int.add_zero]
            · simp only [hne', Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨hbz, hsz⟩ := (or_eq_zero_iff (hb01 i) (sparsePresAt_le_one acc i)).mp h0
              obtain ⟨hp0, hq0⟩ := habs i hbz
              have hv0 := sparseValAt_zero_of_pres_zero acc i hsz
              simp only [sparseValAt_insertSparse, hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero,
                         hp0, hq0, hv0, posPart, negPart]
              exact ⟨rfl, rfl⟩
        exact evalEmitSparse_sound hu sign phiD rest (insertSparse ln v acc) out h
          c0 lg0 _ p q b hb01 habs hstep'
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem rejNodeLoop_spec (accIdxs : List Nat) (lim phi : Nat) (hlim : lim ≤ N_REJ) (_hphi : 0 < phi) :
    ∀ (k : Nat), k ≤ lim →
    rejNodeLoop accIdxs lim ((OrdS18.toNat + (phi - 1)) / phi) k 0 0 =
      (packSum RW N_REJ (fun r => if r < k && !(accIdxs.contains r) then (OrdS18.toNat + (phi - 1)) / phi else 0),
       sumRange k (fun r => if !(accIdxs.contains r) then 1 else 0)) := by
  let q := (OrdS18.toNat + (phi - 1)) / phi
  have hacc : ∀ (k w0 c0 : Nat),
      let r := rejNodeLoop accIdxs lim q k 0 0
      rejNodeLoop accIdxs lim q k w0 c0 = (w0 + r.1, c0 + r.2) := by
    intro k
    induction k with
    | zero => intro w0 c0; simp [rejNodeLoop]
    | succ k ih =>
      intro w0 c0
      simp only [rejNodeLoop]
      split
      · exact ih w0 c0
      · rw [ih (w0 + (q <<< (RW * k))) (c0 + 1), ih (0 + (q <<< (RW * k))) (0 + 1)]
        simp only [Nat.zero_add]
        exact Prod.ext (by omega) (by omega)
  intro k hk
  induction k with
  | zero =>
    simp only [rejNodeLoop, sumRange]
    exact Prod.ext (by symm; exact packSum_zero RW N_REJ) rfl
  | succ k ih =>
    simp only [rejNodeLoop, sumRange]
    have hk' : k < N_REJ := by omega
    by_cases hc : accIdxs.contains k = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.add_zero]
      rw [ih (by omega)]
      refine Prod.ext (packSum_congr (fun r _ => ?_)) rfl
      by_cases hrk : r = k
      · subst hrk
        simp only [Nat.lt_irrefl, decide_false, hc, Bool.not_true, Bool.and_false,
                   Bool.false_eq_true, ↓reduceIte]
      · by_cases h1 : r < k
        · have h2 : r < k + 1 := by omega
          simp only [h1, h2, decide_true, Bool.true_and]
        · have h2 : ¬ (r < k + 1) := by omega
          simp only [h1, h2, decide_false, Bool.false_and]
    · have hcf : accIdxs.contains k = false := by
        cases h : accIdxs.contains k with | false => rfl | true => exact absurd h hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [hacc k (0 + (q <<< (RW * k))) (0 + 1), ih (by omega)]
      simp only [Nat.zero_add, Nat.shiftLeft_eq]
      refine Prod.ext ?_ (by omega)
      rw [← packSum_single (W := RW) (n := N_REJ) hk', packSum_add]
      refine packSum_congr (fun r _ => ?_)
      by_cases hrk : r = k
      · subst hrk
        simp only [beq_self_eq_true, Nat.lt_irrefl, decide_false,
                   Nat.lt_succ_self, decide_true, hcf, Bool.not_false, Bool.and_true,
                   ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rfl
      · have hne : (r == k) = false := beq_false_of_ne hrk
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases h1 : r < k
        · have h2 : r < k + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ (r < k + 1) := by omega
          simp [h1, h2]

/-- Result of evaluating a depth-1 subtree `(j, k, sub)` or top-level branch `(j, dl)`. -/
structure BranchData where
  cnt : Nat
  rejW : Nat
  rejCnt : Nat
  xs : List SparseEntry
  deriving DecidableEq, Repr

/-- Pure-Init fuel-bounded evaluator of a depth-1 subtree `T` collecting BOTH `CondTrie` sparse entries
    AND non-root `rejW`/`rejCnt`! -/
def evalTreeSparse (lt : LaneTrie) :
    Nat → List DivRec → Nat → Int → Nat → OddStoppingTree → Option BranchData
  | 0, _, _, _, _, _ => none
  | fuel + 1, divs, phiD, logD, lim, .evenNode accepted =>
    if !(Nat.ble lim N_REJ && Nat.ble 1 phiD) then none
    else
      match evalEmitSparse lt 1 phiD divs [] with
      | none => none
      | some sp0 =>
        let q := (OrdS18.toNat + (phiD - 1)) / phiD
        let r0 := rejNodeLoop (accepted.map Prod.fst) lim q lim 0 0
        evalAccSparse lt fuel divs phiD logD 1 r0.1 r0.2 sp0 accepted
where
  evalAccSparse (lt : LaneTrie) (fuel : Nat) (divs : List DivRec) (phiD : Nat) (logD : Int) :
      Nat → Nat → Nat → List SparseEntry → List (Nat × List OddStoppingTree) → Option BranchData
    | cnt, rw, rc, sp, [] => some ⟨cnt, rw, rc, sp⟩
    | cnt, rw, rc, sp, (j, subs) :: rest =>
      let pj := oddPrimes52.getD j 3
      let lpj := logOddPrimes52Hi18.getD j 0
      let divsOdd := extendDivs j pj lpj divs
      let phiOdd := phiD * (pj - 1)
      let logOdd := logD + lpj
      match evalEmitSparse lt (-1) phiOdd divsOdd sp with
      | none => none
      | some spOdd =>
        match evalSubsSparse lt fuel divsOdd phiOdd logOdd 0 (cnt + 1) rw rc spOdd subs with
        | none => none
        | some rSub => evalAccSparse lt fuel divs phiD logD rSub.cnt rSub.rejW rSub.rejCnt rSub.xs rest
  evalSubsSparse (lt : LaneTrie) (fuel : Nat) (divsOdd : List DivRec) (phiOdd : Nat) (logOdd : Int) :
      Nat → Nat → Nat → Nat → List SparseEntry → List OddStoppingTree → Option BranchData
    | _, cnt, rw, rc, sp, [] => some ⟨cnt, rw, rc, sp⟩
    | k, cnt, rw, rc, sp, sub :: rest =>
      let pk := oddPrimes52.getD k 3
      let lpk := logOddPrimes52Hi18.getD k 0
      let divsEven := extendDivs k pk lpk divsOdd
      let phiEven := phiOdd * (pk - 1)
      let logEven := logOdd + lpk
      match evalTreeSparse lt fuel divsEven phiEven logEven k sub with
      | none => none
      | some bd =>
        if Nat.blt ((rc + bd.rejCnt) * OrdS18.toNat) (2 ^ RW) then
          evalSubsSparse lt fuel divsOdd phiOdd logOdd (k + 1)
            (cnt + bd.cnt) (rw + bd.rejW) (rc + bd.rejCnt) (mergeSparse sp bd.xs) rest
        else none

theorem sumRange_indicator_eq_one : ∀ (n r : Nat), r < n →
    sumRange n (fun t => if t == r then 1 else 0) = 1
  | 0, _, hr => by omega
  | m + 1, r, hr => by
    simp only [sumRange]
    by_cases hm : m = r
    · subst hm
      have hz : sumRange m (fun t => if t == m then 1 else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0)]
        · exact sumRange_zero m
        · intro t ht; simp [beq_false_of_ne (show t ≠ m by omega)]
      rw [hz]; simp
    · rw [sumRange_indicator_eq_one m r (by omega)]; simp [beq_false_of_ne hm]

theorem evalTreeSparse_sound {lt : LaneTrie} (hu : LanesUnique lt) :
    ∀ (fuel : Nat) (divs : List DivRec) (phiD : Nat) (logD : Int) (lim : Nat)
      (T : OddStoppingTree) (bd : BranchData),
      evalTreeSparse lt fuel divs phiD logD lim T = some bd →
      VisitSpec lt bd.cnt bd.xs (fun st => visitTreeEven divs phiD logD st T) ∧
      RejBound bd.rejW bd.rejCnt (fun stops => treeGap18 stops lim phiD T) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; unfold evalTreeSparse at h; cases h
  | succ f ih =>
    -- Helper lemma for `evalSubsSparse`:
    have ihSubs : ∀ (divsOdd : List DivRec) (phiOdd : Nat) (logOdd : Int) (k : Nat)
        (subs : List OddStoppingTree) (cnt0 rw0 rc0 : Nat) (sp0 : List SparseEntry)
        (f0 : Nat × Int × CondTrie → Nat × Int × CondTrie) (g0 : List Int → Int) (bd : BranchData),
        VisitSpec lt cnt0 sp0 f0 →
        RejBound rw0 rc0 g0 →
        evalTreeSparse.evalSubsSparse lt f divsOdd phiOdd logOdd k cnt0 rw0 rc0 sp0 subs = some bd →
        VisitSpec lt bd.cnt bd.xs (fun st => visitTreeSubs divsOdd phiOdd logOdd k (f0 st) subs) ∧
        RejBound bd.rejW bd.rejCnt (fun stops => g0 stops + treeGapSubs18 stops phiOdd k subs) := by
      intro divsOdd phiOdd logOdd k subs
      induction subs generalizing k with
      | nil =>
        intro cnt0 rw0 rc0 sp0 f0 g0 bd hv0 hr0 h
        cases h
        exact ⟨hv0, by simpa [treeGapSubs18] using hr0⟩
      | cons sub rest ihs =>
        intro cnt0 rw0 rc0 sp0 f0 g0 bd hv0 hr0 h
        unfold evalTreeSparse.evalSubsSparse at h
        dsimp only at h
        cases hev : evalTreeSparse lt f
            (extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) divsOdd)
            (phiOdd * (oddPrimes52.getD k 3 - 1)) (logOdd + logOddPrimes52Hi18.getD k 0) k sub with
        | none => rw [hev] at h; cases h
        | some bd1 =>
          rw [hev] at h; dsimp only at h
          cases hcap : Nat.blt ((rc0 + bd1.rejCnt) * OrdS18.toNat) (2 ^ RW) with
          | false => rw [hcap] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            rw [hcap] at h; simp only [↓reduceIte] at h
            obtain ⟨hv1, hr1⟩ := ih _ _ _ _ _ _ hev
            have hv01 := visitSpec_comp hv0 hv1
            have hr01 := rejBound_add hr0 hr1 (Nat.blt_eq.mp hcap)
            obtain ⟨hvAll, hrAll⟩ := ihs (k + 1) _ _ _ _ _ _ bd hv01 hr01 h
            refine ⟨hvAll, ?_⟩
            rcases hrAll with ⟨rwf, hrwf, hbf, hgf⟩
            refine ⟨rwf, hrwf, hbf, fun stops hst => ?_⟩
            have h1 := hgf stops hst
            simp only [treeGapSubs18] at h1 ⊢
            omega
    -- Helper lemma for `evalAccSparse`:
    have ihAcc : ∀ (divs : List DivRec) (phiD : Nat) (logD : Int)
        (acc : List (Nat × List OddStoppingTree)) (cnt0 rw0 rc0 : Nat) (sp0 : List SparseEntry)
        (f0 : Nat × Int × CondTrie → Nat × Int × CondTrie) (g0 : List Int → Int) (bd : BranchData),
        VisitSpec lt cnt0 sp0 f0 →
        RejBound rw0 rc0 g0 →
        evalTreeSparse.evalAccSparse lt f divs phiD logD cnt0 rw0 rc0 sp0 acc = some bd →
        VisitSpec lt bd.cnt bd.xs (fun st => visitTreeAcc divs phiD logD (f0 st) acc) ∧
        RejBound bd.rejW bd.rejCnt (fun stops => g0 stops + treeGapAcc18 stops phiD acc) := by
      intro divs phiD logD acc
      induction acc with
      | nil =>
        intro cnt0 rw0 rc0 sp0 f0 g0 bd hv0 hr0 h
        cases h
        exact ⟨hv0, by simpa [treeGapAcc18] using hr0⟩
      | cons pair rest iha =>
        rcases pair with ⟨j, subs⟩
        intro cnt0 rw0 rc0 sp0 f0 g0 bd hv0 hr0 h
        unfold evalTreeSparse.evalAccSparse at h
        dsimp only at h
        cases hem : evalEmitSparse lt (-1) (phiD * (oddPrimes52.getD j 3 - 1))
            (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) sp0 with
        | none => rw [hem] at h; cases h
        | some spOdd =>
          rw [hem] at h; dsimp only at h
          have hvOdd : VisitSpec lt (cnt0 + 1) spOdd
              (fun st => let s1 := f0 st;
                (s1.1 + 1, max s1.2.1 (logD + logOddPrimes52Hi18.getD j 0),
                 emitDivs (-1) (phiD * (oddPrimes52.getD j 3 - 1))
                   (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) s1.2.2)) := by
            intro c0 lg0 tr0 p q b hb01 habs hc
            obtain ⟨hc0, htr0⟩ := hv0 c0 lg0 tr0 p q b hb01 habs hc
            refine ⟨by dsimp only; omega, evalEmitSparse_sound hu (-1) _ _ sp0 spOdd hem c0 lg0 _ p q b hb01 habs htr0⟩
          cases hsub : evalTreeSparse.evalSubsSparse lt f
              (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs)
              (phiD * (oddPrimes52.getD j 3 - 1)) (logD + logOddPrimes52Hi18.getD j 0)
              0 (cnt0 + 1) rw0 rc0 spOdd subs with
          | none => rw [hsub] at h; cases h
          | some rSub =>
            rw [hsub] at h; dsimp only at h
            obtain ⟨hvSub, hrSub⟩ := ihSubs _ _ _ 0 subs _ _ _ _ _ g0 rSub hvOdd hr0 hsub
            obtain ⟨hvAll, hrAll⟩ := iha _ _ _ _ _ _ bd hvSub hrSub h
            refine ⟨hvAll, ?_⟩
            rcases hrAll with ⟨rwf, hrwf, hbf, hgf⟩
            refine ⟨rwf, hrwf, hbf, fun stops hst => ?_⟩
            have h1 := hgf stops hst
            simp only [treeGapAcc18] at h1 ⊢
            omega
    -- Main `.evenNode accepted` step!
    intro divs phiD logD lim T bd h
    cases T with
    | evenNode accepted =>
      unfold evalTreeSparse at h
      by_cases hok : (Nat.ble lim N_REJ && Nat.ble 1 phiD) = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hok
        rcases hok with ⟨hlim, hphi⟩
        cases hem : evalEmitSparse lt 1 phiD divs [] with
        | none => rw [hem] at h; cases h
        | some sp0 =>
          rw [hem] at h
          have hv0 : VisitSpec lt 1 sp0
              (fun st => (st.1 + 1, max st.2.1 logD, emitDivs 1 phiD divs st.2.2)) := by
            intro c0 lg0 tr0 p q b hb01 habs hc
            have hc' : Conforms (fun i => p i + posPart (sparseValAt [] i))
                (fun i => q i + negPart (sparseValAt [] i))
                (fun i => b i ||| sparsePresAt [] i) tr0 lt :=
              (visitSpec_id lt c0 lg0 tr0 p q b hb01 habs hc).2
            exact ⟨rfl, evalEmitSparse_sound hu 1 phiD divs [] sp0 hem c0 lg0 tr0 p q b hb01 habs hc'⟩
          have hr0 : RejBound
              (rejNodeLoop (accepted.map Prod.fst) lim ((OrdS18.toNat + (phiD - 1)) / phiD) lim 0 0).1
              (rejNodeLoop (accepted.map Prod.fst) lim ((OrdS18.toNat + (phiD - 1)) / phiD) lim 0 0).2
              (fun stops => sumRejStops (accepted.map Prod.fst) lim phiD 0 stops 0) := by
            have hloop := rejNodeLoop_spec (accepted.map Prod.fst) lim phiD hlim hphi lim (Nat.le_refl lim)
            rw [hloop]
            refine ⟨sumRejStops_spec_w (accepted.map Prod.fst) lim phiD, ?_, ?_, ?_⟩
            · exact packSum_congr (fun r _ => by unfold sumRejStops_spec_w; rfl)
            · intro r _
              unfold sumRejStops_spec_w
              by_cases hcond : (r < lim && !(accepted.map Prod.fst).contains r) = true
              · simp only [hcond, ↓reduceIte]
                have hq_le : (OrdS18.toNat + (phiD - 1)) / phiD ≤ OrdS18.toNat := by
                  calc (OrdS18.toNat + (phiD - 1)) / phiD
                      ≤ (OrdS18.toNat * phiD + (phiD - 1)) / phiD := by
                        apply Nat.div_le_div_right
                        have := Nat.le_mul_of_pos_right OrdS18.toNat hphi; omega
                    _ = OrdS18.toNat + (phiD - 1) / phiD := by rw [Nat.mul_comm, Nat.mul_add_div hphi]
                    _ = OrdS18.toNat := by rw [Nat.div_eq_of_lt (show phiD - 1 < phiD by omega), Nat.add_zero]
                have hc_ge1 : 1 ≤ sumRange lim (fun t => if !(accepted.map Prod.fst).contains t then 1 else 0) := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hsub : sumRange lim (fun t => if t == r then 1 else 0) ≤
                      sumRange lim (fun t => if !(accepted.map Prod.fst).contains t then 1 else 0) :=
                    sumRange_le_of_le (fun t _ => by
                      by_cases ht : t = r
                      · subst ht; simp only [beq_self_eq_true, hcond.2, ↓reduceIte]; exact Nat.le_refl 1
                      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _)
                  have h1 := sumRange_indicator_eq_one lim r hcond.1
                  omega
                calc (OrdS18.toNat + (phiD - 1)) / phiD ≤ OrdS18.toNat := hq_le
                  _ = 1 * OrdS18.toNat := (Nat.one_mul _).symm
                  _ ≤ _ * OrdS18.toNat := Nat.mul_le_mul_right _ hc_ge1
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
            · intro stops hst
              have hle := sumRejStops_le_rejDot (accepted.map Prod.fst) lim phiD hlim hphi stops hst
              have hweq : packSum RW N_REJ (fun r => if r < lim && !(accepted.map Prod.fst).contains r then
                  (OrdS18.toNat + (phiD - 1)) / phiD else 0) =
                  packSum RW N_REJ (sumRejStops_spec_w (accepted.map Prod.fst) lim phiD) :=
                packSum_congr (fun _ _ => by unfold sumRejStops_spec_w; rfl)
              rw [hweq]; exact hle
          exact ihAcc divs phiD logD accepted _ _ _ _ _ _ bd hv0 hr0 h
      · simp only [hok, Bool.not_false, ↓reduceIte] at h; cases h

/-! ## Section 5E: Top-Level `JksSpec`, `BranchSpec`, `PrefixPlan`, & `TreeMetaTab` Bridge -/

def divsOddTop (j : Nat) : List DivRec :=
  extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) [(0, 1, 0, 1)]

def phiOddTop (j : Nat) : Nat := oddPrimes52.getD j 3 - 1
def logOddTop (j : Nat) : Int := logOddPrimes52Hi18.getD j 0

def divsEvenTop (j k : Nat) : List DivRec :=
  extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) (divsOddTop j)

def phiEvenTop (j k : Nat) : Nat := phiOddTop j * (oddPrimes52.getD k 3 - 1)
def logEvenTop (j k : Nat) : Int := logOddTop j + logOddPrimes52Hi18.getD k 0

def JksSpec (lt : LaneTrie) (j k : Nat) (sub : OddStoppingTree) (bd : BranchData) : Prop :=
  VisitSpec lt bd.cnt bd.xs (fun st => visitTreeEven (divsEvenTop j k) (phiEvenTop j k) (logEvenTop j k) st sub) ∧
  RejBound bd.rejW bd.rejCnt (fun stops => treeGap18 stops k (phiEvenTop j k) sub)

theorem jksSpec_of_eval {lt : LaneTrie} (hu : LanesUnique lt) {j k : Nat} {sub : OddStoppingTree} {bd : BranchData}
    (h : evalTreeSparse lt 4 (divsEvenTop j k) (phiEvenTop j k) (logEvenTop j k) k sub = some bd) :
    JksSpec lt j k sub bd :=
  evalTreeSparse_sound hu 4 _ _ _ _ _ _ h

def SubsSpec (lt : LaneTrie) (j k : Nat) (subs : List OddStoppingTree) (bd : BranchData) : Prop :=
  VisitSpec lt bd.cnt bd.xs (fun st => visitTreeSubs (divsOddTop j) (phiOddTop j) (logOddTop j) k st subs) ∧
  RejBound bd.rejW bd.rejCnt (fun stops => treeGapSubs18 stops (phiOddTop j) k subs)

theorem subsSpec_nil (lt : LaneTrie) (j k : Nat) :
    SubsSpec lt j k [] ⟨0, 0, 0, []⟩ :=
  ⟨visitSpec_id lt, rejBound_zero⟩

theorem subsSpec_cons {lt : LaneTrie} {j k : Nat} {sub : OddStoppingTree} {rest : List OddStoppingTree}
    {bd1 bd2 bdOut : BranchData}
    (h1 : JksSpec lt j k sub bd1) (h2 : SubsSpec lt j (k + 1) rest bd2)
    (hcap : (bd1.rejCnt + bd2.rejCnt) * OrdS18.toNat < 2 ^ RW)
    (heq : bdOut = ⟨bd1.cnt + bd2.cnt, bd1.rejW + bd2.rejW, bd1.rejCnt + bd2.rejCnt, mergeSparse bd1.xs bd2.xs⟩) :
    SubsSpec lt j k (sub :: rest) bdOut := by
  subst heq
  exact ⟨visitSpec_comp h1.1 h2.1, rejBound_add h1.2 h2.2 hcap⟩

def BranchSpec (lt : LaneTrie) (j : Nat) (subs : List OddStoppingTree) (bd : BranchData) : Prop :=
  VisitSpec lt bd.cnt bd.xs (fun st => visitTreeAcc [(0, 1, 0, 1)] 1 0 st [(j, subs)]) ∧
  RejBound bd.rejW bd.rejCnt (fun stops => treeGapAcc18 stops 1 [(j, subs)]) ∧
  isSortedLanes 0 bd.xs = true

theorem branchSpec_of_subs {lt : LaneTrie} (hu : LanesUnique lt) {j : Nat} {subs : List OddStoppingTree}
    {bdSub bdOut : BranchData} {spOdd : List SparseEntry}
    (hsub : SubsSpec lt j 0 subs bdSub)
    (hem : evalEmitSparse lt (-1) (phiOddTop j) (divsOddTop j) [] = some spOdd)
    (hsort : isSortedLanes 0 bdOut.xs = true)
    (heq : bdOut = ⟨1 + bdSub.cnt, bdSub.rejW, bdSub.rejCnt, mergeSparse spOdd bdSub.xs⟩) :
    BranchSpec lt j subs bdOut := by
  subst heq
  have hvOdd : VisitSpec lt 1 spOdd
      (fun st => (st.1 + 1, max st.2.1 (logOddTop j), emitDivs (-1) (phiOddTop j) (divsOddTop j) st.2.2)) := by
    intro c0 lg0 tr0 p q b hb01 habs hc
    have hc' := (visitSpec_id lt c0 lg0 tr0 p q b hb01 habs hc).2
    exact ⟨rfl, evalEmitSparse_sound hu (-1) (phiOddTop j) (divsOddTop j) [] spOdd hem c0 lg0 tr0 p q b hb01 habs hc'⟩
  have hcomp := visitSpec_comp hvOdd hsub.1
  refine ⟨?_, ?_, hsort⟩
  · intro c0 lg0 tr0 p q b hb01 habs hc
    have h1 := hcomp c0 lg0 tr0 p q b hb01 habs hc
    have hphi : 1 * (oddPrimes52.getD j 3 - 1) = phiOddTop j := Nat.one_mul _
    have hlog : (0 : Int) + logOddPrimes52Hi18.getD j 0 = logOddTop j := Int.zero_add _
    simpa only [visitTreeAcc, hphi, hlog, divsOddTop] using h1
  · rcases hsub.2 with ⟨rwf, hrwf, hbf, hgf⟩
    refine ⟨rwf, hrwf, hbf, fun stops hst => ?_⟩
    have hphi : 1 * (oddPrimes52.getD j 3 - 1) = phiOddTop j := Nat.one_mul _
    simpa only [treeGapAcc18, hphi, Int.add_zero] using hgf stops hst

/-- Additive lemmas for `visitTreeAcc` and `treeGapAcc18` under list append! -/
theorem visitTreeAcc_append (divs : List DivRec) (phiD : Nat) (logD : Int) :
    ∀ (xs ys : List (Nat × List OddStoppingTree)) (st : Nat × Int × CondTrie),
      visitTreeAcc divs phiD logD st (xs ++ ys) =
        visitTreeAcc divs phiD logD (visitTreeAcc divs phiD logD st xs) ys
  | [], _, _ => rfl
  | (j, subs) :: xs, ys, st => by
    simp only [List.cons_append, visitTreeAcc]
    exact visitTreeAcc_append divs phiD logD xs ys _

theorem treeGapAcc18_append (stops : List Int) (phi : Nat) :
    ∀ (xs ys : List (Nat × List OddStoppingTree)),
      treeGapAcc18 stops phi (xs ++ ys) = treeGapAcc18 stops phi xs + treeGapAcc18 stops phi ys
  | [], ys => by simp [treeGapAcc18]
  | (j, subs) :: xs, ys => by
    simp only [List.cons_append, treeGapAcc18, treeGapAcc18_append stops phi xs ys]
    omega

/-- Packed running state along a `PrefixPlan`! -/
structure PState where
  cnt : Nat
  rejW : Nat
  rejCnt : Nat
  maxAbs : Nat
  posVec : Nat
  negVec : Nat
  presBit : Nat

def PState.rootInit : PState :=
  ⟨1, 0, 0, OrdS18.toNat, OrdS18.toNat, 0, 1⟩

def PState.addBranch (st : PState) (bd : BranchData) : PState :=
  let pk := packSparseDC 10 bd.xs
  ⟨st.cnt + bd.cnt, st.rejW + bd.rejW, st.rejCnt + bd.rejCnt,
   st.maxAbs + maxAbsSparse bd.xs, st.posVec + pk.1, st.negVec + pk.2.1, st.presBit ||| pk.2.2⟩

/-- Target upper-bound record for a unique `DagNode` `T`. -/
def TreeBounds (T : OddStoppingTree) (aM lA pM lP : Int) (rejW rejCnt : Nat) : Prop :=
  (let r := computeTreeMoments18 T
   r.1 ≤ aM ∧ r.2.1 ≤ lA ∧ r.2.2.1 ≤ pM ∧ r.2.2.2.1 ≤ lP) ∧
  (match T with
   | .evenNode acc =>
     ∀ stops : List Int, (∀ s ∈ stops, 0 ≤ s) →
       treeGapAcc18 stops 1 acc ≤ rejDot stops rejW / OrdS18 + (rejCnt : Int))

/-- Soundness invariant carried down a `PrefixPlan`: `st` faithfully represents `.evenNode acc`! -/
def PStateMatches (lt : LaneTrie) (acc : List (Nat × List OddStoppingTree)) (st : PState) : Prop :=
  ∃ p q b : Nat → Nat,
    st.posVec = packSum W N_LANES p ∧
    st.negVec = packSum W N_LANES q ∧
    st.presBit = packSum W N_LANES b ∧
    (∀ i < N_LANES, p i ≤ st.maxAbs) ∧
    (∀ i < N_LANES, q i ≤ st.maxAbs) ∧
    (∀ i, b i ≤ 1) ∧
    (∀ i, b i = 0 → p i = 0 ∧ q i = 0) ∧
    (let res := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) (.evenNode acc)
     res.1 = st.cnt ∧ Conforms p q b res.2.2 lt) ∧
    RejBound st.rejW st.rejCnt (fun stops => treeGapAcc18 stops 1 acc)

theorem pStateMatches_root {lt : LaneTrie} (hu : LanesUnique lt)
    (hl0 : lt.lookup 54 0 = some (0, 0, 1, 1)) :
    PStateMatches lt [] PState.rootInit := by
  let p0 : Nat → Nat := fun i => if i == 0 then OrdS18.toNat else 0
  let q0 : Nat → Nat := fun _ => 0
  let b0 : Nat → Nat := fun i => if i == 0 then 1 else 0
  have h0N : 0 < N_LANES := by decide
  refine ⟨p0, q0, b0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rejBound_zero⟩
  · dsimp only [PState.rootInit, p0]; rw [packSum_single (W := W) h0N]; simp
  · dsimp only [PState.rootInit, q0]; exact (packSum_zero W N_LANES).symm
  · dsimp only [PState.rootInit, b0]; rw [packSum_single (W := W) h0N]; simp
  · intro i _; dsimp only [p0, PState.rootInit]; split <;> omega
  · intro i _; exact Nat.zero_le _
  · intro i; dsimp only [b0]; split <;> omega
  · intro i h; dsimp only [b0, p0, q0] at h ⊢
    by_cases hi : i = 0
    · subst hi; simp at h
    · simp [beq_false_of_ne hi]
  · simp only [visitTreeEven, visitTreeAcc, emitDivs, List.foldl_cons, List.foldl_nil]
    refine ⟨rfl, ?_⟩
    have hv : ((1 : Int) * OrdS18 * (1 : Nat)) / (1 : Nat) = OrdS18 := by decide
    have hstep := Conforms_addTerm hu (Conforms_empty_zero lt) hl0 (v := OrdS18)
    rw [hv]
    refine Conforms_congr hstep ?_
    have htriv : ∀ l : LaneTrie, AllLanesIn (fun i =>
        (if i == 0 then 0 + posPart OrdS18 else 0) = p0 i ∧
        (if i == 0 then 0 + negPart OrdS18 else 0) = q0 i ∧
        (if i == 0 then 1 else 0) = b0 i) l := by
      intro l; induction l with
      | empty => trivial
      | node oe l0 l1 ih0 ih1 =>
        refine ⟨?_, ih0, ih1⟩
        cases oe with
        | none => trivial
        | some x =>
          have hp : posPart OrdS18 = OrdS18.toNat := rfl
          have hn : negPart OrdS18 = 0 := rfl
          dsimp only [p0, q0, b0]; split <;> simp [hp, hn]
    exact htriv lt

theorem pStateMatches_addBranch {lt : LaneTrie} {acc : List (Nat × List OddStoppingTree)}
    {st : PState} {j : Nat} {subs : List OddStoppingTree} {bd : BranchData}
    (hm : PStateMatches lt acc st)
    (hbr : BranchSpec lt j subs bd)
    (hcapRej : (st.rejCnt + bd.rejCnt) * OrdS18.toNat < 2 ^ RW) :
    PStateMatches lt (acc ++ [(j, subs)]) (st.addBranch bd) := by
  rcases hm with ⟨p, q, b, hpv, hqv, hbv, hpM, hqM, hb01, habs, ⟨hcnt, hconf⟩, hrej⟩
  rcases hbr with ⟨hvis, hbrej, hsort⟩
  have hpk := packSparseFold_spec 0 bd.xs hsort
  rw [← packSparseDC_eq_fold 10 bd.xs] at hpk
  have hW : 0 < W := by decide
  have h1W : 1 < 2 ^ W := by decide
  have hb_lt : ∀ i < N_LANES, b i < 2 ^ W := fun i _ => by have := hb01 i; omega
  have hsp_lt : ∀ i < N_LANES, sparsePresAt bd.xs i < 2 ^ W := fun i _ => by
    have := sparsePresAt_le_one bd.xs i; omega
  have hmabs := maxAbsSparse_bound 0 bd.xs hsort
  refine ⟨fun i => p i + posPart (sparseValAt bd.xs i),
          fun i => q i + negPart (sparseValAt bd.xs i),
          fun i => b i ||| sparsePresAt bd.xs i,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PState.addBranch, hpv, hpk, packSum_add]
  · simp only [PState.addBranch, hqv, hpk, packSum_add]
  · simp only [PState.addBranch, hbv, hpk, packSum_or hW hb_lt hsp_lt]
  · intro i hi; have := hpM i hi; have := (hmabs i hi).1; simp only [PState.addBranch]; omega
  · intro i hi; have := hqM i hi; have := (hmabs i hi).2.1; simp only [PState.addBranch]; omega
  · intro i; exact or_le_one (hb01 i) (sparsePresAt_le_one bd.xs i)
  · intro i h0
    obtain ⟨hbz, hsz⟩ := (or_eq_zero_iff (hb01 i) (sparsePresAt_le_one bd.xs i)).mp h0
    obtain ⟨hp0, hq0⟩ := habs i hbz
    have hv0 := sparseValAt_zero_of_pres_zero bd.xs i hsz
    simp [hp0, hq0, hv0, posPart, negPart]
  · simp only [visitTreeEven] at hcnt hconf ⊢
    rw [visitTreeAcc_append]
    rcases hvac : visitTreeAcc [(0, 1, 0, 1)] 1 0 (0 + 1, max 0 0, emitDivs 1 1 [(0, 1, 0, 1)] CondTrie.empty) acc with ⟨c1, lg1, tr1⟩
    rw [hvac] at hcnt hconf
    dsimp only at hcnt hconf
    have hstep := hvis c1 lg1 tr1 p q b hb01 habs hconf
    dsimp only at hstep
    refine ⟨by simp only [PState.addBranch]; omega, hstep.2⟩
  · have hsum := rejBound_add hrej hbrej hcapRej
    rcases hsum with ⟨rwf, hrwf, hbf, hgf⟩
    refine ⟨rwf, hrwf, hbf, fun stops hst => ?_⟩
    dsimp only
    rw [treeGapAcc18_append]
    exact hgf stops hst

theorem treeBounds_of_pStateMatches {lt : LaneTrie} {acc : List (Nat × List OddStoppingTree)}
    {st : PState} {aM lA pM lP : Int} {rejW rejCnt : Nat}
    (hwf : checkLaneTrieWF lt = true)
    (hrSum : sumRange N_LANES (metaRAt lt.collect) < 1 <<< 76)
    (hlgSum : sumRange N_LANES (metaLogAt lt.collect) < 1 <<< 78)
    (hrlSum : sumRange N_LANES (metaRLogAt lt.collect) < 1 <<< 78)
    (hm : PStateMatches lt acc st)
    (hrej : st.rejW = rejW ∧ st.rejCnt = rejCnt)
    (hchk : checkPackedMoments (buildRev4 lt.collect) st.cnt st.maxAbs st.posVec st.negVec st.presBit aM lA pM lP = true) :
    TreeBounds (.evenNode acc) aM lA pM lP rejW rejCnt := by
  rcases hm with ⟨p, q, b, hpv, hqv, hbv, hpM, hqM, hb01, habs, ⟨hcnt, hconf⟩, hrb⟩
  rw [hpv, hqv, hbv] at hchk
  have hmom := checkPackedMoments_sound hwf hrSum hlgSum hrlSum hconf
    (fun i _ => hb01 i) (fun i _ => habs i) hpM hqM hchk
  refine ⟨?_, ?_⟩
  · unfold computeTreeMoments18
    dsimp only
    rw [hcnt]; exact hmom
  · rcases hrb with ⟨_, _, _, hgf⟩
    rw [hrej.1, hrej.2] at hgf
    exact hgf

/-! ## Section 5F: Fast `O(N)` `sumRange`, Batch Checkers, `PlanTree`, and `checkTreeMetaEntry_of_bounds` -/

/-- `O(N)` tail-recursive list sum map so `decide +kernel` avoids `O(N^2)` `List.getD`. -/
def listSumMap {α : Type} (f : α → Nat) : List α → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => listSumMap f xs (acc + f x)

theorem listSumMap_acc {α : Type} (f : α → Nat) : ∀ (xs : List α) (acc : Nat),
    listSumMap f xs acc = acc + listSumMap f xs 0
  | [], acc => by simp [listSumMap]
  | x :: xs, acc => by
    simp only [listSumMap]
    rw [listSumMap_acc f xs (acc + f x), listSumMap_acc f xs (0 + f x)]
    omega

theorem listSumMap_append {α : Type} (f : α → Nat) : ∀ (xs ys : List α),
    listSumMap f (xs ++ ys) 0 = listSumMap f xs 0 + listSumMap f ys 0
  | [], ys => by simp [listSumMap]
  | x :: xs, ys => by
    simp only [List.cons_append, listSumMap, Nat.zero_add]
    rw [listSumMap_acc f (xs ++ ys) (f x), listSumMap_acc f xs (f x), listSumMap_append f xs ys]
    omega

theorem sumRange_getD_eq_listSumMap {α : Type} (d : α) (f : α → Nat) (xs : List α) :
    sumRange xs.length (fun i => f (xs.getD i d)) = listSumMap f xs 0 := by
  have hpref : ∀ n ≤ xs.length,
      sumRange n (fun i => f (xs.getD i d)) = listSumMap f (xs.take n) 0 := by
    intro n
    induction n with
    | zero => intro _; simp [sumRange, listSumMap]
    | succ k ih =>
      intro hlt
      simp only [sumRange]
      rw [ih (by omega), list_take_succ_getD d xs k (by omega), listSumMap_append]
      simp [listSumMap]
  have h := hpref xs.length (Nat.le_refl xs.length)
  rwa [List.take_length] at h

/-- Monotonicity of `ceilDiv` over ALL `Int`s for positive denominator `dd + 1`. -/
theorem ceilDiv_mono_all {a b : Int} {dd : Nat} (hab : a ≤ b) :
    ceilDiv a (Int.ofNat (dd + 1)) ≤ ceilDiv b (Int.ofNat (dd + 1)) := by
  cases a with
  | ofNat na =>
    cases b with
    | ofNat nb =>
      simp only [ceilDiv]
      have hnab : na ≤ nb := Int.ofNat_le.mp hab
      exact Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right hnab dd))
    | negSucc nb =>
      have h1 : (0 : Int) ≤ Int.ofNat na := Int.natCast_nonneg na
      have h2 : Int.negSucc nb < 0 := Int.negSucc_lt_zero nb
      omega
  | negSucc na =>
    cases b with
    | ofNat nb =>
      simp only [ceilDiv]
      have hneg : -Int.negSucc na = Int.ofNat (na + 1) := rfl
      rw [hneg]
      have hpos : (0 : Int) ≤ Int.ofNat (na + 1) / Int.ofNat (dd + 1) :=
        Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have h2 : (0 : Int) ≤ Int.ofNat ((nb + dd) / (dd + 1)) := Int.natCast_nonneg _
      omega
    | negSucc nb =>
      simp only [ceilDiv]
      have h1 : -Int.negSucc na = Int.ofNat (na + 1) := rfl
      have h2 : -Int.negSucc nb = Int.ofNat (nb + 1) := rfl
      rw [h1, h2]
      have hd1 : Int.ofNat (na + 1) / Int.ofNat (dd + 1) = Int.ofNat ((na + 1) / (dd + 1)) := rfl
      have hd2 : Int.ofNat (nb + 1) / Int.ofNat (dd + 1) = Int.ofNat ((nb + 1) / (dd + 1)) := rfl
      rw [hd1, hd2]
      have hba : nb ≤ na := by
        have h' : -(na + 1 : Int) ≤ -(nb + 1 : Int) := hab
        omega
      have hle : (nb + 1) / (dd + 1) ≤ (na + 1) / (dd + 1) :=
        Nat.div_le_div_right (Nat.add_le_add_right hba 1)
      have hleI : Int.ofNat ((nb + 1) / (dd + 1)) ≤ Int.ofNat ((na + 1) / (dd + 1)) :=
        Int.ofNat_le.mpr hle
      exact Int.neg_le_neg hleI

/-- Batch Stage-1 (`JksSpec`) checker! -/
def checkJksBatch (lt : LaneTrie) : List (Nat × Nat × OddStoppingTree × BranchData) → Bool
  | [] => true
  | (j, k, sub, bd) :: rest =>
    (evalTreeSparse lt 4 (divsEvenTop j k) (phiEvenTop j k) (logEvenTop j k) k sub == some bd) &&
    checkJksBatch lt rest

def JksBatchHolds (lt : LaneTrie) : List (Nat × Nat × OddStoppingTree × BranchData) → Prop
  | [] => True
  | (j, k, sub, bd) :: rest => JksSpec lt j k sub bd ∧ JksBatchHolds lt rest

theorem checkJksBatch_sound {lt : LaneTrie} (hu : LanesUnique lt) :
    ∀ items, checkJksBatch lt items = true → JksBatchHolds lt items
  | [], _ => trivial
  | (j, k, sub, bd) :: rest, h => by
    simp only [checkJksBatch, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨jksSpec_of_eval hu h.1, checkJksBatch_sound hu rest h.2⟩

/-- Batch Stage-2A (`BranchSpec`) checker from Stage-1 `JksSpec`s! -/
def foldSubsBD : List BranchData → Option BranchData
  | [] => some ⟨0, 0, 0, []⟩
  | bd :: rest =>
    match foldSubsBD rest with
    | none => none
    | some r =>
      if Nat.blt ((bd.rejCnt + r.rejCnt) * OrdS18.toNat) (2 ^ RW) then
        some ⟨bd.cnt + r.cnt, bd.rejW + r.rejW, bd.rejCnt + r.rejCnt, mergeSparse bd.xs r.xs⟩
      else none

def JksListValid (lt : LaneTrie) (j : Nat) : Nat → List (OddStoppingTree × BranchData) → Prop
  | _, [] => True
  | k, (sub, bd) :: rest => JksSpec lt j k sub bd ∧ JksListValid lt j (k + 1) rest

theorem subsSpec_of_foldSubsBD {lt : LaneTrie} {j : Nat} :
    ∀ (k : Nat) (pairs : List (OddStoppingTree × BranchData)) (bdOut : BranchData),
      JksListValid lt j k pairs →
      foldSubsBD (pairs.map Prod.snd) = some bdOut →
      SubsSpec lt j k (pairs.map Prod.fst) bdOut
  | k, [], bdOut, _, h => by
    cases h; exact subsSpec_nil lt j k
  | k, (sub, bd) :: rest, bdOut, hJks, h => by
    simp only [List.map_cons, foldSubsBD] at h
    cases hf : foldSubsBD (rest.map Prod.snd) with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h; dsimp only at h
      cases hcap : Nat.blt ((bd.rejCnt + r.rejCnt) * OrdS18.toNat) (2 ^ RW) with
      | false => rw [hcap] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        rw [hcap] at h; simp only [↓reduceIte] at h
        cases h
        exact subsSpec_cons hJks.1 (subsSpec_of_foldSubsBD (k + 1) rest r hJks.2 hf)
          (Nat.blt_eq.mp hcap) rfl

def checkBranchBuild (lt : LaneTrie) (j : Nat) (bds : List BranchData) (bdOut : BranchData) : Bool :=
  match evalEmitSparse lt (-1) (phiOddTop j) (divsOddTop j) [], foldSubsBD bds with
  | some spOdd, some bdSub =>
    (bdOut == ⟨1 + bdSub.cnt, bdSub.rejW, bdSub.rejCnt, mergeSparse spOdd bdSub.xs⟩) &&
    isSortedLanes 0 bdOut.xs
  | _, _ => false

theorem branchSpec_of_checkBranchBuild {lt : LaneTrie} (hu : LanesUnique lt)
    {j : Nat} {pairs : List (OddStoppingTree × BranchData)} {bdOut : BranchData}
    (hJks : JksListValid lt j 0 pairs)
    (hchk : checkBranchBuild lt j (pairs.map Prod.snd) bdOut = true) :
    BranchSpec lt j (pairs.map Prod.fst) bdOut := by
  unfold checkBranchBuild at hchk
  cases hem : evalEmitSparse lt (-1) (phiOddTop j) (divsOddTop j) [] with
  | none => rw [hem] at hchk; cases hchk
  | some spOdd =>
    rw [hem] at hchk
    cases hf : foldSubsBD (pairs.map Prod.snd) with
    | none => rw [hf] at hchk; cases hchk
    | some bdSub =>
      rw [hf] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      exact branchSpec_of_subs hu (subsSpec_of_foldSubsBD 0 pairs bdSub hJks hf) hem hchk.2 hchk.1

def checkBranchBatch (lt : LaneTrie) :
    List (Nat × List (OddStoppingTree × BranchData) × BranchData) → Bool
  | [] => true
  | (j, pairs, bdOut) :: rest =>
    checkBranchBuild lt j (pairs.map Prod.snd) bdOut && checkBranchBatch lt rest

def BranchBatchJks (lt : LaneTrie) :
    List (Nat × List (OddStoppingTree × BranchData) × BranchData) → Prop
  | [] => True
  | (j, pairs, _) :: rest => JksListValid lt j 0 pairs ∧ BranchBatchJks lt rest

def BranchBatchHolds (lt : LaneTrie) :
    List (Nat × List (OddStoppingTree × BranchData) × BranchData) → Prop
  | [] => True
  | (j, pairs, bdOut) :: rest => BranchSpec lt j (pairs.map Prod.fst) bdOut ∧ BranchBatchHolds lt rest

theorem checkBranchBatch_sound {lt : LaneTrie} (hu : LanesUnique lt) :
    ∀ items, BranchBatchJks lt items → checkBranchBatch lt items = true → BranchBatchHolds lt items
  | [], _, _ => trivial
  | (_, _, _) :: rest, hJks, hchk => by
    simp only [checkBranchBatch, Bool.and_eq_true] at hchk
    exact ⟨branchSpec_of_checkBranchBuild hu hJks.1 hchk.1,
           checkBranchBatch_sound hu rest hJks.2 hchk.2⟩

/-- Stage-2B Prefix-sharing `PlanTree` evaluator + soundness! -/
inductive PlanTree where
  | done
  | check (aM lA pM lP : Int) (rejW rejCnt : Nat) (next : PlanTree)
  | push (j : Nat) (subs : List OddStoppingTree) (bd : BranchData) (sub : PlanTree) (next : PlanTree)

def checkPlanTree (rv : Rev4) (st : PState) : PlanTree → Bool
  | .done => true
  | .check aM lA pM lP rejW rejCnt next =>
    checkPackedMoments rv st.cnt st.maxAbs st.posVec st.negVec st.presBit aM lA pM lP &&
    (st.rejW == rejW) && (st.rejCnt == rejCnt) &&
    checkPlanTree rv st next
  | .push _ _ bd sub next =>
    Nat.blt ((st.rejCnt + bd.rejCnt) * OrdS18.toNat) (2 ^ RW) &&
    checkPlanTree rv (st.addBranch bd) sub &&
    checkPlanTree rv st next

def PlanBranchesValid (lt : LaneTrie) : PlanTree → Prop
  | .done => True
  | .check _ _ _ _ _ _ next => PlanBranchesValid lt next
  | .push j subs bd sub next =>
    BranchSpec lt j subs bd ∧ PlanBranchesValid lt sub ∧ PlanBranchesValid lt next

def PlanBoundsHold (acc : List (Nat × List OddStoppingTree)) : PlanTree → Prop
  | .done => True
  | .check aM lA pM lP rejW rejCnt next =>
    TreeBounds (.evenNode acc) aM lA pM lP rejW rejCnt ∧ PlanBoundsHold acc next
  | .push j subs _ sub next =>
    PlanBoundsHold (acc ++ [(j, subs)]) sub ∧ PlanBoundsHold acc next

theorem checkPlanTree_sound {lt : LaneTrie}
    (hwf : checkLaneTrieWF lt = true)
    (hrSum : sumRange N_LANES (metaRAt lt.collect) < 1 <<< 76)
    (hlgSum : sumRange N_LANES (metaLogAt lt.collect) < 1 <<< 78)
    (hrlSum : sumRange N_LANES (metaRLogAt lt.collect) < 1 <<< 78)
    {rv : Rev4} (hrv : rv = buildRev4 lt.collect) :
    ∀ (pt : PlanTree) (acc : List (Nat × List OddStoppingTree)) (st : PState),
      PStateMatches lt acc st →
      PlanBranchesValid lt pt →
      checkPlanTree rv st pt = true →
      PlanBoundsHold acc pt
  | .done, _, _, _, _, _ => trivial
  | .check aM lA pM lP rejW rejCnt next, acc, st, hm, hbr, hchk => by
    simp only [checkPlanTree, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hmom, hrw⟩, hrc⟩, hnext⟩
    rw [hrv] at hmom
    exact ⟨treeBounds_of_pStateMatches hwf hrSum hlgSum hrlSum hm ⟨hrw, hrc⟩ hmom,
           checkPlanTree_sound hwf hrSum hlgSum hrlSum hrv next acc st hm hbr hnext⟩
  | .push j subs bd sub next, acc, st, hm, hbr, hchk => by
    simp only [checkPlanTree, Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨hcap, hsub⟩, hnext⟩
    exact ⟨checkPlanTree_sound hwf hrSum hlgSum hrlSum hrv sub (acc ++ [(j, subs)]) (st.addBranch bd)
             (pStateMatches_addBranch hm hbr.1 hcap) hbr.2.1 hsub,
           checkPlanTree_sound hwf hrSum hlgSum hrlSum hrv next acc st hm hbr.2.2 hnext⟩

/-- Final bridge lemma: combines `TreeCerts.sharedTrees_valid` + `TreeBounds` + 1-ms scalar checks
    to conclude `checkTreeMetaEntry e tm = true`! -/
theorem checkTreeMetaEntry_of_bounds {e : TreeCertEntry} {tm : TreeMetaEntry}
    {aM lA pM lP : Int} {rejW rejCnt : Nat} {stops : List Int}
    (hBase : (tm.numPrimes == e.numPrimes && tm.wCap == e.wCap && bleInt 0 tm.gapHi) = true ∧
      OddStoppingTree.checkWellFormed e.numPrimes e.tree = true ∧
      Nat.ble 1 e.wCap = true ∧
      Nat.ble (OddStoppingTree.treeExactMaxWeight e.numPrimes e.tree) e.wCap = true)
    (hBounds : TreeBounds e.tree aM lA pM lP rejW rejCnt)
    (hStops : computeTreeStops18 e.numPrimes = stops)
    (hStopsNN : ∀ s ∈ stops, 0 ≤ s)
    (hScalars :
      Nat.ble e.numPrimes 52 &&
      tm.absMass.isWF && tm.logAbs.isWF && tm.primMass.isWF && tm.logPrim.isWF &&
      (let loc := match e.tree with | .evenNode acc => sumRejStops (acc.map Prod.fst) e.numPrimes 1 0 stops 0
       bleInt (ceilDiv (loc + rejDot stops rejW / OrdS18 + (rejCnt : Int)) S18_TO_10) tm.gapHi) &&
      leS18SciHi aM tm.absMass &&
      leS18SciHi lA tm.logAbs &&
      leS18SciHi pM tm.primMass &&
      leS18SciHi lP tm.logPrim = true) :
    checkTreeMetaEntry e tm = true := by
  rcases hBase with ⟨hbm, hwf, hw1, hwt⟩
  simp only [Bool.and_eq_true] at hbm hScalars
  rcases hbm with ⟨⟨hnp, hwc⟩, hgap0⟩
  rcases hScalars with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp52, hwf1⟩, hwf2⟩, hwf3⟩, hwf4⟩, hgapHi⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩
  rcases hBounds with ⟨⟨hb1, hb2, hb3, hb4⟩, hgapAcc⟩
  unfold checkTreeMetaEntry checkTreeGapOnly
  simp only [hnp, hwc, hnp52, hw1, hwf, hwt, hgap0, hwf1, hwf2, hwf3, hwf4, Bool.true_and, Bool.and_eq_true]
  refine ⟨?_, ⟨⟨⟨leS18SciHi_mono hb1 hm1, leS18SciHi_mono hb2 hm2⟩, leS18SciHi_mono hb3 hm3⟩, leS18SciHi_mono hb4 hm4⟩⟩
  rw [hStops]
  cases ht : e.tree with
  | evenNode acc =>
    rw [ht] at hgapAcc hgapHi
    dsimp only at hgapHi
    simp only [treeGap18]
    have hacc_le := hgapAcc stops hStopsNN
    have hsum_le : sumRejStops (acc.map Prod.fst) e.numPrimes 1 0 stops 0 + treeGapAcc18 stops 1 acc ≤
        sumRejStops (acc.map Prod.fst) e.numPrimes 1 0 stops 0 + rejDot stops rejW / OrdS18 + (rejCnt : Int) := by
      omega
    have hcd := ceilDiv_mono_all (dd := 99999999) hsum_le
    have hS10 : Int.ofNat (99999999 + 1) = S18_TO_10 := rfl
    rw [hS10] at hcd
    simp only [bleInt_eq_true_iff] at hgapHi ⊢
    exact Int.le_trans hcd hgapHi

end BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore
