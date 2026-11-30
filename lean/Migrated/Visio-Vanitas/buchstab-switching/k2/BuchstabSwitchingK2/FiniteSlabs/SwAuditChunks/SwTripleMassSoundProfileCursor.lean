import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def profileSubNum (q : RatQ) (f t : ℕ) : ℤ := q.num * (f : ℤ) - ((t * q.den : ℕ) : ℤ)

def profileKMax (b : RatQ) (fQ fR j : ℕ) :=
  ((profileSubNum b fQ (j-1)).toNat * fR - 1) / (2 * (b.den * fQ)) + 1

def profileK0 (fQ fR yf yfR j : ℕ) :=
  if j ≤ yf then yfR + 1 else max (yfR + 1) (j * fR / fQ + 1)

def profileSplitCap (a b : RatQ) (fQ fR j : ℕ) :=
  min (profileKMax b fQ fR j + 1)
    ((ceilDivN ((profileSubNum a fQ j).toNat * fR) (a.den * fQ) + 2) / 2)

theorem profileSubNum_antitone (q : RatQ) (f : ℕ) : Antitone (profileSubNum q f) := by
  intro i j hij
  unfold profileSubNum
  apply sub_le_sub_left
  exact_mod_cast Nat.mul_le_mul_right q.den hij

theorem profileKMax_antitone (b : RatQ) (fQ fR : ℕ) : Antitone (profileKMax b fQ fR) := by
  intro i j hij
  unfold profileKMax
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  exact Nat.mul_le_mul_right _ (Int.toNat_le_toNat ((profileSubNum_antitone b fQ) (Nat.sub_le_sub_right hij 1)))

theorem profileK0_monotone (fQ fR yf yfR : ℕ) : Monotone (profileK0 fQ fR yf yfR) := by
  intro i j hij
  unfold profileK0
  by_cases hi : i ≤ yf
  · by_cases hj : j ≤ yf <;> simp only [hi,hj,↓reduceIte] <;> omega
  · have hj : ¬ j ≤ yf := by omega
    simp only [hi,hj,↓reduceIte]
    exact max_le_max_left _ (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) _)

theorem profileSplitCap_antitone (a b : RatQ) (fQ fR : ℕ) : Antitone (profileSplitCap a b fQ fR) := by
  intro i j hij
  apply min_le_min (Nat.add_le_add_right ((profileKMax_antitone b fQ fR) hij) _)
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  unfold ceilDivN
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (Int.toNat_le_toNat ((profileSubNum_antitone a fQ) hij))

theorem FwdPtrOk.mono {ks ke b b' : ℕ} {rows p : List RRow}
    (h : FwdPtrOk ks ke rows p b) (hle : b ≤ b') : FwdPtrOk ks ke rows p b' := by
  obtain ⟨d,hp,hd,hb⟩ := h
  exact ⟨d,hp,hd,hb.trans hle⟩

private theorem seekRev_eq_nil_of_lt (t : ℕ) (p : List RRow)
    (h : ∀ r ∈ p, t < r.k) : seekRev t p = [] := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    have hr : ¬ r.k ≤ t := not_le.mpr (h r (List.mem_cons_self ..))
    simpa only [seekRev, hr, ↓reduceIte] using ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem RevPtrOk.seek_head {ks ke b t : ℕ} {rows p : List RRow}
    (hord : RRevOrdered ks ke rows) (hsk : ks - 1 ≤ ke) (h : RevPtrOk ks ke rows p b)
    (ht : t ≤ b) : RevPtrOk ks ke rows (seekRev t p) t ∧ headRow (seekRev t p) = rowAtRev ke rows t := by
  obtain ⟨hnext,hgood⟩ := h.seek hord hsk ht
  refine ⟨hnext, ?_⟩
  by_cases hge : ks-1 ≤ t
  · exact hgood hge
  obtain ⟨d,rfl,_,_⟩ := h
  have hbad (r : RRow) (hr : r ∈ rows.drop d) : t < r.k := by
    have hr' : r ∈ rows := List.mem_of_mem_drop hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr'
    rw [hord.2 i hi]
    have hl := hord.1
    omega
  have hout : rows.length ≤ ke - t := by rw [hord.1]; omega
  simp only [seekRev_eq_nil_of_lt t _ hbad, headRow, rowAtRev, List.getD,
    List.getElem?_eq_none hout, Option.getD_none]

structure ProfilePointers where
  pMax : List RRow
  pSp : List RRow
  pBlk1 : List RRow
  pBlk0 : List RRow
  pK0 : List RRow

def profileBlockEnd (km bs : ℕ) := (km - 1) / bs * bs
def profilePrevEnd (km bs : ℕ) := ((km - 1) / bs - 1) * bs

structure ProfilePointers.Valid (p : ProfilePointers) (ks ke : ℕ) (rows : List RRow)
    (k0 km cap bs : ℕ) : Prop where
  top : RevPtrOk ks ke rows p.pMax (min ke km)
  split : RevPtrSpOk ks ke rows p.pSp (min ke (cap - 1))
  blk1 : RevPtrOk ks ke rows p.pBlk1 (min ke (profileBlockEnd km bs))
  blk0 : RevPtrOk ks ke rows p.pBlk0 (min ke (profilePrevEnd km bs))
  lo : FwdPtrOk ks ke rows p.pK0 (k0 - 1)

theorem ProfilePointers.Valid.advance {p : ProfilePointers} {ks ke k0 k0' km km' cap cap' bs : ℕ}
    {rows : List RRow} (h : p.Valid ks ke rows k0 km cap bs)
    (hl : k0 ≤ k0') (hm : km' ≤ km) (hc : cap' ≤ cap) : p.Valid ks ke rows k0' km' cap' bs := by
  have hx : (km'-1)/bs ≤ (km-1)/bs := Nat.div_le_div_right (Nat.sub_le_sub_right hm 1)
  exact ⟨h.top.mono (min_le_min_left _ hm), h.split.mono (min_le_min_left _ (Nat.sub_le_sub_right hc 1)),
    h.blk1.mono (min_le_min_left _ (Nat.mul_le_mul_right _ hx)),
    h.blk0.mono (min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hx 1))),
    h.lo.mono (Nat.sub_le_sub_right hl 1)⟩

theorem ProfilePointers.valid_init {ks ke k0 km cap bs : ℕ} {rows p0 : List RRow}
    (ho : RRevOrdered ks ke rows) (hf : FwdPtrOk ks ke rows p0 (k0 - 1)) :
    (ProfilePointers.mk rows rows rows rows p0).Valid ks ke rows k0 km cap bs := by
  have hi := RevPtrOk.init ho
  exact ⟨hi.mono (min_le_left _ _), RevPtrSpOk.init ho (min_le_left _ _),
    hi.mono (min_le_left _ _), hi.mono (min_le_left _ _), hf⟩

def ProfilePointers.read (p : ProfilePointers) (k0 km cap bs : ℕ) (p0 : List RRow) (useBase : Bool) :
    ProfilePointers :=
  ⟨seekRev km p.pMax, seekRev (max k0 cap - 1) p.pSp, seekRev (profileBlockEnd km bs) p.pBlk1,
    if (km-1)/bs > 0 && k0 ≤ profileBlockEnd km bs then seekRev (profilePrevEnd km bs) p.pBlk0 else p.pBlk0,
    if useBase then p0 else seekFwd (k0-1) p.pK0⟩

theorem ProfilePointers.Valid.read_rows {p : ProfilePointers} {ks ke k0 km cap bs : ℕ}
    {rows p0 : List RRow} {useBase : Bool} (h : p.Valid ks ke rows k0 km cap bs)
    (ho : RRevOrdered ks ke rows) (hks : 1 ≤ ks) (hlo : ks ≤ k0) (hlm : k0 ≤ km) (hm : km ≤ ke)
    (hcap : cap ≤ km + 1)
    (hbase : useBase = true → FwdPtrOk ks ke rows p0 (k0-1) ∧ headRow p0 = rowAtRev ke rows (k0-1)) :
    let r := p.read k0 km cap bs p0 useBase
    r.Valid ks ke rows k0 km cap bs ∧
    headRow r.pK0 = rowAtRev ke rows (k0-1) ∧ headRow r.pMax = rowAtRev ke rows km ∧
    headRow r.pBlk1 = rowAtRev ke rows (profileBlockEnd km bs) ∧
    (((km-1)/bs > 0 ∧ k0 ≤ profileBlockEnd km bs) →
      headRow r.pBlk0 = rowAtRev ke rows (profilePrevEnd km bs)) ∧
    ∃ kSp, ks - 1 ≤ kSp ∧ kSp ≤ max k0 cap - 1 ∧
      (k0 < max k0 cap → kSp = max k0 cap - 1) ∧ headRow r.pSp = rowAtRev ke rows kSp := by
  intro r
  have hsk : ks - 1 ≤ ke := by omega
  have he1 : profileBlockEnd km bs ≤ km := (Nat.div_mul_le_self (km-1) bs).trans (Nat.sub_le _ _)
  have he0 : profilePrevEnd km bs ≤ profileBlockEnd km bs := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have ⟨vt,et⟩ := h.top.seek_head ho hsk (le_min hm le_rfl)
  have ⟨v1,e1⟩ := h.blk1.seek_head ho hsk (le_min (he1.trans hm) le_rfl)
  have ⟨v0,e0⟩ := h.blk0.seek_head ho hsk (le_min ((he0.trans he1).trans hm) le_rfl)
  have ⟨vs,es,hspec⟩ := h.split.seek (minBound' := min ke (cap-1)) ho hsk
    (target := max k0 cap - 1) (by omega) (by omega) le_rfl
  have hsp : ∃ kSp, ks-1 ≤ kSp ∧ kSp ≤ max k0 cap - 1 ∧
      (k0 < max k0 cap → kSp = max k0 cap - 1) ∧ headRow r.pSp = rowAtRev ke rows kSp := by
    by_cases hh : k0 < max k0 cap
    · exact ⟨max k0 cap-1, by omega, le_rfl, fun _ => rfl, es (by omega)⟩
    · obtain ⟨k,hk,ht,he⟩ := hspec
      exact ⟨k,hk,ht,fun ht' => (hh ht').elim,he⟩
  have hfwd : FwdPtrOk ks ke rows r.pK0 (k0-1) ∧ headRow r.pK0 = rowAtRev ke rows (k0-1) := by
    cases hv : useBase
    · simpa only [r,read,hv,Bool.false_eq_true,↓reduceIte] using
        h.lo.seek ho hks hsk le_rfl (by omega)
    · simpa only [r,read,hv,↓reduceIte] using hbase hv
  have hp0 : RevPtrOk ks ke rows r.pBlk0 (min ke (profilePrevEnd km bs)) ∧
      (((km-1)/bs > 0 ∧ k0 ≤ profileBlockEnd km bs) →
        headRow r.pBlk0 = rowAtRev ke rows (profilePrevEnd km bs)) := by
    by_cases hcond : (km-1)/bs > 0 ∧ k0 ≤ profileBlockEnd km bs
    · simpa only [r,read,hcond.1,hcond.2,decide_true,Bool.and_self,↓reduceIte] using
        And.intro (v0.mono (min_le_right _ _)) (fun _ : (km-1)/bs > 0 ∧ k0 ≤ profileBlockEnd km bs => e0)
    · have hfalse : (decide ((km-1)/bs > 0) && decide (k0 ≤ profileBlockEnd km bs)) = false := by
        simpa using hcond
      simpa only [r,read,hfalse,Bool.false_eq_true,↓reduceIte,hcond,false_implies,and_true] using h.blk0
  exact ⟨⟨vt.mono (min_le_right _ _),vs,v1.mono (min_le_right _ _),hp0.1,hfwd.1⟩,
    hfwd.2, et, e1, hp0.2, hsp⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
