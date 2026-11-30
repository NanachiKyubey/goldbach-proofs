import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundTableA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileBins
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStrips

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

/-- Lift a bound on the mass of an entire bin to the extra removal weight. -/
theorem profileSpecialMass_le (qs : Finset ℕ) (mass : ℕ → ℝ) (zs B : ℝ)
    (w x : ℕ) (hB : 0 ≤ B) (hnn : ∀ q ∈ qs, 0 ≤ mass q)
    (h3 : ∀ q ∈ qs, 3 ≤ q) (hinv : ∀ q ∈ qs, 1 / (q : ℝ) ≤ (x : ℝ) / (S18N : ℝ))
    (hm : ∑ q ∈ qs, mass q ≤ B * ((w : ℝ) / (S18N : ℝ))) :
    ∑ q ∈ qs, (qRemoval zs q - 1) * mass q ≤ B *
      ((if 2 * x < S18N then divHiN (mulHiN w x) (S18N - 2 * x) else w : ℕ) : ℝ) /
        (S18N : ℝ) := by
  by_cases hq : qs.Nonempty
  · let p := qs.min' hq
    have hp : p ∈ qs := qs.min'_mem hq
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3 p hp
    have hfac : ∀ q ∈ qs, qRemoval zs q - 1 ≤ 1 / ((p : ℝ) - 2) := by
      intro q hq'
      have hpq : (p : ℝ) ≤ q := by exact_mod_cast qs.min'_le q hq'
      have hqpos : 0 < (q : ℝ) - 2 := by linarith
      unfold qRemoval
      split
      · calc ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 = 1 / ((q : ℝ) - 2) := by field_simp; ring
             _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
      · simp only [sub_self]; apply one_div_nonneg.mpr; linarith
    have hsum := Finset.sum_le_sum (fun q hq' => mul_le_mul_of_nonneg_right (hfac q hq') (hnn q hq'))
    rw [← Finset.mul_sum] at hsum
    have hden : 0 ≤ 1 / ((p : ℝ) - 2) := by apply one_div_nonneg.mpr; linarith
    refine (hsum.trans (mul_le_mul_of_nonneg_left hm hden)).trans ?_
    have h := mul_le_mul_of_nonneg_left (profileSpecialFactor_le w x hp3 (hinv p hp)) hB
    calc
      _ = B * (((w : ℝ) / (S18N : ℝ)) / ((p : ℝ) - 2)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hq, Finset.sum_empty]
    positivity

structure GroupBinTrack where
  main : ℕ
  prev : ℕ
  tv : ℕ
  active : Bool
  first : ℕ
  last : ℕ

def GroupBinTrack.empty : GroupBinTrack := ⟨0,0,0,false,0,0⟩

def GroupBinTrack.push (s : GroupBinTrack) (fsi j w amt : ℕ) : GroupBinTrack :=
  if 19 * fsi < j then
    if s.active then ⟨s.main + amt, w, s.tv + absDiffN s.prev w, true, s.first, j⟩
    else ⟨s.main + amt, w, 0, true, j, j⟩
  else {s with main := s.main + amt}

def GroupBinTrack.total (s : GroupBinTrack) (fsi : ℕ) :=
  s.main + if s.active then mulHiN (s.tv + s.prev)
    (abelDeltaHi18 ⟨(s.first - 1 : ℤ), fsi⟩ ⟨(s.last : ℤ), fsi⟩) else 0

def GroupBinTrack.Valid (s : GroupBinTrack) (fsi a j : ℕ) (w amt : ℕ → ℕ) : Prop :=
  s.main = ∑ k ∈ Finset.Ico a j, amt k ∧
  let b := max a (19 * fsi + 1)
  if b < j then s.active = true ∧ s.first = b ∧ s.last = j-1 ∧ s.prev = w (j-1) ∧
    s.tv = ∑ k ∈ Finset.Ico b (j-1), absDiffN (w k) (w (k+1))
  else s.active = false

theorem GroupBinTrack.empty_valid (fsi a : ℕ) (w amt : ℕ → ℕ) :
    GroupBinTrack.empty.Valid fsi a a w amt := by
  simp [Valid, empty, show ¬ max a (19*fsi+1) < a by omega]

theorem GroupBinTrack.push_valid {s : GroupBinTrack} {fsi a j : ℕ} {w amt : ℕ → ℕ}
    (h : s.Valid fsi a j w amt) (haj : a ≤ j) :
    (s.push fsi j (w j) (amt j)).Valid fsi a (j+1) w amt := by
  obtain ⟨hmain,hv⟩ := h
  let b := max a (19*fsi + 1)
  change (if b < j then _ else _) at hv
  unfold Valid
  constructor
  · rw [Finset.sum_Ico_succ_top haj, ← hmain]
    unfold push
    split <;> first | rfl | split <;> rfl
  · change (if b < j+1 then _ else _)
    by_cases h19 : 19*fsi < j
    · have hb : b ≤ j := max_le haj (by omega)
      rw [ite_eq_left (by omega : b < j+1)]
      by_cases hbj : b < j
      · rw [ite_eq_left hbj] at hv
        obtain ⟨ha,hf,hl,hp,ht⟩ := hv
        simp only [push,h19,ha,↓reduceIte,Nat.add_sub_cancel]
        refine ⟨trivial,hf,trivial,trivial,?_⟩
        have he : j-1+1 = j := by omega
        nth_rw 2 [← he]
        rw [Finset.sum_Ico_succ_top (by omega : b ≤ j-1), ← ht, he, hp]
      · have he : b = j := by omega
        rw [ite_eq_right hbj] at hv
        change max a (19*fsi+1) = j at he
        simp [push,h19,hv,he]
    · have hb : j+1 ≤ b := le_trans (by omega : j+1 ≤ 19*fsi+1) (le_max_right _ _)
      rw [ite_eq_right (by omega : ¬ b < j+1)]
      rw [ite_eq_right (by omega : ¬ b < j)] at hv
      simpa [push,h19] using hv

theorem GroupBinTrack.total_sound {s : GroupBinTrack} {fsi a j : ℕ} {w amt : ℕ → ℕ}
    (hGRH : CitedPremises.UpstreamGRHPremise) (hf : 0 < fsi)
    (h : s.Valid fsi a j w amt) (haj : a ≤ j)
    (hsmall : 16 * (j-1) ≤ (2*fsi)*2^64)
    (F : ℕ → ℝ)
    (hlow : ∀ k ∈ Finset.Ico a j, k ≤ 19*fsi → F k ≤ (amt k : ℝ) / (S18N : ℝ))
    (hhigh : ∀ k ∈ Finset.Ico a j, 19*fsi < k →
      F k ≤ binPrimeMass fsi k * ((w k : ℝ) / (S18N : ℝ)) ∧
      binLogMass k * ((w k : ℝ) / (S18N : ℝ)) ≤ (amt k : ℝ) / (S18N : ℝ)) :
    ∑ k ∈ Finset.Ico a j, F k ≤ (s.total fsi : ℝ) / (S18N : ℝ) := by
  obtain ⟨hm,hv⟩ := h
  let b := max a (19*fsi+1)
  have hab : a ≤ b := le_max_left _ _
  have hb19 : 19*fsi < b := Nat.lt_of_lt_of_le (by omega : 19*fsi < 19*fsi+1) (le_max_right _ _)
  change (if b < j then _ else _) at hv
  unfold total
  by_cases hbj : b < j
  · rw [ite_eq_left hbj] at hv
    obtain ⟨hac,hf',hl,hp,ht⟩ := hv
    rw [hac,ite_eq_left rfl,hm,hf',hl,hp,ht]
    have he : j-1+1 = j := by omega
    have hi : Finset.Ico b j = Finset.Icc b (j-1) := by nth_rw 1 [← he]; exact Finset.Ico_add_one_right_eq_Icc _ _
    have hk (k : ℕ) (hk : k ∈ Finset.Icc b (j-1)) := hhigh k
      (Finset.mem_Ico.mpr ⟨hab.trans (Finset.mem_Icc.mp hk).1,by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (hb19.trans_le (Finset.mem_Icc.mp hk).1)
    have hhi := (Finset.sum_le_sum (fun k hk' => (hk k hk').1)).trans
      (profileHighBins_abel_le hGRH hf hb19 (by omega) hsmall w amt (fun k hk' => (hk k hk').2))
    have hlo := Finset.sum_le_sum (s := Finset.Ico a b) (fun k hk' => hlow k
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk').1, (Finset.mem_Ico.mp hk').2.trans hbj⟩)
      (by obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk'; dsimp [b] at h2; omega))
    rw [← Finset.sum_Ico_consecutive _ hab hbj.le, ← Finset.sum_Ico_consecutive amt hab hbj.le, hi]
    exact (add_le_add hlo hhi).trans_eq (by simp only [Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div]; ring)
  · rw [ite_eq_right hbj] at hv
    simp only [hv,Bool.false_eq_true,↓reduceIte,Nat.add_zero,hm,Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hlow k hk (by obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk; dsimp [b] at hbj; omega)

private def groupSpecial (v x : ℕ) : ℕ :=
  if 2*x < S18N then divHiN (mulHiN v x) (S18N-2*x) else v

private def groupSpecialAmt (fsi : ℕ) (v : QBinOut) (x : ℕ) :=
  let raw := groupSpecial v.amt x
  if 19*fsi < v.j then max raw (mulHiN (fastLogRatioHi18 v.j) (groupSpecial v.valNoM x)) else raw

private def groupRun (fsi fq lq cut step : ℕ) : List QBinOut → GroupBinTrack → GroupBinTrack →
    ℕ → GroupBinTrack × GroupBinTrack
  | [], m, s, _ => (m,s)
  | v :: vs, m, s, x =>
    if v.j ≤ fq then groupRun fsi fq lq cut step vs m s x
    else if v.j > lq then (m,s)
    else
      let m' := m.push fsi v.j v.valNoM v.amt
      if v.j ≤ cut then
        groupRun fsi fq lq cut step vs m'
          (s.push fsi v.j (groupSpecial v.valNoM x) (groupSpecialAmt fsi v x)) (mulHiN x step)
      else groupRun fsi fq lq cut step vs m' s x

private theorem groupRun_eq (fsi fq lq cut step : ℕ) (vs : List QBinOut) (m s : GroupBinTrack) (x : ℕ) :
    groupSharpFromProfRounded.go fsi fq lq (19*fsi) cut step vs
      m.main m.prev m.tv m.active m.first m.last s.main s.prev s.tv s.active s.first s.last x =
      let r := groupRun fsi fq lq cut step vs m s x
      (r.1.total fsi, r.2.total fsi) := by
  induction vs generalizing m s x with
  | nil => rfl
  | cons v vs ih =>
    rw [groupSharpFromProfRounded.go, groupRun]
    by_cases hf : v.j ≤ fq
    · simp only [hf,↓reduceIte]
      exact ih _ _ _
    simp only [hf,↓reduceIte]
    by_cases hl : lq < v.j
    · simp only [hl,↓reduceIte]; rfl
    simp only [hl,↓reduceIte]
    by_cases hc : v.j ≤ cut
    · specialize ih (m.push fsi v.j v.valNoM v.amt)
        (s.push fsi v.j (groupSpecial v.valNoM x) (groupSpecialAmt fsi v x)) (mulHiN x step)
      by_cases high : 19*fsi < v.j <;> cases hm : m.active <;> cases hs : s.active <;>
        simpa only [hc, high, GroupBinTrack.push, groupSpecial, groupSpecialAmt, hm, hs,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using ih
    · specialize ih (m.push fsi v.j v.valNoM v.amt) s x
      by_cases high : 19*fsi < v.j <;> cases hm : m.active <;>
        simpa only [hc, high, GroupBinTrack.push, hm, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] using ih

private def groupStop (a j last : ℕ) := max a (min j (last+1))

private def groupXs (step x0 : ℕ) : ℕ → ℕ
  | 0 => x0
  | n+1 => mulHiN (groupXs step x0 n) step

private def groupXAt (step x0 a cut k : ℕ) := groupXs step x0 (groupStop a k cut - a)

private theorem groupRun_valid (fsi fq lq cut step x0 p k n : ℕ) (bin : ℕ → QBinOut)
    (hj : ∀ i, (bin i).j = i) (hcut : cut ≤ lq) (hpk : p ≤ k) (m s : GroupBinTrack) :
    let a := max p (fq+1)
    let X := groupXAt step x0 a cut
    let w := fun i => (bin i).valNoM
    let A := fun i => (bin i).amt
    let ws := fun i => groupSpecial (w i) (X i)
    let As := fun i => groupSpecialAmt fsi (bin i) (X i)
    m.Valid fsi a (groupStop a k lq) w A →
    s.Valid fsi a (groupStop a k cut) ws As →
    let r := groupRun fsi fq lq cut step ((List.range' k n).map bin) m s (X k)
    r.1.Valid fsi a (groupStop a (k+n) lq) w A ∧ r.2.Valid fsi a (groupStop a (k+n) cut) ws As := by
  intro a X w A ws As
  induction n generalizing k m s with
  | zero =>
    intro hm hs
    simpa [groupRun] using And.intro hm hs
  | succ n ih =>
    intro hm hs
    simp only [List.range'_succ, List.map_cons, groupRun, hj]
    have hlast : k+(n+1) = (k+1)+n := by omega
    rw [hlast]
    by_cases hkf : k ≤ fq
    · simp only [hkf,↓reduceIte]
      have hsame (lim : ℕ) : groupStop a (k+1) lim = groupStop a k lim := by dsimp [groupStop,a]; omega
      have hx : X (k+1) = X k := by dsimp only [X,groupXAt]; rw [hsame]
      rw [← hx]
      exact ih (k+1) (by omega) m s (hsame lq ▸ hm) (hsame cut ▸ hs)
    simp only [hkf,↓reduceIte]
    by_cases hkl : lq < k
    · simp only [hkl,↓reduceIte]
      have hsame (lim : ℕ) (hlim : lim < k) : groupStop a (k+1+n) lim = groupStop a k lim := by dsimp [groupStop]; omega
      rw [hsame lq hkl,hsame cut (by omega)]
      exact ⟨hm,hs⟩
    simp only [hkl,↓reduceIte]
    have hak : a ≤ k := by dsimp [a]; omega
    have hprev (lim : ℕ) (hle : k ≤ lim) : groupStop a k lim = k := by dsimp [groupStop]; omega
    have hnext (lim : ℕ) (hle : k ≤ lim) : groupStop a (k+1) lim = k+1 := by dsimp [groupStop]; omega
    have hm' := GroupBinTrack.push_valid (hprev lq (by omega) ▸ hm) hak
    by_cases hkc : k ≤ cut
    · simp only [hkc,↓reduceIte]
      have hs' := GroupBinTrack.push_valid (hprev cut hkc ▸ hs) hak
      have hx : X (k+1) = mulHiN (X k) step := by
        dsimp only [X,groupXAt]
        rw [hprev cut hkc,hnext cut hkc,show k+1-a=(k-a)+1 by omega]; rfl
      rw [← hx]
      apply ih (k+1) (by omega)
      · rw [hnext lq (by omega)]; exact hm'
      · rw [hnext cut hkc]; exact hs'
    · simp only [hkc,↓reduceIte]
      have hsame : groupStop a (k+1) cut = groupStop a k cut := by dsimp [groupStop]; omega
      have hx : X (k+1) = X k := by dsimp only [X,groupXAt]; rw [hsame]
      rw [← hx]
      apply ih (k+1) (by omega)
      · rw [hnext lq (by omega)]; exact hm'
      · rw [hsame]; exact hs

private theorem groupXs_sound (fq fsi n : ℕ) (hf : 0 < fsi) :
    Real.exp (-(((fq+n : ℕ) : ℝ) / (fsi : ℝ))) ≤
      (groupXs (expNegHi18 1 fsi).toNat (expNegHi18 fq fsi).toNat n : ℝ) / (S18N : ℝ) := by
  induction n with
  | zero => simpa [groupXs] using expNegHi18_toNat_sound fq hf
  | succ n ih =>
    have he : -(((fq+(n+1) : ℕ) : ℝ) / (fsi : ℝ)) =
        -(((fq+n : ℕ) : ℝ) / (fsi : ℝ)) + -((1 : ℝ) / (fsi : ℝ)) := by push_cast; ring
    rw [he,Real.exp_add]
    exact mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le ih (by simpa using expNegHi18_toNat_sound 1 hf)

private theorem groupXAt_inv {fsi fq a cut k q : ℕ} (hf : 0 < fsi) (hfa : fq < a)
    (hak : a ≤ k) (hkc : k ≤ cut) (hk : 2 ≤ k) (hq : q ∈ swBinPrimes fsi k) :
    1 / (q : ℝ) ≤ (groupXAt (expNegHi18 1 fsi).toNat
      (if fq < cut then (expNegHi18 fq fsi).toNat else 0) a cut k : ℝ) / (S18N : ℝ) := by
  have hr : Real.exp (((k-1 : ℕ) : ℝ)/(fsi:ℝ)) < q := by
    have hm := (Finset.mem_filter.mp hq).2.2.2
    simpa only [show ¬ k ≤ 1 by omega,↓reduceIte] using hm
  have hp : 0 < (fsi : ℝ) := Nat.cast_pos.mpr hf
  have he : Real.exp (-(((k-1 : ℕ) : ℝ)/(fsi:ℝ))) ≤
      Real.exp (-(((fq+(k-a) : ℕ) : ℝ)/(fsi:ℝ))) := Real.exp_le_exp.mpr
        (neg_le_neg (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le))
  have hx : groupStop a k cut = k := by dsimp [groupStop]; omega
  rw [groupXAt,hx,ite_eq_left (by omega : fq < cut)]
  refine (one_div_le_one_div_of_le (Real.exp_pos _) hr.le).trans ?_
  rw [one_div,← Real.exp_neg]
  exact he.trans (groupXs_sound fq fsi (k-a) hf)

/-- Two portions of the selected profile sum. The second portion includes only
    the additional removal factor on the bins at or below the cutoff. -/
theorem groupSharpFromProfRounded_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi fq lq cutF p n : ℕ} {po : ProfOut} (inc : Bool)
    (bin : ℕ → QBinOut) (hj : ∀ j, (bin j).j = j)
    (hbins : po.oneMed = (List.range' p n).map bin)
    (hf : 0 < fsi) (hp : 2 ≤ p)
    (hsmall : 16 * (max (p+n) (fq+1)) ≤ (2*fsi)*2^64)
    (mass : ℕ → ℕ → ℝ) (zs zero : ℝ)
    (hnn : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ mass j q)
    (hbin : ∀ j ∈ Finset.Ico p (p+n), ∑ q ∈ swBinPrimes fsi j, mass j q ≤
      binPrimeMass fsi j * (((bin j).valNoM : ℝ)/(S18N:ℝ)))
    (hlow : ∀ j ∈ Finset.Ico p (p+n), j ≤ 19*fsi →
      binPrimeMass fsi j * (((bin j).valNoM : ℝ)/(S18N:ℝ)) ≤ ((bin j).amt : ℝ)/(S18N:ℝ))
    (hhigh : ∀ j ∈ Finset.Ico p (p+n), 19*fsi < j →
      binLogMass j * (((bin j).valNoM : ℝ)/(S18N:ℝ)) ≤ ((bin j).amt : ℝ)/(S18N:ℝ))
    (hzero : inc = true → zero ≤ (po.zeroMed18 : ℝ)/(S18N:ℝ)) :
    let a := max p (fq+1)
    let stop := fun k => max a (min (p+n) (k+1))
    (if inc then zero else 0) +
      ((∑ j ∈ Finset.Ico a (stop lq), ∑ q ∈ swBinPrimes fsi j, mass j q) +
       (∑ j ∈ Finset.Ico a (stop (min cutF lq)), ∑ q ∈ swBinPrimes fsi j, (qRemoval zs q-1)*mass j q)) / 2 ≤
      (groupSharpFromProfRounded po fsi fq lq cutF inc : ℝ) / (S18N : ℝ) := by
  intro a stop
  let cut := min cutF lq
  let step := (expNegHi18 1 fsi).toNat
  let x0 := if fq < cut then (expNegHi18 fq fsi).toNat else 0
  let X := groupXAt step x0 a cut
  let F := fun j => ∑ q ∈ swBinPrimes fsi j, mass j q
  let G := fun j => ∑ q ∈ swBinPrimes fsi j, (qRemoval zs q-1)*mass j q
  let r := groupRun fsi fq lq cut step ((List.range' p n).map bin) .empty .empty x0
  have hstart (lim : ℕ) : groupStop a p lim = a := by dsimp [groupStop,a]; omega
  have hx0 : X p = x0 := by dsimp only [X,groupXAt]; rw [hstart,Nat.sub_self]; rfl
  have ⟨hm,hs⟩ := groupRun_valid fsi fq lq cut step x0 p p n bin hj (min_le_right _ _) le_rfl
    .empty .empty (by rw [show groupStop (max p (fq+1)) p lq = a from hstart _]; exact GroupBinTrack.empty_valid _ _ _ _)
    (by rw [show groupStop (max p (fq+1)) p cut = a from hstart _]; exact GroupBinTrack.empty_valid _ _ _ _)
  rw [show groupXAt step x0 (max p (fq+1)) cut p = x0 from hx0] at hm hs
  change r.1.Valid fsi a (stop lq) _ _ at hm
  change r.2.Valid fsi a (stop cut) _ _ at hs
  have hsel {j lim : ℕ} (h : j ∈ Finset.Ico a (stop lim)) : j ∈ Finset.Ico p (p+n) ∧ j ≤ lim ∧ a ≤ j := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
    dsimp [stop,a] at hu hl ⊢
    exact ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
  have hbd (lim : ℕ) : 16*(stop lim-1) ≤ (2*fsi)*2^64 := by
    apply le_trans _ hsmall
    apply Nat.mul_le_mul_left
    dsimp [stop,a]; omega
  have hM : ∑ j ∈ Finset.Ico a (stop lq), F j ≤ (r.1.total fsi : ℝ)/(S18N:ℝ) :=
    GroupBinTrack.total_sound hGRH hf hm (le_max_left _ _) (hbd _) F
      (fun j h h19 => (hbin j (hsel h).1).trans (hlow j (hsel h).1 h19))
      (fun j h h19 => ⟨hbin j (hsel h).1,hhigh j (hsel h).1 h19⟩)
  have hSp (j w : ℕ) (hj' : j ∈ Finset.Ico a (stop cut)) (B : ℝ) (hB : 0 ≤ B)
      (hmass : F j ≤ B * ((w:ℝ)/(S18N:ℝ))) :
      G j ≤ B * ((groupSpecial w (X j) : ℝ)/(S18N:ℝ)) := by
    obtain ⟨hmem,hc,ha⟩ := hsel hj'
    rw [← mul_div_assoc]
    apply profileSpecialMass_le (swBinPrimes fsi j) (mass j) zs B w (X j) hB (hnn j)
      (fun q hq => (Finset.mem_filter.mp hq).2.2.1) _ hmass
    intro q hq
    exact groupXAt_inv hf (by dsimp [a]; omega) ha hc (hp.trans (Finset.mem_Ico.mp hmem).1) hq
  have hG : ∑ j ∈ Finset.Ico a (stop cut), G j ≤ (r.2.total fsi : ℝ)/(S18N:ℝ) := by
    apply GroupBinTrack.total_sound hGRH hf hs (le_max_left _ _) (hbd _)
    · intro j h h19
      have h1 := hSp j (bin j).amt h 1 zero_le_one (by rw [one_mul]; exact (hbin j (hsel h).1).trans (hlow j (hsel h).1 h19))
      simpa only [one_mul,groupSpecialAmt,hj,show ¬ 19*fsi < j by omega,↓reduceIte] using h1
    · intro j h h19
      refine ⟨hSp j _ h _ (Finset.sum_nonneg fun _ _ => by positivity) (hbin j (hsel h).1),?_⟩
      dsimp only [groupSpecialAmt]; rw [hj,ite_eq_left h19]
      have h2 := fastLogRatioHi18_sound (k:=j) (hp.trans (Finset.mem_Ico.mp (hsel h).1).1)
      have hj2 := hp.trans (Finset.mem_Ico.mp (hsel h).1).1
      have hlog : 0 ≤ binLogMass j := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < j-1))).2 (Nat.cast_le.mpr (Nat.sub_le _ _)))
      exact (mulHiN_sound hlog
        (by positivity) h2 le_rfl).trans (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (le_max_right _ _)) S18N_real_pos.le)
  have hgo := groupRun_eq fsi fq lq cut step ((List.range' p n).map bin) .empty .empty x0
  unfold groupSharpFromProfRounded
  rw [hbins]
  change _ ≤ (((if inc then po.zeroMed18 else 0) + ceilDivN (_ + _) 2 : ℕ) : ℝ)/(S18N:ℝ)
  dsimp only [GroupBinTrack.empty,x0,cut,step] at hgo
  rw [hgo,Nat.cast_add,add_div _ _ (S18N:ℝ)]
  apply add_le_add
  · cases inc <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_div,le_refl]; exact hzero rfl
  · have hh := div_le_div_of_nonneg_right (add_le_add hM hG) (by norm_num : (0:ℝ) ≤ 2)
    refine hh.trans ?_
    have h := div_le_div_of_nonneg_right (le_ceilDivN (r.1.total fsi + r.2.total fsi) (by decide : 0<2)) S18N_real_pos.le
    exact (le_of_eq (by push_cast; ring)).trans h

private theorem groupWindow_sum_le {fsi a e : ℕ} (hf : 0 < fsi) (ha : 2 ≤ a) (he : 0 < e)
    (qs : Finset ℕ) (F : ℕ → ℝ)
    (hnn : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ F q)
    (hq : ∀ q ∈ qs, q.Prime ∧ 3 ≤ q ∧
        ((a-1 : ℕ) : ℝ)/(fsi:ℝ) < Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ ((e-1 : ℕ):ℝ)/(fsi:ℝ)) :
    ∑ q ∈ qs, F q ≤ ∑ j ∈ Finset.Ico a e, ∑ q ∈ swBinPrimes fsi j, F q := by
  classical
  let idx (q : ℕ) := ⌈Real.log (q:ℝ)*(fsi:ℝ)⌉₊
  have hfR : (0 : ℝ) < fsi := Nat.cast_pos.mpr hf
  have hmem (q : ℕ) (hm : q ∈ qs) : idx q ∈ Finset.Ico a e ∧ q ∈ swBinPrimes fsi (idx q) := by
    obtain ⟨hP,h3,hl,hu⟩ := hq q hm
    have hli : a-1 < idx q := Nat.lt_ceil.mpr ((div_lt_iff₀ hfR).mp hl)
    have hui : idx q ≤ e-1 := Nat.ceil_le.mpr ((le_div_iff₀ hfR).mp hu)
    have hj2 : 2 ≤ idx q := by omega
    have hpR : 0 < (q:ℝ) := Nat.cast_pos.mpr hP.pos
    have hup : (q:ℝ) ≤ Real.exp ((idx q:ℝ)/(fsi:ℝ)) := (Real.log_le_iff_le_exp hpR).mp
      ((le_div_iff₀ hfR).mpr (Nat.le_ceil _))
    have hlo : Real.exp (((idx q-1 : ℕ):ℝ)/(fsi:ℝ)) < (q:ℝ) :=
      (Real.lt_log_iff_exp_lt hpR).mp ((div_lt_iff₀ hfR).mpr (Nat.lt_ceil.mp (by omega : idx q-1 < idx q)))
    exact ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hup)),hP,h3,by simpa [show ¬ idx q ≤ 1 by omega] using hlo⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun q hm => (hmem q hm).1) F]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
    (fun q hm => by obtain ⟨hqm,hj⟩ := Finset.mem_filter.mp hm; exact hj ▸ (hmem q hqm).2)
    (fun q hq' _ => hnn j q hq')

/-- Dominate the real one-medium prime window by the selected ordinary bins
    and the selected removal bins. -/
theorem groupSharpWindow_le_bins {fsi p n fq lq cutF : ℕ} {lo hi : ℝ}
    (hf : 0 < fsi) (hp : 2 ≤ p) (hlo2 : 2 ≤ Real.exp lo)
    (hlo : ((max p (fq+1)-1 : ℕ):ℝ)/(fsi:ℝ) ≤ lo)
    (hhi : hi ≤ ((p+n-1 : ℕ):ℝ)/(fsi:ℝ)) (hlq : hi ≤ (lq:ℝ)/(fsi:ℝ))
    (F : ℕ → ℝ) (hnn : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ F q) :
    let zs := Real.exp ((cutF:ℝ)/(fsi:ℝ))
    let a := max p (fq+1)
    let stop := fun k => max a (min (p+n) (k+1))
    ∑ q ∈ swAllSharpPrimes lo hi, qRemoval zs q * F q ≤
      (∑ j ∈ Finset.Ico a (stop lq), ∑ q ∈ swBinPrimes fsi j, F q) +
      (∑ j ∈ Finset.Ico a (stop (min cutF lq)), ∑ q ∈ swBinPrimes fsi j, (qRemoval zs q-1)*F q) := by
  intro zs a stop
  classical
  let qs := swAllSharpPrimes lo hi
  let G := fun q => (qRemoval zs q-1)*F q
  have hfR : (0 : ℝ) < fsi := Nat.cast_pos.mpr hf
  have ha2 : 2 ≤ a := hp.trans (le_max_left _ _)
  have hps (k : ℕ) : 0 < stop k := lt_of_lt_of_le (by omega : 0 < a) (le_max_left _ _)
  have hupper {q : ℕ} (h1 : Real.log (q:ℝ) ≤ ((p+n-1 : ℕ):ℝ)/(fsi:ℝ)) (k : ℕ)
      (h2 : Real.log (q:ℝ) ≤ (k:ℝ)/(fsi:ℝ)) : Real.log (q:ℝ) ≤ ((stop k-1 : ℕ):ℝ)/(fsi:ℝ) := by
    by_cases hk : k < p+n
    · exact h2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by dsimp [stop]; omega)) hfR.le)
    · exact h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by dsimp [stop]; omega)) hfR.le)
  have hgeom (q : ℕ) (h : q ∈ qs) : q.Prime ∧ 3 ≤ q ∧ lo < Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ hi := by
    obtain ⟨hm,hP⟩ := Finset.mem_filter.mp h
    obtain ⟨hL,hH⟩ := Finset.mem_Ioc.mp hm
    have hL' : Real.exp lo < (q:ℝ) := Nat.lt_of_floor_lt hL
    have h3R : (2:ℝ) < q := hlo2.trans_lt hL'
    have h3 : 2 < q := by exact_mod_cast h3R
    have hH' : (q:ℝ) ≤ Real.exp hi := (Nat.cast_le.mpr hH).trans (Nat.floor_le (Real.exp_pos _).le)
    exact ⟨hP,h3,(Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hP.pos)).mpr hL',
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hP.pos)).mpr hH'⟩
  have hM := groupWindow_sum_le hf ha2 (hps lq) qs F hnn (fun q hq => by
    obtain ⟨hP,h3,hL,hH⟩ := hgeom q hq
    exact ⟨hP,h3,hlo.trans_lt hL,hupper (hH.trans hhi) _ (hH.trans hlq)⟩)
  have hnnG : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ G q := by
    intro j q hq
    have h3 := (Finset.mem_filter.mp hq).2.2.1
    apply mul_nonneg _ (hnn j q hq)
    unfold qRemoval
    split
    · have h3R : (3:ℝ) ≤ q := by exact_mod_cast h3
      apply sub_nonneg.mpr; rw [le_div_iff₀ (by linarith)]; linarith
    · exact sub_nonneg.mpr le_rfl
  have hG := groupWindow_sum_le hf ha2 (hps (min cutF lq)) (qs.filter (fun q : ℕ => (q:ℝ) ≤ zs)) G hnnG
    (fun q hq => by
      obtain ⟨hm,hcut⟩ := Finset.mem_filter.mp hq
      obtain ⟨hP,h3,hL,hH⟩ := hgeom q hm
      have hc : Real.log (q:ℝ) ≤ (cutF:ℝ)/(fsi:ℝ) := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hP.pos)).mpr hcut
      refine ⟨hP,h3,hlo.trans_lt hL,hupper (hH.trans hhi) _ ?_⟩
      rcases le_total cutF lq with h | h
      · simpa only [min_eq_left h] using hc
      · simpa only [min_eq_right h] using hH.trans hlq)
  have hz : ∑ q ∈ qs, G q = ∑ q ∈ qs.filter (fun q : ℕ => (q:ℝ) ≤ zs), G q := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro q hm hn
    have hq : ¬ (q:ℝ) ≤ zs := fun hh => hn (Finset.mem_filter.mpr ⟨hm,hh⟩)
    simp [G,qRemoval,hq]
  calc
    _ = ∑ q ∈ qs, (F q + G q) := Finset.sum_congr rfl (fun q _ => by dsimp [G]; ring)
    _ = _ := by rw [Finset.sum_add_distrib,hz]
    _ ≤ _ := add_le_add hM hG

/-- Obtain a total bin lookup from the consecutive index invariant exported
    by the profile evaluator. Only the values on the profile range are used. -/
theorem profileLookup_of_indices {xs : List QBinOut} {p n : ℕ}
    (h : xs.map QBinOut.j = List.range' p n) :
    ∃ bin : ℕ → QBinOut, (∀ i, (bin i).j = i) ∧ xs = (List.range' p n).map bin := by
  induction n generalizing xs p with
  | zero =>
    have he : xs = [] := by simpa using h
    exact ⟨fun j => ⟨j,0,0⟩,fun _ => rfl,by simpa using he⟩
  | succ n ih =>
    cases xs with
    | nil => simp [List.range'_succ] at h
    | cons v vs =>
      simp only [List.range'_succ, List.map_cons, List.cons.injEq] at h
      obtain ⟨f,hf,hvs⟩ := ih h.2
      let bin := fun i => if i = p then v else f i
      refine ⟨bin,fun i => ?_,?_⟩
      · by_cases he : i = p
        · simpa [bin,he] using h.1
        · simp [bin,he,hf]
      · simp only [List.range'_succ,List.map_cons]
        congr 1
        · simp [bin]
        · rw [hvs]; apply List.map_congr_left; intro i hi
          have hle := (List.mem_range'_1.mp hi).1
          simp [bin,show i ≠ p by omega]

/-- The rounded single-profile score bounds the sharp medium-prime window
    together with its optional zero-medium contribution. -/
theorem groupSharpFromProfRounded_window_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi fq lq cutF p n : ℕ} {po : ProfOut} (inc : Bool) {lo hi : ℝ}
    (bin : ℕ → QBinOut) (hj : ∀ j, (bin j).j = j)
    (hbins : po.oneMed = (List.range' p n).map bin)
    (hf : 0 < fsi) (hp : 2 ≤ p) (hlo2 : 2 ≤ Real.exp lo)
    (hlo : ((max p (fq+1)-1 : ℕ):ℝ)/(fsi:ℝ) ≤ lo)
    (hhi : hi ≤ ((p+n-1 : ℕ):ℝ)/(fsi:ℝ)) (hlq : hi ≤ (lq:ℝ)/(fsi:ℝ))
    (hsmall : 16 * (max (p+n) (fq+1)) ≤ (2*fsi)*2^64)
    (mass : ℕ → ℝ) (zero : ℝ)
    (hnn : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ mass q)
    (hbin : ∀ j ∈ Finset.Ico p (p+n), ∑ q ∈ swBinPrimes fsi j, mass q ≤
      binPrimeMass fsi j * (((bin j).valNoM : ℝ)/(S18N:ℝ)))
    (hlow : ∀ j ∈ Finset.Ico p (p+n), j ≤ 19*fsi →
      binPrimeMass fsi j * (((bin j).valNoM : ℝ)/(S18N:ℝ)) ≤ ((bin j).amt : ℝ)/(S18N:ℝ))
    (hhigh : ∀ j ∈ Finset.Ico p (p+n), 19*fsi < j →
      binLogMass j * (((bin j).valNoM : ℝ)/(S18N:ℝ)) ≤ ((bin j).amt : ℝ)/(S18N:ℝ))
    (hzero : inc = true → zero ≤ (po.zeroMed18 : ℝ)/(S18N:ℝ)) :
    (if inc then zero else 0) +
      (∑ q ∈ swAllSharpPrimes lo hi, qRemoval (Real.exp ((cutF:ℝ)/(fsi:ℝ))) q * mass q) / 2 ≤
      (groupSharpFromProfRounded po fsi fq lq cutF inc : ℝ)/(S18N:ℝ) := by
  have hwin := groupSharpWindow_le_bins (cutF := cutF) hf hp hlo2 hlo hhi hlq mass hnn
  exact (add_le_add (le_rfl : (if inc then zero else 0) ≤ _) (div_le_div_of_nonneg_right hwin (by norm_num : (0:ℝ) ≤ 2))).trans
    (groupSharpFromProfRounded_sound (lq := lq) (cutF := cutF) hGRH inc bin hj hbins hf hp hsmall (fun _ => mass)
      _ zero hnn hbin hlow hhigh hzero)

theorem groupSharpFromProfRounded_empty_span (po : ProfOut) (fsi cutF : ℕ) (inc : Bool) :
    groupSharpFromProfRounded po fsi 0 0 cutF inc = (if inc then po.zeroMed18 else 0) := by
  have hg (l : List QBinOut) : groupSharpFromProfRounded.go fsi 0 0 (19*fsi) (min cutF 0)
      (expNegHi18 1 fsi).toNat l 0 0 0 false 0 0 0 0 0 false 0 0 0 = (0,0) := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      rw [groupSharpFromProfRounded.go]
      by_cases h : b.j ≤ 0
      · simpa only [h,↓reduceIte] using ih
      · simp only [h,show 0 < b.j by omega,↓reduceIte]; rfl
  unfold groupSharpFromProfRounded
  dsimp only
  rw [show (if 0 < min cutF 0 then (expNegHi18 0 fsi).toNat else 0) = 0 by simp,hg]
  simp only [Nat.zero_add]
  rfl

/-- Certified per-bin amounts give both low-prime and high logarithmic upper bounds. -/
theorem profileAmount_bounds {fsi : ℕ} (hf : 0 < fsi) (hd : fsi ∣ 128) (b : QBinOut)
    (hj : 4*fsi < b.j) (h : b.amt = mulHiN (gridBinMassBoundsN inv128Val fsi b.j).2 b.valNoM) :
    (b.j ≤ 19*fsi → binPrimeMass fsi b.j * ((b.valNoM:ℝ)/(S18N:ℝ)) ≤ (b.amt:ℝ)/(S18N:ℝ)) ∧
    (19*fsi < b.j → binLogMass b.j * ((b.valNoM:ℝ)/(S18N:ℝ)) ≤ (b.amt:ℝ)/(S18N:ℝ)) := by
  have h2 : 2 ≤ b.j := by omega
  have hm := (gridBinMassBoundsN_sound (fsi:=fsi) h2).2
  have hn := binSurrMass_nonneg (fsi:=fsi) h2
  have hh := mulHiN_sound hn (div_nonneg (Nat.cast_nonneg b.valNoM) S18N_real_pos.le) hm le_rfl
  rw [h]
  constructor
  · exact fun h19 => (mul_le_mul_of_nonneg_right (binPrimeMass_le_binSurrMass_of_le hf hd hj h19) (by positivity)).trans hh
  · intro h19
    simpa only [binSurrMass,show ¬ b.j ≤ 19*fsi by omega,↓reduceIte] using hh

/-- The nonempty-span case with the floor/ceiling endpoints used by the checker. -/
theorem groupSharpFromProfRounded_span_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi zf yf cutF : ℕ} {po : ProfOut} (inc : Bool)
    {lo hi : RatQ} (hloW : lo.WF) (hhiW : hi.WF)
    (hf : 0 < fsi) (hd : fsi ∣ 128) (hz4 : 4*fsi ≤ zf) (hzy : zf ≤ yf)
    (hycap : yf ≤ 10001*fsi)
    (hlo : (zf:ℝ)/(fsi:ℝ) ≤ lo.val) (hlh : lo.val ≤ hi.val) (hhi : hi.val ≤ (yf:ℝ)/(fsi:ℝ))
    (hidx : po.oneMed.map QBinOut.j = List.range' (zf+1) (yf-zf))
    (hamt : ∀ b ∈ po.oneMed, b.amt = mulHiN (gridBinMassBoundsN inv128Val fsi b.j).2 b.valNoM)
    (mass : ℕ → ℝ) (zero : ℝ)
    (hnn : ∀ j, ∀ q ∈ swBinPrimes fsi j, 0 ≤ mass q)
    (hbin : ∀ b ∈ po.oneMed, ∑ q ∈ swBinPrimes fsi b.j, mass q ≤
      binPrimeMass fsi b.j * ((b.valNoM:ℝ)/(S18N:ℝ)))
    (hzero : inc = true → zero ≤ (po.zeroMed18:ℝ)/(S18N:ℝ)) :
    let fq := (lo.num.toNat*fsi)/lo.den
    let lq := min yf ((hi.num.toNat*fsi+hi.den-1)/hi.den)
    (if inc then zero else 0) +
      (∑ q ∈ swAllSharpPrimes lo.val hi.val, qRemoval (Real.exp ((cutF:ℝ)/(fsi:ℝ))) q * mass q) / 2 ≤
      (groupSharpFromProfRounded po fsi fq lq cutF inc : ℝ)/(S18N:ℝ) := by
  intro fq lq
  have hfR : (0:ℝ) < fsi := Nat.cast_pos.mpr hf
  have h4 : 4 ≤ lo.val := (le_div_iff₀ hfR).2 (by exact_mod_cast hz4) |>.trans hlo
  have loNum : 0 ≤ lo.num := by
    have : (0:ℝ) ≤ (lo.num:ℝ)/(lo.den:ℝ) := by change 0 ≤ lo.val; linarith
    have hh := (le_div_iff₀ (Nat.cast_pos.mpr hloW)).mp this
    rw [zero_mul] at hh; exact_mod_cast hh
  have hiNum : 0 ≤ hi.num := by
    have : (0:ℝ) ≤ (hi.num:ℝ)/(hi.den:ℝ) := by change 0 ≤ hi.val; linarith
    have hh := (le_div_iff₀ (Nat.cast_pos.mpr hhiW)).mp this
    rw [zero_mul] at hh; exact_mod_cast hh
  have hfloor : (fq:ℝ)/(fsi:ℝ) ≤ lo.val := by
    rw [← RatQ.toNat_num_div_den loNum]
    have h := div_le_div_of_nonneg_right (floorDivN_le (lo.num.toNat*fsi) hloW) hfR.le
    refine h.trans_eq ?_; push_cast; field_simp [hfR.ne',(Nat.cast_pos.mpr hloW).ne']
  have hceil : hi.val ≤ (lq:ℝ)/(fsi:ℝ) := by
    dsimp only [lq]; rw [Nat.cast_min]
    rw [← min_div_div_right hfR.le]
    refine le_min hhi ?_
    rw [← RatQ.toNat_num_div_den hiNum,le_div_iff₀ hfR]
    have h := le_ceilDivN (hi.num.toNat*fsi) hhiW
    refine le_trans (le_of_eq ?_) h; push_cast; ring
  have hfq_le_y : fq ≤ yf := by
    have hv := hfloor.trans (hlh.trans hhi)
    exact_mod_cast (div_le_div_iff_of_pos_right hfR).mp hv
  have hcount : zf+1+(yf-zf) = yf+1 := by omega
  obtain ⟨bin,hj,he⟩ := profileLookup_of_indices hidx
  have hmem {j : ℕ} (h : j ∈ Finset.Ico (zf+1) (zf+1+(yf-zf))) : bin j ∈ po.oneMed := by
    rw [he]
    exact List.mem_map.mpr ⟨j,List.mem_range'_1.mpr (Finset.mem_Ico.mp h),rfl⟩
  have hbd {j : ℕ} (h : j ∈ Finset.Ico (zf+1) (zf+1+(yf-zf))) :=
    profileAmount_bounds hf hd (bin j) (by rw [hj]; have := (Finset.mem_Ico.mp h).1; omega) (hamt _ (hmem h))
  apply groupSharpFromProfRounded_window_sound hGRH inc bin hj he hf (by omega)
  · have h4' := Real.add_one_le_exp lo.val; linarith
  · by_cases hzf : zf ≤ fq
    · simpa only [max_eq_right (by omega : zf+1 ≤ fq+1),Nat.add_sub_cancel] using hfloor
    · simpa only [max_eq_left (by omega : fq+1 ≤ zf+1),Nat.add_sub_cancel] using hlo
  · simpa only [hcount,Nat.add_sub_cancel] using hhi
  · exact hceil
  · rw [hcount]; omega
  · exact hnn
  · intro j h; simpa only [hj] using hbin (bin j) (hmem h)
  · intro j h; simpa only [hj] using (hbd h).1
  · intro j h; simpa only [hj] using (hbd h).2
  · exact hzero

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
