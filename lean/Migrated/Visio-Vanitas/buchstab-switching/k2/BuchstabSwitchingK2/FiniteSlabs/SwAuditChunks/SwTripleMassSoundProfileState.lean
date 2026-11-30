import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundTableA
set_option autoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem profileExp_init {arg : RatQ} (hw : arg.WF) (hlo : -(20000 : ℝ) ≤ arg.val) :
    Real.exp (-arg.val / 2) ≤
      ((if arg.isNonneg then (expNegHi18 arg.num.toNat (2*arg.den)).toNat
        else (expPosHi18 (-arg.num).toNat (2*arg.den)).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
  have hden : 0 < arg.den := hw
  have hd : (0 : ℝ) < (arg.den : ℝ) := Nat.cast_pos.mpr hw
  by_cases h : arg.isNonneg = true
  · simp only [h, ↓reduceIte]
    have he := expNegHi18_toNat_sound arg.num.toNat (den := 2*arg.den) (by omega)
    have hc : (arg.num.toNat : ℝ) = (arg.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (RatQ.isNonneg_iff.mp h).1
    convert he using 1; congr 1
    unfold RatQ.val
    push_cast
    rw [hc]
    ring
  · simp only [h]
    have hn : arg.num < 0 := lt_of_not_ge (fun ha => h (RatQ.isNonneg_iff.mpr ⟨ha,hw⟩))
    have hc : ((-arg.num).toNat : ℝ) = -(arg.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)
    have hlow := (le_div_iff₀ hd).mp hlo
    have hr : (16:ℝ) * ((-arg.num).toNat : ℝ) ≤ (2 * (arg.den:ℝ)) * 2^30 := by rw [hc]; linarith only [hlow,hd]
    have hs : 16 * (-arg.num).toNat ≤ 2*arg.den*2^30 := by exact_mod_cast hr
    have he := expPosHi18_toNat_sound (by omega : 0 < 2*arg.den) hs
    convert he using 1 <;> congr 1
    unfold RatQ.val
    push_cast
    rw [hc]
    ring

theorem profileExp_step {f j v : ℕ} {a r : ℝ} (hf : 0 < f)
    (h : Real.exp (-((a - (j : ℝ)/f) - r)/2) ≤ (v : ℝ)/S18N) :
    Real.exp (-((a - ((j+1 : ℕ) : ℝ)/f) - r)/2) ≤
      (mulHiN v (expPosHi18 1 (2*f)).toNat : ℝ)/S18N := by
  have he := expPosHi18_toNat_sound (num := 1) (by omega : 0 < 2*f) (by omega)
  have ha : -((a - ((j+1 : ℕ) : ℝ)/f) - r)/2 =
      -((a - (j:ℝ)/f) - r)/2 + (1 : ℝ)/((2*f : ℕ) : ℝ) := by push_cast; ring
  rw [ha,Real.exp_add]
  exact mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le h (by simpa only [Nat.cast_one] using he)

theorem profileBlock_step (isLin : Bool) {st : RemBlkExp} {b : RatQ} {j f idx : ℕ}
    (hb : b.WF) (hf : 0 < f)
    (hprev : idx = st.bMax → RemBlkExpValid isLin st.bMax
      (((b.num * (f : ℤ) - ((j-1)*b.den : ℕ) + (b.den : ℤ) : ℤ) : ℝ) / ((b.den*f : ℕ) : ℝ)) st) :
    let n : ℤ := b.num * (f : ℤ) - ((j-1)*b.den : ℕ)
    RemBlkExpValid isLin idx ((n:ℝ)/((b.den*f : ℕ):ℝ))
      (stepRemBlkExpNat isLin st idx n (b.den*f) (expPosLo18 2 f).toNat
        (expPosHi18 2 f).toNat (expPosHi18 3 f).toNat) := by
  intro n
  apply stepRemBlkExpNat_valid isLin hb hf (bSubQNumOld := n + b.den) (by omega)
  · simpa only [Nat.cast_ofNat] using expPosLo18_toNat_sound (num:=2) hf (by omega)
  · simpa only [Nat.cast_ofNat] using expPosHi18_toNat_sound (num:=2) hf (by omega)
  · simpa only [Nat.cast_ofNat] using expPosHi18_toNat_sound (num:=3) hf (by omega)
  · exact hprev

theorem profileExp_init_for_cell {aQ : RatQ} {zf f kStart fr : ℕ}
    (ha : aQ.WF) (hf : 0 < f) (hr : 0 < fr) (ha0 : 0 ≤ aQ.val)
    (hz : zf ≤ 10000*f) (hk : kStart ≤ 5000*fr + 1) :
    let qh : RatQ := ⟨(zf+1 : ℤ),f⟩
    let ref : RatQ := ⟨(kStart : ℤ),fr⟩
    let arg := (aQ.sub qh).sub ref
    Real.exp (-((aQ.val - ((zf+1 : ℕ):ℝ)/f) - (kStart:ℝ)/fr)/2) ≤
      ((if arg.isNonneg then (expNegHi18 arg.num.toNat (2*arg.den)).toNat
        else (expPosHi18 (-arg.num).toNat (2*arg.den)).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
  intro qh ref arg
  have hq : qh.val = ((zf+1 : ℕ) : ℝ) / f := by dsimp [qh,RatQ.val]; push_cast; rfl
  have href : ref.val = (kStart : ℝ)/fr := by simp [ref,RatQ.val]
  have hv : arg.val = (aQ.val - ((zf+1 : ℕ):ℝ)/f) - (kStart:ℝ)/fr := by
    rw [RatQ.sub_val (RatQ.sub_wf _ _) (show ref.WF from hr), RatQ.sub_val ha (show qh.WF from hf), hq, href]
  rw [← hv]
  apply profileExp_init (RatQ.sub_wf _ _)
  rw [hv]
  have hqhi : ((zf+1 : ℕ):ℝ)/(f:ℝ) ≤ 10001 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hf)]
    exact_mod_cast (show zf+1 ≤ 10001*f by omega)
  have hrefhi : (kStart:ℝ)/(fr:ℝ) ≤ 5001 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr)]
    exact_mod_cast (show kStart ≤ 5001*fr by omega)
  linarith only [hqhi,hrefhi,ha0]

theorem profileBlock_first {b : RatQ} {f j idx : ℕ} (hb : b.WF) (hf : 0 < f)
    (hi : idx < 999999999) (isLin : Bool) :
    let st : RemBlkExp := ⟨999999999,0,0,0,0,0⟩
    let n : ℤ := b.num * (f : ℤ) - ((j-1)*b.den : ℕ)
    RemBlkExpValid isLin idx ((n:ℝ)/((b.den*f : ℕ):ℝ))
      (stepRemBlkExpNat isLin st idx n (b.den*f) (expPosLo18 2 f).toNat
        (expPosHi18 2 f).toNat (expPosHi18 3 f).toNat) := by
  intro st n
  exact profileBlock_step isLin hb hf (fun h => (hi.ne h).elim)

theorem profileBlock_succ {b : RatQ} {f j idx : ℕ} {st : RemBlkExp}
    (hb : b.WF) (hf : 0 < f) (hj : 1 ≤ j) (isLin : Bool)
    (hp : idx = st.bMax → RemBlkExpValid isLin st.bMax
      (((b.num * (f : ℤ) - ((j-1)*b.den : ℕ) : ℤ) : ℝ) / ((b.den*f : ℕ) : ℝ)) st) :
    let n : ℤ := b.num * (f : ℤ) - (j*b.den : ℕ)
    RemBlkExpValid isLin idx ((n:ℝ)/((b.den*f : ℕ):ℝ))
      (stepRemBlkExpNat isLin st idx n (b.den*f) (expPosLo18 2 f).toNat
        (expPosHi18 2 f).toNat (expPosHi18 3 f).toNat) := by
  intro n
  apply stepRemBlkExpNat_valid isLin hb hf (bSubQNumOld := b.num * (f:ℤ) - ((j-1)*b.den:ℕ))
  · have hmul : j*b.den = (j-1)*b.den + b.den := by rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    dsimp only [n]; rw [hmul]; push_cast; ring
  · simpa only [Nat.cast_ofNat] using expPosLo18_toNat_sound (num:=2) hf (by omega)
  · simpa only [Nat.cast_ofNat] using expPosHi18_toNat_sound (num:=2) hf (by omega)
  · simpa only [Nat.cast_ofNat] using expPosHi18_toNat_sound (num:=3) hf (by omega)
  · exact hp

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
