import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileRun
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileOff
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileState
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileDiag

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

structure ProfileConfigEquations (c : ProfileRunConfig) : Prop where
  grid : c.inv128 = inv128Val
  blk : c.blkSize = 2 * c.fsiR
  k19R : c.k19R = 19 * c.fsiR
  k19Q : c.k19Q = 19 * c.fsiQ
  exp1 : c.sExp1Hi = (expPosHi18 1 (2*c.fsiQ)).toNat
  rem2Lo : c.sRem2Lo = (expPosLo18 2 c.fsiQ).toNat
  rem2Hi : c.sRem2Hi = (expPosHi18 2 c.fsiQ).toNat
  rem3Hi : c.sRem3Hi = (expPosHi18 3 c.fsiQ).toNat
  aDen : c.aDenF = c.aQ.den*c.fsiQ
  bDen : c.bDenF = c.bQ.den*c.fsiQ
  aNum : c.aNumF = c.aQ.num*(c.fsiQ:ℤ)
  bNum : c.bNumF = c.bQ.num*(c.fsiQ:ℤ)
  norm : c.norm18 = ((RatQ.ofNat (if c.isLin then 2 else 6)).mul c.bQ).to18Hi.toNat
  base : c.rowYfR = headRow c.pK0Init

def ProfileRunState.pointers (s : ProfileRunState) : ProfilePointers :=
  ⟨s.pMax,s.pSp,s.pBlk1,s.pBlk0,s.pK0⟩

noncomputable def profileScale (c : ProfileRunConfig) : ℝ := ((if c.isLin then 2 else 6 : ℕ) : ℝ)*c.bQ.val

noncomputable def profileRunMass (c : ProfileRunConfig) (N : ℕ) (y : ℝ) (perQR : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  profileScale c * ∑ q ∈ swBinPrimes c.fsiQ j, ∑ r ∈ profileRDomain N y q j c.yf,
    (1 : ℝ) / ((q:ℝ)*r) * perQR q r

def profileScanLast (c : ProfileRunConfig) : ℕ :=
  max (c.bQ.num.toNat * c.fsiQ / (3*c.bQ.den) + 1) c.yf

structure ProfileFrame (c : ProfileRunConfig) (j : ℕ) (s : ProfileRunState) : Prop where
  exp : c.isLin = false →
    Real.exp (-((c.aQ.val - (j:ℝ)/c.fsiQ) - (c.rt.kStart:ℝ)/c.fsiR)/2) ≤ (s.exp1:ℝ)/S18N
  read : profileK0 c.fsiQ c.fsiR c.yf c.yfR j ≤ profileKMax c.bQ c.fsiQ c.fsiR j →
    s.pointers.Valid c.rt.kStart c.rt.kEnd c.rt.revRows (profileK0 c.fsiQ c.fsiR c.yf c.yfR j)
      (profileKMax c.bQ c.fsiQ c.fsiR j) (profileSplitCap c.aQ c.bQ c.fsiQ c.fsiR j) (2*c.fsiR)
  block : profileK0 c.fsiQ c.fsiR c.yf c.yfR j ≤ profileKMax c.bQ c.fsiQ c.fsiR j →
    s.blkSt.bMax < 999999999 → RemBlkExpValid c.isLin s.blkSt.bMax
      ((((profileSubNum c.bQ c.fsiQ (j-1) + (c.bQ.den:ℤ)):ℤ):ℝ) / ((c.bQ.den*c.fsiQ:ℕ):ℝ)) s.blkSt

theorem profileFrame_init {c : ProfileRunConfig} {exp0 : ℕ}
    (ho : RRevOrdered c.rt.kStart c.rt.kEnd c.rt.revRows)
    (hf : FwdPtrOk c.rt.kStart c.rt.kEnd c.rt.revRows c.pK0Init c.yfR)
    (he : c.isLin = false →
      Real.exp (-((c.aQ.val - ((c.zf+1:ℕ):ℝ)/c.fsiQ) - (c.rt.kStart:ℝ)/c.fsiR)/2) ≤
        (exp0:ℝ)/(S18N:ℝ)) :
    ProfileFrame c (c.zf+1)
      ⟨c.rt.revRows,c.rt.revRows,c.rt.revRows,c.rt.revRows,c.pK0Init,exp0,⟨999999999,0,0,0,0,0⟩⟩ := by
  refine ⟨he,fun _ => ProfilePointers.valid_init ho (hf.mono ?_),fun _ hs => (Nat.lt_irrefl _ hs).elim⟩
  unfold profileK0
  split <;> omega

structure ProfileFrameInputs (c : ProfileRunConfig) (zQ yQ : RatQ) (M : ℝ) : Prop where
  eqs : ProfileConfigEquations c
  pre : ProfPrecompValid c.isLin c.fsiQ c.fsiR c.rt.kStart c.rt.rScaleNat c.zf c.yfR c.aQ c.bQ zQ yQ
    c.invBHi c.invBLo c.Ai c.cs c.ce18 c.ceUmin18 c.c2E2Umin18 c.expAtUmin18 c.h4fLo c.h4fHi
    c.t1_yf c.tail_yf c.xs0Lo c.xs0Hi c.stepXsLo c.stepXsHi
  steps : RTableRowSteps c.fsiR c.rt.kStart (c.fsiR*c.rt.rScaleNat) c.isLin c.rt.kEnd c.rt.revRows
  quad : c.isLin = false → RTableQuadEnvSteps c.fsiR c.rt.kStart c.rt.kEnd c.rt.revRows
  ord : RRevOrdered c.rt.kStart c.rt.kEnd c.rt.revRows
  base : FwdPtrOk c.rt.kStart c.rt.kEnd c.rt.revRows c.pK0Init c.yfR ∧
    headRow c.pK0Init = rowAtRev c.rt.kEnd c.rt.revRows c.yfR
  fQ : 0 < c.fsiQ
  fR : 0 < c.fsiR
  divQ : c.fsiQ ∣ 128
  divR : c.fsiR ∣ 128
  start : 8*c.fsiR+1 ≤ c.rt.kStart
  endCap : c.rt.kEnd ≤ 10000*c.fsiR
  aWF : c.aQ.WF
  bWF : c.bQ.WF
  yWF : yQ.WF
  b1 : 1 ≤ c.bQ.val
  bH4 : c.isLin = false → harmonicSum 4 ≤ c.bQ.val
  b10k : c.bQ.val ≤ 10001
  y8 : 8 ≤ yQ.val
  zf : (c.zf:ℝ)/c.fsiQ = zQ.val
  yf : (c.yf:ℝ)/c.fsiQ = yQ.val
  yfR : (c.yfR:ℝ)/c.fsiR = yQ.val
  z1 : 1 ≤ c.zf
  Mpos : 0 < M
  aM : c.aQ.val ≤ Real.log M
  Mb : Real.log M ≤ c.bQ.val

theorem profileFrame_exp_next {c : ProfileRunConfig} {j : ℕ} {s : ProfileRunState}
    (h : ProfileFrame c j s) (he : ProfileConfigEquations c) (hf : 0 < c.fsiQ) :
    c.isLin = false → Real.exp (-((c.aQ.val - ((j+1:ℕ):ℝ)/c.fsiQ) - (c.rt.kStart:ℝ)/c.fsiR)/2) ≤
      ((if c.isLin then 0 else mulHiN s.exp1 c.sExp1Hi : ℕ):ℝ)/S18N := by
  intro hl
  simpa only [hl,Bool.false_eq_true,↓reduceIte,he.exp1] using profileExp_step hf (h.exp hl)

theorem profileFrame_inactive_next {c : ProfileRunConfig} {j : ℕ} {s : ProfileRunState}
    (hn : ¬ profileK0 c.fsiQ c.fsiR c.yf c.yfR j ≤ profileKMax c.bQ c.fsiQ c.fsiR j)
    (he : c.isLin = false →
      Real.exp (-((c.aQ.val - ((j+1:ℕ):ℝ)/c.fsiQ) - (c.rt.kStart:ℝ)/c.fsiR)/2) ≤ (s.exp1:ℝ)/S18N) :
    ProfileFrame c (j+1) s := by
  have hno : ¬ profileK0 c.fsiQ c.fsiR c.yf c.yfR (j+1) ≤ profileKMax c.bQ c.fsiQ c.fsiR (j+1) :=
    fun h => hn (((profileK0_monotone ..) (Nat.le_succ j)).trans (h.trans ((profileKMax_antitone ..) (Nat.le_succ j))))
  exact ⟨he,fun h => (hno h).elim,fun h => (hno h).elim⟩

theorem profileSkip_le_yf {c : ProfileRunConfig} {z y : RatQ} {M : ℝ} {j : ℕ}
    (D : ProfileFrameInputs c z y M) (hl : j ≤ profileScanLast c) (hn : profileRunBSub c j ≤ 0) :
    j ≤ c.yf := by
  by_contra h
  have hj : j ≤ c.bQ.num.toNat * c.fsiQ / (3*c.bQ.den) + 1 := by
    unfold profileScanLast at hl; omega
  have hj' : j-1 ≤ c.bQ.num.toNat * c.fsiQ / (3*c.bQ.den) := by omega
  have hd := D.bWF
  have hx := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<3) hd)).mp hj'
  have hbn : 0 < c.bQ.num := by
    have hpos := (show (0:ℝ) < c.bQ.val from zero_lt_one.trans_le D.b1)
    unfold RatQ.val at hpos
    have := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hd)).mp hpos
    exact_mod_cast this
  have hn' := Int.toNat_of_nonneg hbn.le
  have hprod : 0 < c.bQ.num.toNat*c.fsiQ := Nat.mul_pos (by omega) D.fQ
  have hbad : c.bQ.num.toNat*c.fsiQ ≤ (j-1)*c.bQ.den := by
    unfold profileRunBSub at hn
    rw [D.eqs.bNum] at hn
    have hcast : (c.bQ.num.toNat:ℤ) * c.fsiQ ≤ (((j-1)*c.bQ.den:ℕ):ℤ) := by rw [hn']; omega
    exact_mod_cast hcast
  rw [show (j-1)*(3*c.bQ.den) = 3*((j-1)*c.bQ.den) by ring] at hx
  omega

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
