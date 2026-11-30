import BuchstabSwitchingK2.FiniteSlabs.CoverAll
import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Global Pure-Kernel Audit Certificates (`GlobalAuditCerts.lean`)

Zero-Mathlib (`Init`-only) pure-kernel (`decide +kernel`, zero `native_decide`, zero `sorry`)
verification of all global table, index-bound, kernel-moment, beta-table, quad-bin,
non-pruned-chunk, and per-cell structural + switched-norm + endpoint-fee invariants across
`Chunk01..Chunk18` (`1,885` cells on `[4283/100, 3685]`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Binary-Trie Index Upper Bounds (`BinTab`, `TreeMetaTab`, `DpRowTab`) -/

def BinTab.allIdxLtAux (offset step bound : Nat) : BinTab → Bool
  | .empty => true
  | .node _ ev od =>
    Nat.blt offset bound &&
    ev.allIdxLtAux (offset + step) (2 * step) bound &&
    od.allIdxLtAux (offset + 2 * step) (2 * step) bound

def BinTab.allIdxLt (t : BinTab) (bound : Nat) : Bool :=
  t.allIdxLtAux 0 1 bound

theorem BinTab.allIdxLtAux_sound {t : BinTab} {offset step bound : Nat}
    (h : t.allIdxLtAux offset step bound = true) :
    ∀ idx box, t.get idx = some box → offset + idx * step < bound := by
  induction t generalizing offset step with
  | empty => intro idx box hget; simp [BinTab.get] at hget
  | node v ev od ihev ihod =>
    simp only [BinTab.allIdxLtAux, Bool.and_eq_true, Nat.blt_eq] at h
    intro idx box hget
    cases idx with
    | zero => simpa using h.1.1
    | succ k =>
      simp only [BinTab.get] at hget
      by_cases hpar : (k % 2 == 0) = true
      · simp only [hpar, ↓reduceIte] at hget
        have hk := ihev h.1.2 (k / 2) box hget
        have hmod : k % 2 = 0 := beq_iff_eq.mp hpar
        have hdiv : 2 * (k / 2) = k := by
          have := Nat.div_add_mod k 2
          rw [hmod, Nat.add_zero] at this
          exact this
        have heq : offset + (k + 1) * step = offset + step + (k / 2) * (2 * step) := by
          have : (k + 1) * step = step + (k / 2) * (2 * step) := by
            calc (k + 1) * step = step + k * step := by rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
              _ = step + (2 * (k / 2)) * step := by rw [hdiv]
              _ = step + (k / 2) * (2 * step) := by
                rw [Nat.mul_comm 2 (k / 2), Nat.mul_assoc]
          rw [this, Nat.add_assoc]
        rw [heq]; exact hk
      · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hget
        have hk := ihod h.2 (k / 2) box hget
        have hmod : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h0 => hpar (beq_iff_eq.mpr h0)
          have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
          cases hm : k % 2 with
          | zero => exact absurd hm hne
          | succ m =>
            cases m with
            | zero => rfl
            | succ m' =>
              rw [hm] at hlt
              exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 m'))
        have hdiv : 2 * (k / 2) + 1 = k := by
          have := Nat.div_add_mod k 2
          rw [hmod] at this
          exact this
        have hk1 : k + 1 = 2 * (k / 2) + 2 := by
          have := congrArg (· + 1) hdiv
          exact this.symm
        have heq : offset + (k + 1) * step = offset + 2 * step + (k / 2) * (2 * step) := by
          have : (k + 1) * step = 2 * step + (k / 2) * (2 * step) := by
            calc (k + 1) * step = (2 * (k / 2) + 2) * step := by rw [hk1]
              _ = 2 * step + (2 * (k / 2)) * step := by rw [Nat.add_comm, Nat.add_mul]
              _ = 2 * step + (k / 2) * (2 * step) := by
                rw [Nat.mul_comm 2 (k / 2), Nat.mul_assoc]
          rw [this, Nat.add_assoc]
        rw [heq]; exact hk

theorem BinTab.allIdxLt_sound {t : BinTab} {bound : Nat} (h : t.allIdxLt bound = true) :
    ∀ idx box, t.get idx = some box → idx < bound := by
  intro idx box hget
  have := BinTab.allIdxLtAux_sound h idx box hget
  simpa using this

def TreeMetaTab.allIdxLtAux (offset step bound : Nat) : TreeMetaTab → Bool
  | .empty => true
  | .node _ ev od =>
    Nat.blt offset bound &&
    ev.allIdxLtAux (offset + step) (2 * step) bound &&
    od.allIdxLtAux (offset + 2 * step) (2 * step) bound

def TreeMetaTab.allIdxLt (t : TreeMetaTab) (bound : Nat) : Bool :=
  t.allIdxLtAux 0 1 bound

theorem TreeMetaTab.allIdxLtAux_sound {t : TreeMetaTab} {offset step bound : Nat}
    (h : t.allIdxLtAux offset step bound = true) :
    ∀ idx tm, t.get idx = some tm → offset + idx * step < bound := by
  induction t generalizing offset step with
  | empty => intro idx tm hget; simp [TreeMetaTab.get] at hget
  | node v ev od ihev ihod =>
    simp only [TreeMetaTab.allIdxLtAux, Bool.and_eq_true, Nat.blt_eq] at h
    intro idx tm hget
    cases idx with
    | zero => simpa using h.1.1
    | succ k =>
      simp only [TreeMetaTab.get] at hget
      by_cases hpar : (k % 2 == 0) = true
      · simp only [hpar, ↓reduceIte] at hget
        have hk := ihev h.1.2 (k / 2) tm hget
        have hmod : k % 2 = 0 := beq_iff_eq.mp hpar
        have hdiv : 2 * (k / 2) = k := by
          have := Nat.div_add_mod k 2
          rw [hmod, Nat.add_zero] at this
          exact this
        have heq : offset + (k + 1) * step = offset + step + (k / 2) * (2 * step) := by
          have : (k + 1) * step = step + (k / 2) * (2 * step) := by
            calc (k + 1) * step = step + k * step := by rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
              _ = step + (2 * (k / 2)) * step := by rw [hdiv]
              _ = step + (k / 2) * (2 * step) := by
                rw [Nat.mul_comm 2 (k / 2), Nat.mul_assoc]
          rw [this, Nat.add_assoc]
        rw [heq]; exact hk
      · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hget
        have hk := ihod h.2 (k / 2) tm hget
        have hmod : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h0 => hpar (beq_iff_eq.mpr h0)
          have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
          cases hm : k % 2 with
          | zero => exact absurd hm hne
          | succ m =>
            cases m with
            | zero => rfl
            | succ m' =>
              rw [hm] at hlt
              exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 m'))
        have hdiv : 2 * (k / 2) + 1 = k := by
          have := Nat.div_add_mod k 2
          rw [hmod] at this
          exact this
        have hk1 : k + 1 = 2 * (k / 2) + 2 := by
          have := congrArg (· + 1) hdiv
          exact this.symm
        have heq : offset + (k + 1) * step = offset + 2 * step + (k / 2) * (2 * step) := by
          have : (k + 1) * step = 2 * step + (k / 2) * (2 * step) := by
            calc (k + 1) * step = (2 * (k / 2) + 2) * step := by rw [hk1]
              _ = 2 * step + (2 * (k / 2)) * step := by rw [Nat.add_comm, Nat.add_mul]
              _ = 2 * step + (k / 2) * (2 * step) := by
                rw [Nat.mul_comm 2 (k / 2), Nat.mul_assoc]
          rw [this, Nat.add_assoc]
        rw [heq]; exact hk

theorem TreeMetaTab.allIdxLt_sound {t : TreeMetaTab} {bound : Nat} (h : t.allIdxLt bound = true) :
    ∀ idx tm, t.get idx = some tm → idx < bound := by
  intro idx tm hget
  have := TreeMetaTab.allIdxLtAux_sound h idx tm hget
  simpa using this

def DpRowTab.noPruned : DpRowTab → Bool
  | .empty => true
  | .node r ev od =>
    (match r with | .pruned _ _ _ => false | _ => true) &&
    ev.noPruned && od.noPruned

theorem DpRowTab.noPruned_sound {t : DpRowTab} (h : t.noPruned = true) :
    ∀ idx md tid tot, t.get idx ≠ some (.pruned md tid tot) := by
  induction t with
  | empty => intro idx md tid tot; simp [DpRowTab.get]
  | node r ev od ihev ihod =>
    simp only [DpRowTab.noPruned, Bool.and_eq_true] at h
    intro idx md tid tot hget
    cases idx with
    | zero =>
      simp only [DpRowTab.get, Option.some.injEq] at hget
      subst hget
      simp at h
    | succ k =>
      simp only [DpRowTab.get] at hget
      split at hget
      · exact ihev h.1.2 (k / 2) md tid tot hget
      · exact ihod h.2 (k / 2) md tid tot hget

/-! ## 2. `checkBetaZeroTabRange` Monotonicity -/

theorem checkBetaZeroTabRange_go_mono {grid : SharedPrimeGrid} :
    ∀ (r₁ r₂ start : Nat), r₁ ≤ r₂ →
      checkBetaZeroTabRange.go grid r₂ start = true →
      checkBetaZeroTabRange.go grid r₁ start = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | r₁ + 1, r₂ + 1, start, hle, h => by
    unfold checkBetaZeroTabRange.go at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkBetaZeroTabRange_go_mono r₁ r₂ (start + 1) (Nat.le_of_succ_le_succ hle) h.2⟩

theorem checkBetaZeroTabRange_mono {grid : SharedPrimeGrid} {k maxK : Nat}
    (hle : k ≤ maxK) (h : checkBetaZeroTabRange grid maxK = true) :
    checkBetaZeroTabRange grid k = true :=
  checkBetaZeroTabRange_go_mono (k + 1) (maxK + 1) 0 (Nat.succ_le_succ hle) h

/-! ## 3. Global Pure-Kernel Certificates (`decide +kernel`) -/

theorem kernelMoments_valid : checkKernelMomentsCert sharedGridsExt = true := by
  decide +kernel

theorem betaZeroTab_g16_valid :
    checkBetaZeroTabRange SharedDataInternal.sharedGrid16 461 = true := by
  decide +kernel

theorem betaZeroTab_g8_valid :
    checkBetaZeroTabRange SharedDataInternal.sharedGrid8 457 = true := by
  decide +kernel

theorem quadBins_g16_valid :
    checkGridQuadBinsRange SharedDataInternal.sharedGrid16 285 = true := by
  decide +kernel

theorem quadBins_g8_valid :
    checkGridQuadBinsRange SharedDataInternal.sharedGrid8 603 = true := by
  decide +kernel

theorem binTab_maxIdx_g16 :
    SharedDataInternal.sharedGrid16.bins.allIdxLt 286 = true := by
  decide +kernel

theorem binTab_maxIdx_g8 :
    SharedDataInternal.sharedGrid8.bins.allIdxLt 604 = true := by
  decide +kernel

theorem sharedTreeEntries_length_eq : sharedTreeEntries.length = 1556 := by
  decide +kernel

theorem treeMetaTab_allIdxLt : sharedGridsExt.treeMetaTab.allIdxLt 1556 = true := by
  decide +kernel

theorem treeMetaTab_bound :
    ∀ idx tm, sharedGridsExt.treeMetaTab.get idx = some tm → idx < sharedTreeEntries.length := by
  rw [sharedTreeEntries_length_eq]
  exact TreeMetaTab.allIdxLt_sound treeMetaTab_allIdxLt

/-! ## 4. Non-Pruned Chunks (`Chunk03..Chunk18`) Pure-Kernel Certificates -/

theorem noPruned_ch03 : chunk03.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch04 : chunk04.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch05 : chunk05.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch06 : chunk06.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch07 : chunk07.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch08 : chunk08.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch09 : chunk09.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch10 : chunk10.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch11 : chunk11.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch12 : chunk12.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch13 : chunk13.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch14 : chunk14.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch15 : chunk15.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch16 : chunk16.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch17 : chunk17.dpTab.noPruned = true := by decide +kernel
theorem noPruned_ch18 : chunk18.dpTab.noPruned = true := by decide +kernel

/-! ## 5. Per-Cell Structural, Cap, Switched-Norm & Endpoint-Fee Checks (`Chunk01..Chunk18`) -/

def gridMaxBinFor (stepInv : Nat) : Nat :=
  if stepInv == 16 then 285
  else if stepInv == 8 then 603
  else if stepInv == 4 then 458
  else if stepInv == 2 then 590
  else if stepInv == 1 then 1201
  else 0

def checkCellGlobalProps (c : FiniteCellCert) : Bool :=
  (c.stepInv == 16 || c.stepInv == 8 || c.stepInv == 4 || c.stepInv == 2 || c.stepInv == 1) &&
  Nat.ble 1 c.zBin &&
  Nat.ble c.stepInv c.zBin &&
  Nat.ble (max c.yBin (c.ordCap / 2)) (gridMaxBinFor c.stepInv) &&
  (!(Nat.blt (c.ordCap / 2) (13 * c.stepInv)) || Nat.ble (14 * c.stepInv) (gridMaxBinFor c.stepInv)) &&
  Nat.ble (4283 * c.aDen) (100 * c.aNum) &&
  Nat.ble (c.lowerCap * c.aDen) (c.aNum * c.stepInv) &&
  Nat.ble (c.ordCap * c.aDen) (c.aNum * c.stepInv) &&
  (!(c.lowerMode == 2) || c.ordFoldPrime != 0) &&
  (!(c.ordFoldPrime != 0) ||
    ((c.stepInv == 16 || c.stepInv == 8) &&
     Nat.ble (ordFoldBlock c.stepInv c.ordFoldPrime).1 c.zBin)) &&
  (!(c.mode == .quad) ||
    ((c.stepInv == 16 && Nat.ble (max c.lowerCap c.ordCap) 461) ||
     (c.stepInv == 8 && Nat.ble (max c.lowerCap c.ordCap) 457))) &&
  (!(c.mode == .quad) || Nat.ble c.primeLogSteps 4) &&
  Nat.ble (16 * c.bNum) (c.bDen * 2 ^ 64) &&
  Nat.ble (16 * c.zBin) (c.stepInv * 2 ^ 64) &&
  c.switchGroups.all (fun g =>
    Nat.ble (16 * ((g.cap - 1) / 3)) (c.stepInv * 2 ^ 64) &&
    Nat.ble (3 * ((g.cap - 1) / 3) + 1) g.cap)

theorem globalProps_ch01 : chunk01.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch02 : chunk02.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch03 : chunk03.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch04 : chunk04.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch05 : chunk05.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch06 : chunk06.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch07 : chunk07.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch08 : chunk08.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch09 : chunk09.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch10 : chunk10.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch11 : chunk11.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch12 : chunk12.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch13 : chunk13.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch14 : chunk14.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch15 : chunk15.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch16 : chunk16.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch17 : chunk17.certs.all checkCellGlobalProps = true := by decide +kernel
theorem globalProps_ch18 : chunk18.certs.all checkCellGlobalProps = true := by decide +kernel

theorem globalProps_all18 :
    ∀ ch ∈ (allChunks ++ [chunk17, chunk18]), ∀ c ∈ ch.certs, checkCellGlobalProps c = true := by
  intro ch hch c hc
  have hmem : ch = chunk01 ∨ ch = chunk02 ∨ ch = chunk03 ∨ ch = chunk04 ∨
      ch = chunk05 ∨ ch = chunk06 ∨ ch = chunk07 ∨ ch = chunk08 ∨
      ch = chunk09 ∨ ch = chunk10 ∨ ch = chunk11 ∨ ch = chunk12 ∨
      ch = chunk13 ∨ ch = chunk14 ∨ ch = chunk15 ∨ ch = chunk16 ∨
      ch = chunk17 ∨ ch = chunk18 := by
    simpa [allChunks, chunksFrom01, chunksFrom02, chunksFrom03, chunksFrom04,
      chunksFrom05, chunksFrom06, chunksFrom07, chunksFrom08, chunksFrom09,
      chunksFrom10, chunksFrom11, chunksFrom12, chunksFrom13, chunksFrom14,
      chunksFrom15, chunksFrom16] using hch
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp globalProps_ch01 c hc
  · exact List.all_eq_true.mp globalProps_ch02 c hc
  · exact List.all_eq_true.mp globalProps_ch03 c hc
  · exact List.all_eq_true.mp globalProps_ch04 c hc
  · exact List.all_eq_true.mp globalProps_ch05 c hc
  · exact List.all_eq_true.mp globalProps_ch06 c hc
  · exact List.all_eq_true.mp globalProps_ch07 c hc
  · exact List.all_eq_true.mp globalProps_ch08 c hc
  · exact List.all_eq_true.mp globalProps_ch09 c hc
  · exact List.all_eq_true.mp globalProps_ch10 c hc
  · exact List.all_eq_true.mp globalProps_ch11 c hc
  · exact List.all_eq_true.mp globalProps_ch12 c hc
  · exact List.all_eq_true.mp globalProps_ch13 c hc
  · exact List.all_eq_true.mp globalProps_ch14 c hc
  · exact List.all_eq_true.mp globalProps_ch15 c hc
  · exact List.all_eq_true.mp globalProps_ch16 c hc
  · exact List.all_eq_true.mp globalProps_ch17 c hc
  · exact List.all_eq_true.mp globalProps_ch18 c hc

end BuchstabSwitchingK2.FiniteSlabs
