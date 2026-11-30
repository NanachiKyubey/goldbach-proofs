import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Finite Domain & Geometry Bounds for `SwQrAll` (`SwQrSoundBounds.lean`)

Zero-Mathlib (`Init`-only) `decide +kernel` verification of uniform well-formedness,
range bounds (`≤ 3000`, span `< 1000`), and tapered-endpoint equality (`qHi = rHi + trans`
when `trans > 0 ∧ qLo = rLo`) across all `6,126` entries in `qrTreeOfChunk 1..18`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Uniform geometric & numeric range bounds for a `QrCertSpec`. -/
def qrSpecBounded (sp : QrCertSpec) : Bool :=
  sp.qLo.isPos && sp.qHi.isPos && sp.rLo.isPos && sp.rHi.isPos &&
  sp.trans.isNonneg && sp.midRamp.isNonneg &&
  RatQ.le ⟨32, 10⟩ sp.qLo && RatQ.lt sp.qLo sp.qHi && RatQ.le sp.qHi ⟨3000, 1⟩ &&
  RatQ.le ⟨32, 10⟩ sp.rLo && RatQ.le sp.rLo sp.rHi && RatQ.le sp.rHi ⟨3000, 1⟩ &&
  RatQ.le sp.trans ⟨100, 1⟩ && RatQ.le sp.midRamp ⟨100, 1⟩ &&
  (if sp.trans.isPos then RatQ.le ⟨1, 1000000⟩ sp.trans else true) &&
  (if sp.trans.isPos && sp.qLo == sp.rLo then
    RatQ.le sp.qHi (sp.rHi.add sp.trans) && RatQ.le (sp.rHi.add sp.trans) sp.qHi
   else true) &&
  (if sp.checkSmooth || sp.checkStrips then
    RatQ.le ⟨32, 10⟩ (sp.rLo.sub sp.midRamp)
   else true) &&
  RatQ.le (sp.qHi.sub sp.qLo) ⟨1000, 1⟩ &&
  RatQ.le ((sp.rHi.add (RatQ.max sp.trans sp.midRamp)).sub (sp.rLo.sub sp.midRamp)) ⟨1000, 1⟩

private theorem qrTree_01_bd : qrTree_01.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_02_bd : qrTree_02.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_03_bd : qrTree_03.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_04_bd : qrTree_04.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_05_bd : qrTree_05.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_06_bd : qrTree_06.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_07_bd : qrTree_07.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_08_bd : qrTree_08.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_09_bd : qrTree_09.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_10_bd : qrTree_10.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_11_bd : qrTree_11.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_12_bd : qrTree_12.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_13_bd : qrTree_13.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_14_bd : qrTree_14.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_15_bd : qrTree_15.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_16_bd : qrTree_16.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_17_bd : qrTree_17.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel
private theorem qrTree_18_bd : qrTree_18.allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by decide +kernel

theorem qrTreeOfChunk_bounded (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    (qrTreeOfChunk k).allAt (fun _ p => qrSpecBounded p.1) 0 1 = true := by
  match k with
  | 1 => exact qrTree_01_bd | 2 => exact qrTree_02_bd | 3 => exact qrTree_03_bd
  | 4 => exact qrTree_04_bd | 5 => exact qrTree_05_bd | 6 => exact qrTree_06_bd
  | 7 => exact qrTree_07_bd | 8 => exact qrTree_08_bd | 9 => exact qrTree_09_bd
  | 10 => exact qrTree_10_bd | 11 => exact qrTree_11_bd | 12 => exact qrTree_12_bd
  | 13 => exact qrTree_13_bd | 14 => exact qrTree_14_bd | 15 => exact qrTree_15_bd
  | 16 => exact qrTree_16_bd | 17 => exact qrTree_17_bd | 18 => exact qrTree_18_bd
  | 0 => contradiction
  | _ + 19 => exfalso; lia

theorem qrTreeOfChunk_get_ok_bounded {k idx : Nat} {sp : QrCertSpec} {mp : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 18)
    (hget : (qrTreeOfChunk k).get idx = some (sp, mp)) :
    ∃ qr, (chunkQrTabOf k).get idx = some qr ∧
      qrSpecBounded sp = true ∧ checkQrEntryFast sp mp qr = true := by
  obtain ⟨qr, hqr, hok⟩ := qrTreeOfChunk_get_ok hk1 hk2 hget
  have hbd := MapTree.get_of_allAt_root (qrTreeOfChunk_bounded k hk1 hk2) hget
  exact ⟨qr, hqr, hbd, hok⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
