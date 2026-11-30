import GBLinnikShortQ1Prefix21Data
import GBLinnikShortQ1Prefix21KernelCheck1
import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1Prefix21KernelCheck2
import GBLinnikShortQ1Prefix21KernelCheck3
import GBLinnikShortQ1Prefix21KernelNum76
import GBLinnikShortQ1Prefix21KernelNum77
import GBLinnikShortQ1Prefix21KernelNum78
namespace GBLinnikShortQ1Core.Prefix21
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 40 37 1 (startRows GBLinnikShortQ1Weights.w2) (rootMass 40)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w2 22) (GBLinnikGuardedKernel.init 1024 31 (2^50)) GBLinnikShortQ1Raw.Prefix21.c25 GBLinnikShortQ1Raw.Prefix21.check1

theorem check2 : (df 40 37 25 (midRows GBLinnikShortQ1Weights.w2) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w2 24) GBLinnikShortQ1Raw.Prefix21.c25 GBLinnikShortQ1Raw.Prefix21.c49 GBLinnikShortQ1Raw.Prefix21.check2

theorem check3 : (df 40 37 49 (preRows 76 GBLinnikShortQ1Weights.w2) (c49)).checked c75 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w2 26) GBLinnikShortQ1Raw.Prefix21.c49 GBLinnikShortQ1Raw.Prefix21.c75 GBLinnikShortQ1Raw.Prefix21.check3

theorem num76 : smallMomentD 76 76 40 37 GBLinnikShortQ1Weights.w2 c75 ≤
    momentCap 76 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 0)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix21.c75
  change _ = smallMomentD 76 76 40 37 GBLinnikShortQ1Weights.w2 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix21.num76

theorem num77 : smallMomentD 76 77 40 37 GBLinnikShortQ1Weights.w2 c75 ≤
    momentCap 77 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 1)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix21.c75
  change _ = smallMomentD 76 77 40 37 GBLinnikShortQ1Weights.w2 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix21.num77

theorem num78 : smallMomentD 76 78 40 37 GBLinnikShortQ1Weights.w2 c75 ≤
    momentCap 78 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 2)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix21.c75
  change _ = smallMomentD 76 78 40 37 GBLinnikShortQ1Weights.w2 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix21.num78
end GBLinnikShortQ1Core.Prefix21
