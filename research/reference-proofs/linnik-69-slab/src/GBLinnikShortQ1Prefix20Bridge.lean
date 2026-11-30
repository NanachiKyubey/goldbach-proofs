import GBLinnikShortQ1Prefix20Data
import GBLinnikShortQ1Prefix20KernelCheck1
import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1Prefix20KernelCheck2
import GBLinnikShortQ1Prefix20KernelCheck3
import GBLinnikShortQ1Prefix20KernelNum71
import GBLinnikShortQ1Prefix20KernelNum72
import GBLinnikShortQ1Prefix20KernelNum73
import GBLinnikShortQ1Prefix20KernelNum74
import GBLinnikShortQ1Prefix20KernelNum75
namespace GBLinnikShortQ1Core.Prefix20
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 35 38 1 (startRows GBLinnikShortQ1Weights.w2) (rootMass 35)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w2 22) (GBLinnikGuardedKernel.init 1024 26 (2^50)) GBLinnikShortQ1Raw.Prefix20.c25 GBLinnikShortQ1Raw.Prefix20.check1

theorem check2 : (df 35 38 25 (midRows GBLinnikShortQ1Weights.w2) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w2 24) GBLinnikShortQ1Raw.Prefix20.c25 GBLinnikShortQ1Raw.Prefix20.c49 GBLinnikShortQ1Raw.Prefix20.check2

theorem check3 : (df 35 38 49 (preRows 71 GBLinnikShortQ1Weights.w2) (c49)).checked c70 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w2 21) GBLinnikShortQ1Raw.Prefix20.c49 GBLinnikShortQ1Raw.Prefix20.c70 GBLinnikShortQ1Raw.Prefix20.check3

theorem num71 : smallMomentD 71 71 35 38 GBLinnikShortQ1Weights.w2 c70 ≤
    momentCap 71 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 0)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix20.c70
  change _ = smallMomentD 71 71 35 38 GBLinnikShortQ1Weights.w2 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix20.num71

theorem num72 : smallMomentD 71 72 35 38 GBLinnikShortQ1Weights.w2 c70 ≤
    momentCap 72 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 1)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix20.c70
  change _ = smallMomentD 71 72 35 38 GBLinnikShortQ1Weights.w2 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix20.num72

theorem num73 : smallMomentD 71 73 35 38 GBLinnikShortQ1Weights.w2 c70 ≤
    momentCap 73 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 2)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix20.c70
  change _ = smallMomentD 71 73 35 38 GBLinnikShortQ1Weights.w2 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix20.num73

theorem num74 : smallMomentD 71 74 35 38 GBLinnikShortQ1Weights.w2 c70 ≤
    momentCap 74 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 3)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix20.c70
  change _ = smallMomentD 71 74 35 38 GBLinnikShortQ1Weights.w2 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix20.num74

theorem num75 : smallMomentD 71 75 35 38 GBLinnikShortQ1Weights.w2 c70 ≤
    momentCap 75 (2:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w2 4)
    GBLinnikShortQ1Raw.w2 GBLinnikShortQ1Raw.Prefix20.c70
  change _ = smallMomentD 71 75 35 38 GBLinnikShortQ1Weights.w2 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix20.num75
end GBLinnikShortQ1Core.Prefix20
