import GBLinnikShortQ1Prefix10Data
import GBLinnikShortQ1Prefix10KernelCheck1
import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1Prefix10KernelCheck2
import GBLinnikShortQ1Prefix10KernelCheck3
import GBLinnikShortQ1Prefix10KernelNum71
import GBLinnikShortQ1Prefix10KernelNum72
import GBLinnikShortQ1Prefix10KernelNum73
import GBLinnikShortQ1Prefix10KernelNum74
import GBLinnikShortQ1Prefix10KernelNum75
namespace GBLinnikShortQ1Core.Prefix10
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 35 38 1 (startRows w1) (rootMass 35)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w1 22) (GBLinnikGuardedKernel.init 1024 26 (2^50)) GBLinnikShortQ1Raw.Prefix10.c25 GBLinnikShortQ1Raw.Prefix10.check1

theorem check2 : (df 35 38 25 (midRows w1) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w1 24) GBLinnikShortQ1Raw.Prefix10.c25 GBLinnikShortQ1Raw.Prefix10.c49 GBLinnikShortQ1Raw.Prefix10.check2

theorem check3 : (df 35 38 49 (preRows 71 w1) (c49)).checked c70 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w1 21) GBLinnikShortQ1Raw.Prefix10.c49 GBLinnikShortQ1Raw.Prefix10.c70 GBLinnikShortQ1Raw.Prefix10.check3

theorem num71 : smallMomentD 71 71 35 38 w1 c70 ≤
    momentCap 71 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 0)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix10.c70
  change _ = smallMomentD 71 71 35 38 w1 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix10.num71

theorem num72 : smallMomentD 71 72 35 38 w1 c70 ≤
    momentCap 72 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 1)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix10.c70
  change _ = smallMomentD 71 72 35 38 w1 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix10.num72

theorem num73 : smallMomentD 71 73 35 38 w1 c70 ≤
    momentCap 73 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 2)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix10.c70
  change _ = smallMomentD 71 73 35 38 w1 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix10.num73

theorem num74 : smallMomentD 71 74 35 38 w1 c70 ≤
    momentCap 74 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 3)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix10.c70
  change _ = smallMomentD 71 74 35 38 w1 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix10.num74

theorem num75 : smallMomentD 71 75 35 38 w1 c70 ≤
    momentCap 75 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 4)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix10.c70
  change _ = smallMomentD 71 75 35 38 w1 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix10.num75
end GBLinnikShortQ1Core.Prefix10
