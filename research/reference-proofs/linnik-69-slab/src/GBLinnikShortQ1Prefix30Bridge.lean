import GBLinnikShortQ1Prefix30Data
import GBLinnikShortQ1Prefix30KernelCheck1
import GBLinnikShortQ1Weight3Data
import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1Prefix30KernelCheck2
import GBLinnikShortQ1Prefix30KernelCheck3
import GBLinnikShortQ1Prefix30KernelNum71
import GBLinnikShortQ1Prefix30KernelNum72
import GBLinnikShortQ1Prefix30KernelNum73
import GBLinnikShortQ1Prefix30KernelNum74
import GBLinnikShortQ1Prefix30KernelNum75
namespace GBLinnikShortQ1Core.Prefix30
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 35 38 1 (startRows GBLinnikShortQ1Weights.w3) (rootMass 35)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w3 22) (GBLinnikGuardedKernel.init 1024 26 (2^50)) GBLinnikShortQ1Raw.Prefix30.c25 GBLinnikShortQ1Raw.Prefix30.check1

theorem check2 : (df 35 38 25 (midRows GBLinnikShortQ1Weights.w3) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w3 24) GBLinnikShortQ1Raw.Prefix30.c25 GBLinnikShortQ1Raw.Prefix30.c49 GBLinnikShortQ1Raw.Prefix30.check2

theorem check3 : (df 35 38 49 (preRows 71 GBLinnikShortQ1Weights.w3) (c49)).checked c70 = true :=
  GBLinnikGuardedKernel.checked_forward 512 26 (2^60) 38 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w3 21) GBLinnikShortQ1Raw.Prefix30.c49 GBLinnikShortQ1Raw.Prefix30.c70 GBLinnikShortQ1Raw.Prefix30.check3

theorem num71 : smallMomentD 71 71 35 38 GBLinnikShortQ1Weights.w3 c70 ≤
    momentCap 71 (3:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w3 0)
    GBLinnikShortQ1Raw.w3 GBLinnikShortQ1Raw.Prefix30.c70
  change _ = smallMomentD 71 71 35 38 GBLinnikShortQ1Weights.w3 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix30.num71

theorem num72 : smallMomentD 71 72 35 38 GBLinnikShortQ1Weights.w3 c70 ≤
    momentCap 72 (3:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w3 1)
    GBLinnikShortQ1Raw.w3 GBLinnikShortQ1Raw.Prefix30.c70
  change _ = smallMomentD 71 72 35 38 GBLinnikShortQ1Weights.w3 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix30.num72

theorem num73 : smallMomentD 71 73 35 38 GBLinnikShortQ1Weights.w3 c70 ≤
    momentCap 73 (3:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w3 2)
    GBLinnikShortQ1Raw.w3 GBLinnikShortQ1Raw.Prefix30.c70
  change _ = smallMomentD 71 73 35 38 GBLinnikShortQ1Weights.w3 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix30.num73

theorem num74 : smallMomentD 71 74 35 38 GBLinnikShortQ1Weights.w3 c70 ≤
    momentCap 74 (3:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w3 3)
    GBLinnikShortQ1Raw.w3 GBLinnikShortQ1Raw.Prefix30.c70
  change _ = smallMomentD 71 74 35 38 GBLinnikShortQ1Weights.w3 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix30.num74

theorem num75 : smallMomentD 71 75 35 38 GBLinnikShortQ1Weights.w3 c70 ≤
    momentCap 75 (3:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 26 38 70
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w3 4)
    GBLinnikShortQ1Raw.w3 GBLinnikShortQ1Raw.Prefix30.c70
  change _ = smallMomentD 71 75 35 38 GBLinnikShortQ1Weights.w3 c70 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix30.num75
end GBLinnikShortQ1Core.Prefix30
