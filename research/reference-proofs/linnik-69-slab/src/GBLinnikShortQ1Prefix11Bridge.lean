import GBLinnikShortQ1Prefix11Data
import GBLinnikShortQ1Prefix11KernelCheck1
import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1Prefix11KernelCheck2
import GBLinnikShortQ1Prefix11KernelCheck3
import GBLinnikShortQ1Prefix11KernelNum76
import GBLinnikShortQ1Prefix11KernelNum77
import GBLinnikShortQ1Prefix11KernelNum78
import GBLinnikShortQ1Prefix11KernelNum79
import GBLinnikShortQ1Prefix11KernelNum80
import GBLinnikShortQ1Prefix11KernelNum81
import GBLinnikShortQ1Prefix11KernelNum82
import GBLinnikShortQ1Prefix11KernelNum83
import GBLinnikShortQ1Prefix11KernelNum84
import GBLinnikShortQ1Prefix11KernelNum85
namespace GBLinnikShortQ1Core.Prefix11
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 40 37 1 (startRows w1) (rootMass 40)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w1 22) (GBLinnikGuardedKernel.init 1024 31 (2^50)) GBLinnikShortQ1Raw.Prefix11.c25 GBLinnikShortQ1Raw.Prefix11.check1

theorem check2 : (df 40 37 25 (midRows w1) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w1 24) GBLinnikShortQ1Raw.Prefix11.c25 GBLinnikShortQ1Raw.Prefix11.c49 GBLinnikShortQ1Raw.Prefix11.check2

theorem check3 : (df 40 37 49 (preRows 76 w1) (c49)).checked c75 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w1 26) GBLinnikShortQ1Raw.Prefix11.c49 GBLinnikShortQ1Raw.Prefix11.c75 GBLinnikShortQ1Raw.Prefix11.check3

theorem num76 : smallMomentD 76 76 40 37 w1 c75 ≤
    momentCap 76 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 0)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 76 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num76

theorem num77 : smallMomentD 76 77 40 37 w1 c75 ≤
    momentCap 77 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 1)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 77 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num77

theorem num78 : smallMomentD 76 78 40 37 w1 c75 ≤
    momentCap 78 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 2)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 78 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num78

theorem num79 : smallMomentD 76 79 40 37 w1 c75 ≤
    momentCap 79 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 3)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 79 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num79

theorem num80 : smallMomentD 76 80 40 37 w1 c75 ≤
    momentCap 80 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 4)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 80 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num80

theorem num81 : smallMomentD 76 81 40 37 w1 c75 ≤
    momentCap 81 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 5)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 81 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num81

theorem num82 : smallMomentD 76 82 40 37 w1 c75 ≤
    momentCap 82 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 6)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 82 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num82

theorem num83 : smallMomentD 76 83 40 37 w1 c75 ≤
    momentCap 83 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 7)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 83 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num83

theorem num84 : smallMomentD 76 84 40 37 w1 c75 ≤
    momentCap 84 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 8)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 84 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num84

theorem num85 : smallMomentD 76 85 40 37 w1 c75 ≤
    momentCap 85 (1:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w1 9)
    GBLinnikShortQ1Raw.w1 GBLinnikShortQ1Raw.Prefix11.c75
  change _ = smallMomentD 76 85 40 37 w1 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix11.num85
end GBLinnikShortQ1Core.Prefix11
