import GBLinnikDir6ShortF0P0Stage70
namespace GBLinnikDir6ShortCore
open GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace F0P0
theorem num71 : smallD 71 71 35 38 sw0 state70 ≤ 328265909617344033218822307738240767425460218620572269647610455525425152*scale*scale := by
  decide +kernel
theorem fast71 : fastMoment 71 35 38 sw0 ≤ 328265909617344033218822307738240767425460218620572269647610455525425152*scale*scale :=
  (terminal_le (L0:=71) (L:=71) (M:=35) (K:=38) (w:=sw0) (u:=state70)
    (by decide) (by decide) sw0_len shape70 dom70).trans num71
end F0P0
end GBLinnikDir6ShortCore
