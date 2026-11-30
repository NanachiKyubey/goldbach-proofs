import GBLinnikDir6ShortF0P0Stage70
namespace GBLinnikDir6ShortCore
open GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace F0P0
theorem num75 : smallD 71 75 35 38 sw0 state70 ≤ 5616184714100748838254965042059506203466903374495802267737377960430817361297*scale*scale := by
  decide +kernel
theorem fast75 : fastMoment 75 35 38 sw0 ≤ 5616184714100748838254965042059506203466903374495802267737377960430817361297*scale*scale :=
  (terminal_le (L0:=71) (L:=75) (M:=35) (K:=38) (w:=sw0) (u:=state70)
    (by decide) (by decide) sw0_len shape70 dom70).trans num75
end F0P0
end GBLinnikDir6ShortCore
