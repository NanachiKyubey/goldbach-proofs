import GBLinnikDir6ShortF0P0Stage70
namespace GBLinnikDir6ShortCore
open GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace F0P0
theorem num72 : smallD 71 72 35 38 sw0 state70 ≤ 3709746942218143478804515705564959004813149613961881191378230139441643520*scale*scale := by
  decide +kernel
theorem fast72 : fastMoment 72 35 38 sw0 ≤ 3709746942218143478804515705564959004813149613961881191378230139441643520*scale*scale :=
  (terminal_le (L0:=71) (L:=72) (M:=35) (K:=38) (w:=sw0) (u:=state70)
    (by decide) (by decide) sw0_len shape70 dom70).trans num72
end F0P0
end GBLinnikDir6ShortCore
