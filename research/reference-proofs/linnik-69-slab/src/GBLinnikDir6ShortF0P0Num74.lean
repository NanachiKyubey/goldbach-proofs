import GBLinnikDir6ShortF0P0Stage70
namespace GBLinnikDir6ShortCore
open GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace F0P0
theorem num74 : smallD 71 74 35 38 sw0 state70 ≤ 489312822850381504603318477506684003274673800634536603928567411406518700182*scale*scale := by
  decide +kernel
theorem fast74 : fastMoment 74 35 38 sw0 ≤ 489312822850381504603318477506684003274673800634536603928567411406518700182*scale*scale :=
  (terminal_le (L0:=71) (L:=74) (M:=35) (K:=38) (w:=sw0) (u:=state70)
    (by decide) (by decide) sw0_len shape70 dom70).trans num74
end F0P0
end GBLinnikDir6ShortCore
