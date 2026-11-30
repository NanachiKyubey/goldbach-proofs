import GBLinnikDir6ShortF0P0Stage70
namespace GBLinnikDir6ShortCore
open GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace F0P0
theorem num73 : smallD 71 73 35 38 sw0 state70 ≤ 42588250693358321044358494483852057927653204542520325955108171467042351380*scale*scale := by
  decide +kernel
theorem fast73 : fastMoment 73 35 38 sw0 ≤ 42588250693358321044358494483852057927653204542520325955108171467042351380*scale*scale :=
  (terminal_le (L0:=71) (L:=73) (M:=35) (K:=38) (w:=sw0) (u:=state70)
    (by decide) (by decide) sw0_len shape70 dom70).trans num73
end F0P0
end GBLinnikDir6ShortCore
