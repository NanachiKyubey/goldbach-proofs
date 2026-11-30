import GBLinnikDir6ShortWeights
import GBLinnikDir6ShortPureLink
import GBLinnikDir6ShortPureF1P1Num76
import GBLinnikDir6ShortPureF1P1Num77
import GBLinnikDir6ShortPureF1P1Num78
import GBLinnikDir6ShortPureF1P1Num79
namespace GBLinnikDir6ShortCore.F1P1Pure
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6.ShortPure.F1P1
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem sh9 : Fast.shaped 4096 (40-12+1) (into p9) :=
  pure_shaped (M:=40) lengths9.1 lengths9.2.1 lengths9.2.2
private theorem pd9 : (ps 40 37 6 sw1).dom (into p9) :=
  ps_pure_start (M:=40) (K:=37) (n:=6) (w:=sw1) (u:=p9) sw1_len ck9
private theorem sh17 : Fast.shaped 4096 (40-12+1) (into p17) :=
  pure_shaped (M:=40) lengths17.1 lengths17.2.1 lengths17.2.2
private theorem pd17 : (ps 40 37 14 sw1).dom (into p17) :=
  ps_pure_push (M:=40) (K:=37) (n:=6) (m:=8) (w:=sw1)
    (u:=p9) (v:=p17) sw1_len sh9 pd9 ck17
private theorem sh25 : Fast.shaped 4096 (40-12+1) (into p25) :=
  pure_shaped (M:=40) lengths25.1 lengths25.2.1 lengths25.2.2
private theorem pd25 : (ps 40 37 22 sw1).dom (into p25) :=
  ps_pure_push (M:=40) (K:=37) (n:=14) (m:=8) (w:=sw1)
    (u:=p17) (v:=p25) sw1_len sh17 pd17 ck25
private theorem sh33 : Fast.shaped 4096 (40-12+1) (into p33) :=
  pure_shaped (M:=40) lengths33.1 lengths33.2.1 lengths33.2.2
private theorem pd33 : (ps 40 37 30 sw1).dom (into p33) :=
  ps_pure_push (M:=40) (K:=37) (n:=22) (m:=8) (w:=sw1)
    (u:=p25) (v:=p33) sw1_len sh25 pd25 ck33
private theorem sh41 : Fast.shaped 4096 (40-12+1) (into p41) :=
  pure_shaped (M:=40) lengths41.1 lengths41.2.1 lengths41.2.2
private theorem pd41 : (ps 40 37 38 sw1).dom (into p41) :=
  ps_pure_push (M:=40) (K:=37) (n:=30) (m:=8) (w:=sw1)
    (u:=p33) (v:=p41) sw1_len sh33 pd33 ck41
private theorem sh49 : Fast.shaped 4096 (40-12+1) (into p49) :=
  pure_shaped (M:=40) lengths49.1 lengths49.2.1 lengths49.2.2
private theorem pd49 : (ps 40 37 46 sw1).dom (into p49) :=
  ps_pure_push (M:=40) (K:=37) (n:=38) (m:=8) (w:=sw1)
    (u:=p41) (v:=p49) sw1_len sh41 pd41 ck49
private theorem sh57 : Fast.shaped 4096 (40-12+1) (into p57) :=
  pure_shaped (M:=40) lengths57.1 lengths57.2.1 lengths57.2.2
private theorem pd57 : (ps 40 37 54 sw1).dom (into p57) :=
  ps_pure_push (M:=40) (K:=37) (n:=46) (m:=8) (w:=sw1)
    (u:=p49) (v:=p57) sw1_len sh49 pd49 ck57
private theorem sh65 : Fast.shaped 4096 (40-12+1) (into p65) :=
  pure_shaped (M:=40) lengths65.1 lengths65.2.1 lengths65.2.2
private theorem pd65 : (ps 40 37 62 sw1).dom (into p65) :=
  ps_pure_push (M:=40) (K:=37) (n:=54) (m:=8) (w:=sw1)
    (u:=p57) (v:=p65) sw1_len sh57 pd57 ck65
private theorem sh75 : Fast.shaped 4096 (40-12+1) (into p75) :=
  pure_shaped (M:=40) lengths75.1 lengths75.2.1 lengths75.2.2
private theorem pd75 : (ps 40 37 72 sw1).dom (into p75) :=
  ps_pure_push (M:=40) (K:=37) (n:=62) (m:=10) (w:=sw1)
    (u:=p65) (v:=p75) sw1_len sh65 pd65 ck75
theorem fast76 : fastMoment 76 40 37 sw1 ≤ 16489526273581975680778881211089412648310773911170322887685463925383785319544008409607551389492786554696058941453212396825269219356573696*scale*scale := by
  refine (terminal_le (L0:=76) (L:=76) (M:=40) (K:=37) (w:=sw1) (u:=into p75)
    (by decide) (by decide) sw1_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=76) (M:=40) (K:=37) (w:=sw1) (u:=p75) sw1_len sh75]
  exact val76
theorem fast77 : fastMoment 77 40 37 sw1 ≤ 1228774868767116528569524725394478979469779169232266687636583004084685143972361570454712109959933255155894267413002896124658075187351126016*scale*scale := by
  refine (terminal_le (L0:=76) (L:=77) (M:=40) (K:=37) (w:=sw1) (u:=into p75)
    (by decide) (by decide) sw1_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=77) (M:=40) (K:=37) (w:=sw1) (u:=p75) sw1_len sh75]
  exact val77
theorem fast78 : fastMoment 78 40 37 sw1 ≤ 91781001843668994112843595069001046171417496884422845097685916053600207744612333050482666824580587891112236407570396321917775748368242311168*scale*scale := by
  refine (terminal_le (L0:=76) (L:=78) (M:=40) (K:=37) (w:=sw1) (u:=into p75)
    (by decide) (by decide) sw1_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=78) (M:=40) (K:=37) (w:=sw1) (u:=p75) sw1_len sh75]
  exact val78
theorem fast79 : fastMoment 79 40 37 sw1 ≤ 6855176400934669736982869625383901952609425819030787953533307645750323136497386149177571159684743026773870969448601607441617253359423519195136*scale*scale := by
  refine (terminal_le (L0:=76) (L:=79) (M:=40) (K:=37) (w:=sw1) (u:=into p75)
    (by decide) (by decide) sw1_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=79) (M:=40) (K:=37) (w:=sw1) (u:=p75) sw1_len sh75]
  exact val79
end GBLinnikDir6ShortCore.F1P1Pure
