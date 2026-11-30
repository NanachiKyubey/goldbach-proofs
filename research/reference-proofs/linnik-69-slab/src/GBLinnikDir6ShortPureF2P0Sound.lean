import GBLinnikDir6ShortWeights
import GBLinnikDir6ShortPureLink
import GBLinnikDir6ShortPureF2P0Num71
import GBLinnikDir6ShortPureF2P0Num72
import GBLinnikDir6ShortPureF2P0Num73
import GBLinnikDir6ShortPureF2P0Num74
import GBLinnikDir6ShortPureF2P0Num75
namespace GBLinnikDir6ShortCore.F2P0Pure
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6.ShortPure.F2P0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem sh9 : Fast.shaped 4096 (35-12+1) (into p9) :=
  pure_shaped (M:=35) lengths9.1 lengths9.2.1 lengths9.2.2
private theorem pd9 : (ps 35 38 6 sw2).dom (into p9) :=
  ps_pure_start (M:=35) (K:=38) (n:=6) (w:=sw2) (u:=p9) sw2_len ck9
private theorem sh17 : Fast.shaped 4096 (35-12+1) (into p17) :=
  pure_shaped (M:=35) lengths17.1 lengths17.2.1 lengths17.2.2
private theorem pd17 : (ps 35 38 14 sw2).dom (into p17) :=
  ps_pure_push (M:=35) (K:=38) (n:=6) (m:=8) (w:=sw2)
    (u:=p9) (v:=p17) sw2_len sh9 pd9 ck17
private theorem sh25 : Fast.shaped 4096 (35-12+1) (into p25) :=
  pure_shaped (M:=35) lengths25.1 lengths25.2.1 lengths25.2.2
private theorem pd25 : (ps 35 38 22 sw2).dom (into p25) :=
  ps_pure_push (M:=35) (K:=38) (n:=14) (m:=8) (w:=sw2)
    (u:=p17) (v:=p25) sw2_len sh17 pd17 ck25
private theorem sh33 : Fast.shaped 4096 (35-12+1) (into p33) :=
  pure_shaped (M:=35) lengths33.1 lengths33.2.1 lengths33.2.2
private theorem pd33 : (ps 35 38 30 sw2).dom (into p33) :=
  ps_pure_push (M:=35) (K:=38) (n:=22) (m:=8) (w:=sw2)
    (u:=p25) (v:=p33) sw2_len sh25 pd25 ck33
private theorem sh41 : Fast.shaped 4096 (35-12+1) (into p41) :=
  pure_shaped (M:=35) lengths41.1 lengths41.2.1 lengths41.2.2
private theorem pd41 : (ps 35 38 38 sw2).dom (into p41) :=
  ps_pure_push (M:=35) (K:=38) (n:=30) (m:=8) (w:=sw2)
    (u:=p33) (v:=p41) sw2_len sh33 pd33 ck41
private theorem sh49 : Fast.shaped 4096 (35-12+1) (into p49) :=
  pure_shaped (M:=35) lengths49.1 lengths49.2.1 lengths49.2.2
private theorem pd49 : (ps 35 38 46 sw2).dom (into p49) :=
  ps_pure_push (M:=35) (K:=38) (n:=38) (m:=8) (w:=sw2)
    (u:=p41) (v:=p49) sw2_len sh41 pd41 ck49
private theorem sh57 : Fast.shaped 4096 (35-12+1) (into p57) :=
  pure_shaped (M:=35) lengths57.1 lengths57.2.1 lengths57.2.2
private theorem pd57 : (ps 35 38 54 sw2).dom (into p57) :=
  ps_pure_push (M:=35) (K:=38) (n:=46) (m:=8) (w:=sw2)
    (u:=p49) (v:=p57) sw2_len sh49 pd49 ck57
private theorem sh65 : Fast.shaped 4096 (35-12+1) (into p65) :=
  pure_shaped (M:=35) lengths65.1 lengths65.2.1 lengths65.2.2
private theorem pd65 : (ps 35 38 62 sw2).dom (into p65) :=
  ps_pure_push (M:=35) (K:=38) (n:=54) (m:=8) (w:=sw2)
    (u:=p57) (v:=p65) sw2_len sh57 pd57 ck65
private theorem sh70 : Fast.shaped 4096 (35-12+1) (into p70) :=
  pure_shaped (M:=35) lengths70.1 lengths70.2.1 lengths70.2.2
private theorem pd70 : (ps 35 38 67 sw2).dom (into p70) :=
  ps_pure_push (M:=35) (K:=38) (n:=62) (m:=5) (w:=sw2)
    (u:=p65) (v:=p70) sw2_len sh65 pd65 ck70
theorem fast71 : fastMoment 71 35 38 sw2 ≤ 193545002677561814698399674591216916335667334631915520*scale*scale := by
  refine (terminal_le (L0:=71) (L:=71) (M:=35) (K:=38) (w:=sw2) (u:=into p70)
    (by decide) (by decide) sw2_len sh70 pd70).trans ?_
  rw [←pure_small (L0:=71) (L:=71) (M:=35) (K:=38) (w:=sw2) (u:=p70) sw2_len sh70]
  exact val71
theorem fast72 : fastMoment 72 35 38 sw2 ≤ 1169627628187303727093645012549979516050985888643512690*scale*scale := by
  refine (terminal_le (L0:=71) (L:=72) (M:=35) (K:=38) (w:=sw2) (u:=into p70)
    (by decide) (by decide) sw2_len sh70 pd70).trans ?_
  rw [←pure_small (L0:=71) (L:=72) (M:=35) (K:=38) (w:=sw2) (u:=p70) sw2_len sh70]
  exact val72
theorem fast73 : fastMoment 73 35 38 sw2 ≤ 7150088020727699213636864836283142981850944639183824440*scale*scale := by
  refine (terminal_le (L0:=71) (L:=73) (M:=35) (K:=38) (w:=sw2) (u:=into p70)
    (by decide) (by decide) sw2_len sh70 pd70).trans ?_
  rw [←pure_small (L0:=71) (L:=73) (M:=35) (K:=38) (w:=sw2) (u:=p70) sw2_len sh70]
  exact val73
theorem fast74 : fastMoment 74 35 38 sw2 ≤ 43780336199572430719924186692738689087961459803107772669*scale*scale := by
  refine (terminal_le (L0:=71) (L:=74) (M:=35) (K:=38) (w:=sw2) (u:=into p70)
    (by decide) (by decide) sw2_len sh70 pd70).trans ?_
  rw [←pure_small (L0:=71) (L:=74) (M:=35) (K:=38) (w:=sw2) (u:=p70) sw2_len sh70]
  exact val74
theorem fast75 : fastMoment 75 35 38 sw2 ≤ 267898330941724456655096737612074005985098293839485343143*scale*scale := by
  refine (terminal_le (L0:=71) (L:=75) (M:=35) (K:=38) (w:=sw2) (u:=into p70)
    (by decide) (by decide) sw2_len sh70 pd70).trans ?_
  rw [←pure_small (L0:=71) (L:=75) (M:=35) (K:=38) (w:=sw2) (u:=p70) sw2_len sh70]
  exact val75
end GBLinnikDir6ShortCore.F2P0Pure
