import GBLinnikDir6ShortWeights
import GBLinnikDir6ShortPureLink
import GBLinnikDir6ShortPureF3P1Num78
import GBLinnikDir6ShortPureF3P1Num79
import GBLinnikDir6ShortPureF3P1Num80
import GBLinnikDir6ShortPureF3P1Num81
import GBLinnikDir6ShortPureF3P1Num82
import GBLinnikDir6ShortPureF3P1Num83
import GBLinnikDir6ShortPureF3P1Num84
import GBLinnikDir6ShortPureF3P1Num85
namespace GBLinnikDir6ShortCore.F3P1Pure
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6.ShortPure.F3P1
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem sh9 : Fast.shaped 4096 (40-12+1) (into p9) :=
  pure_shaped (M:=40) lengths9.1 lengths9.2.1 lengths9.2.2
private theorem pd9 : (ps 40 37 6 sw3).dom (into p9) :=
  ps_pure_start (M:=40) (K:=37) (n:=6) (w:=sw3) (u:=p9) sw3_len ck9
private theorem sh17 : Fast.shaped 4096 (40-12+1) (into p17) :=
  pure_shaped (M:=40) lengths17.1 lengths17.2.1 lengths17.2.2
private theorem pd17 : (ps 40 37 14 sw3).dom (into p17) :=
  ps_pure_push (M:=40) (K:=37) (n:=6) (m:=8) (w:=sw3)
    (u:=p9) (v:=p17) sw3_len sh9 pd9 ck17
private theorem sh25 : Fast.shaped 4096 (40-12+1) (into p25) :=
  pure_shaped (M:=40) lengths25.1 lengths25.2.1 lengths25.2.2
private theorem pd25 : (ps 40 37 22 sw3).dom (into p25) :=
  ps_pure_push (M:=40) (K:=37) (n:=14) (m:=8) (w:=sw3)
    (u:=p17) (v:=p25) sw3_len sh17 pd17 ck25
private theorem sh33 : Fast.shaped 4096 (40-12+1) (into p33) :=
  pure_shaped (M:=40) lengths33.1 lengths33.2.1 lengths33.2.2
private theorem pd33 : (ps 40 37 30 sw3).dom (into p33) :=
  ps_pure_push (M:=40) (K:=37) (n:=22) (m:=8) (w:=sw3)
    (u:=p25) (v:=p33) sw3_len sh25 pd25 ck33
private theorem sh41 : Fast.shaped 4096 (40-12+1) (into p41) :=
  pure_shaped (M:=40) lengths41.1 lengths41.2.1 lengths41.2.2
private theorem pd41 : (ps 40 37 38 sw3).dom (into p41) :=
  ps_pure_push (M:=40) (K:=37) (n:=30) (m:=8) (w:=sw3)
    (u:=p33) (v:=p41) sw3_len sh33 pd33 ck41
private theorem sh49 : Fast.shaped 4096 (40-12+1) (into p49) :=
  pure_shaped (M:=40) lengths49.1 lengths49.2.1 lengths49.2.2
private theorem pd49 : (ps 40 37 46 sw3).dom (into p49) :=
  ps_pure_push (M:=40) (K:=37) (n:=38) (m:=8) (w:=sw3)
    (u:=p41) (v:=p49) sw3_len sh41 pd41 ck49
private theorem sh57 : Fast.shaped 4096 (40-12+1) (into p57) :=
  pure_shaped (M:=40) lengths57.1 lengths57.2.1 lengths57.2.2
private theorem pd57 : (ps 40 37 54 sw3).dom (into p57) :=
  ps_pure_push (M:=40) (K:=37) (n:=46) (m:=8) (w:=sw3)
    (u:=p49) (v:=p57) sw3_len sh49 pd49 ck57
private theorem sh65 : Fast.shaped 4096 (40-12+1) (into p65) :=
  pure_shaped (M:=40) lengths65.1 lengths65.2.1 lengths65.2.2
private theorem pd65 : (ps 40 37 62 sw3).dom (into p65) :=
  ps_pure_push (M:=40) (K:=37) (n:=54) (m:=8) (w:=sw3)
    (u:=p57) (v:=p65) sw3_len sh57 pd57 ck65
private theorem sh75 : Fast.shaped 4096 (40-12+1) (into p75) :=
  pure_shaped (M:=40) lengths75.1 lengths75.2.1 lengths75.2.2
private theorem pd75 : (ps 40 37 72 sw3).dom (into p75) :=
  ps_pure_push (M:=40) (K:=37) (n:=62) (m:=10) (w:=sw3)
    (u:=p65) (v:=p75) sw3_len sh65 pd65 ck75
private theorem sh79 : Fast.shaped 4096 (40-12+1) (into p79) :=
  pure_shaped (M:=40) lengths79.1 lengths79.2.1 lengths79.2.2
private theorem pd79 : (ps 40 37 76 sw3).dom (into p79) :=
  ps_pure_push (M:=40) (K:=37) (n:=72) (m:=4) (w:=sw3)
    (u:=p75) (v:=p79) sw3_len sh75 pd75 ck79
private theorem sh83 : Fast.shaped 4096 (40-12+1) (into p83) :=
  pure_shaped (M:=40) lengths83.1 lengths83.2.1 lengths83.2.2
private theorem pd83 : (ps 40 37 80 sw3).dom (into p83) :=
  ps_pure_push (M:=40) (K:=37) (n:=76) (m:=4) (w:=sw3)
    (u:=p79) (v:=p83) sw3_len sh79 pd79 ck83
theorem fast78 : fastMoment 78 40 37 sw3 ≤ 104239818322246063150377383523466414857562644*scale*scale := by
  refine (terminal_le (L0:=76) (L:=78) (M:=40) (K:=37) (w:=sw3) (u:=into p75)
    (by decide) (by decide) sw3_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=78) (M:=40) (K:=37) (w:=sw3) (u:=p75) sw3_len sh75]
  exact val78
theorem fast79 : fastMoment 79 40 37 sw3 ≤ 401633657904560725129415427291529783379924292*scale*scale := by
  refine (terminal_le (L0:=76) (L:=79) (M:=40) (K:=37) (w:=sw3) (u:=into p75)
    (by decide) (by decide) sw3_len sh75 pd75).trans ?_
  rw [←pure_small (L0:=76) (L:=79) (M:=40) (K:=37) (w:=sw3) (u:=p75) sw3_len sh75]
  exact val79
theorem fast80 : fastMoment 80 40 37 sw3 ≤ 1546820183469802979909302285148239243279208101*scale*scale := by
  refine (terminal_le (L0:=80) (L:=80) (M:=40) (K:=37) (w:=sw3) (u:=into p79)
    (by decide) (by decide) sw3_len sh79 pd79).trans ?_
  rw [←pure_small (L0:=80) (L:=80) (M:=40) (K:=37) (w:=sw3) (u:=p79) sw3_len sh79]
  exact val80
theorem fast81 : fastMoment 81 40 37 sw3 ≤ 5955294328050748879361882646253711141922542919*scale*scale := by
  refine (terminal_le (L0:=80) (L:=81) (M:=40) (K:=37) (w:=sw3) (u:=into p79)
    (by decide) (by decide) sw3_len sh79 pd79).trans ?_
  rw [←pure_small (L0:=80) (L:=81) (M:=40) (K:=37) (w:=sw3) (u:=p79) sw3_len sh79]
  exact val81
theorem fast82 : fastMoment 82 40 37 sw3 ≤ 22923532960785342618875491082100893924297397884*scale*scale := by
  refine (terminal_le (L0:=80) (L:=82) (M:=40) (K:=37) (w:=sw3) (u:=into p79)
    (by decide) (by decide) sw3_len sh79 pd79).trans ?_
  rw [←pure_small (L0:=80) (L:=82) (M:=40) (K:=37) (w:=sw3) (u:=p79) sw3_len sh79]
  exact val82
theorem fast83 : fastMoment 83 40 37 sw3 ≤ 88230146610789627766829555402433236558717581732*scale*scale := by
  refine (terminal_le (L0:=80) (L:=83) (M:=40) (K:=37) (w:=sw3) (u:=into p79)
    (by decide) (by decide) sw3_len sh79 pd79).trans ?_
  rw [←pure_small (L0:=80) (L:=83) (M:=40) (K:=37) (w:=sw3) (u:=p79) sw3_len sh79]
  exact val83
theorem fast84 : fastMoment 84 40 37 sw3 ≤ 339580195496629834184409286402287059090073653248*scale*scale := by
  refine (terminal_le (L0:=84) (L:=84) (M:=40) (K:=37) (w:=sw3) (u:=into p83)
    (by decide) (by decide) sw3_len sh83 pd83).trans ?_
  rw [←pure_small (L0:=84) (L:=84) (M:=40) (K:=37) (w:=sw3) (u:=p83) sw3_len sh83]
  exact val84
theorem fast85 : fastMoment 85 40 37 sw3 ≤ 1306953768419467841512757941051919395052293926194*scale*scale := by
  refine (terminal_le (L0:=84) (L:=85) (M:=40) (K:=37) (w:=sw3) (u:=into p83)
    (by decide) (by decide) sw3_len sh83 pd83).trans ?_
  rw [←pure_small (L0:=84) (L:=85) (M:=40) (K:=37) (w:=sw3) (u:=p83) sw3_len sh83]
  exact val85
end GBLinnikDir6ShortCore.F3P1Pure
