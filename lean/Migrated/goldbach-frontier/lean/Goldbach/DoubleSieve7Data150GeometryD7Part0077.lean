import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part008
import Goldbach.DoubleSieve7Data150MassD7Part009
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0077 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8109, 8143, 8211, 8636, 8823, 9027, 10251], 17⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0048 w150MassD7Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0049 w150MassD7Chunk0049_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121640217218400824039858521238179442593819135980186401017087869375741952⟩]

theorem w150D7Packet0077_fast : w150D7Packet0077.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0077_checked : w150D7Packet0077.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0077_fast

theorem w150D7Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0077) 431982454579200000000000000000 2737200324600000 = true := by decide +kernel

def w150D7Packet0078 : List (ChamberPacket 6) := [
  ⟨⟨⟨![4679, 4713, 4781, 5104, 5257, 5461, 6005], 10⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0049 w150MassD7Chunk0049_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133209296916337418205358224367440226879219118299266172762651231052073854185727117517389824⟩,
  ⟨⟨⟨![6166, 6251, 6319, 6557, 6693, 6897, 7917], 13⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0050 w150MassD7Chunk0050_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217189008712085229599309898101397950611518328258804829844665640771847408681280260276224⟩]

theorem w150D7Packet0078_fast : w150D7Packet0078.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0078_checked : w150D7Packet0078.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0078_fast

theorem w150D7Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0078) 431982454579200000000000000000 7116720843960000 = true := by decide +kernel

def w150D7Packet0079 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6673, 6724, 6843, 7047, 7183, 7387, 8543], 14⟩, [⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0050 w150MassD7Chunk0050_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196597262445484628056590551830533123558434591263514151893287621476312485513287172096⟩,
  ⟨⟨⟨![8701, 8752, 8803, 9007, 9143, 9347, 11047], 18⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0051 w150MassD7Chunk0051_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905219887669236424389920299523287659298750631684903462817878288109724151840768⟩]

theorem w150D7Packet0079_fast : w150D7Packet0079.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0079_checked : w150D7Packet0079.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0079_fast

theorem w150D7Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0079) 431982454579200000000000000000 3941568467424000 = true := by decide +kernel


end Goldbach.DS7.Finite
