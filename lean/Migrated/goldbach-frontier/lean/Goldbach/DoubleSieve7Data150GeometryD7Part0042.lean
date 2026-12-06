import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0042 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8429, 8633, 8973, 9075, 9653, 9721, 10316], 18⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742554615495807813749523721605332045888411662720057196148576361788858972062267896126357622489088⟩,
  ⟨⟨⟨![10018, 10256, 10307, 10409, 11378, 11412, 11820], 21⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨2, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742422208157346072153916272635585442836129122076616904681506012795624010024232941483051595071488⟩]

theorem w150D7Packet0042_fast : w150D7Packet0042.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0042_checked : w150D7Packet0042.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0042_fast

theorem w150D7Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0042) 431982454579200000000000000000 624081674008800 = true := by decide +kernel

def w150D7Packet0043 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11522, 11760, 11828, 12151, 12440, 12848, 13851], 24⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 5, 6], ![0, 7, 8, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨5, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719744355496534479484861298327116498483970400662896296230193245969578086417271321788416⟩]

theorem w150D7Packet0043_fast : w150D7Packet0043.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0043_checked : w150D7Packet0043.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0043_fast

theorem w150D7Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0043) 431982454579200000000000000000 591235270113600 = true := by decide +kernel


end Goldbach.DS7.Finite
