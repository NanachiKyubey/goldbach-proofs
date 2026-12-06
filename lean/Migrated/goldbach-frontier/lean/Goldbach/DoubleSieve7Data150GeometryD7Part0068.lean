import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0068 : List (ChamberPacket 6) := [
  ⟨⟨⟨![13533, 13567, 13635, 14264, 14349, 14961, 16491], 28⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 5, 6], ![0, 7, 8, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0039 w150MassD7Chunk0039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0040 w150MassD7Chunk0040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0040 w150MassD7Chunk0040_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121640217218401020199287752071953312462238611219761904215695508876820480⟩]

theorem w150D7Packet0068_fast : w150D7Packet0068.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0068_checked : w150D7Packet0068.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0068_fast

theorem w150D7Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0068) 431982454579200000000000000000 1532832181776000 = true := by decide +kernel

def w150D7Packet0069 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7619, 7653, 7721, 8248, 8299, 8707, 9353], 16⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0041 w150MassD7Chunk0041_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133209296916337418205358224367440423038648349133040042631070706291649357384334757018468352⟩,
  ⟨⟨⟨![8194, 8279, 8347, 8585, 8619, 9027, 10149], 17⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0041 w150MassD7Chunk0041_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217189008712085229599309898101594110040749162032674698264140880347350607288919761354752⟩]

theorem w150D7Packet0069_fast : w150D7Packet0069.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0069_checked : w150D7Packet0069.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0069_fast

theorem w150D7Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0069) 431982454579200000000000000000 2408736285648000 = true := by decide +kernel


end Goldbach.DS7.Finite
