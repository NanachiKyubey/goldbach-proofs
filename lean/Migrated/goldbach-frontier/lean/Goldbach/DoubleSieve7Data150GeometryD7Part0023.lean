import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0023 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14530, 14581, 14955, 15295, 15652, 16315, 16672], 30⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 4, 8, 9, 6], ![0, 1, 7, 4, 8, 5, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨7, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430773477063354162169590015388679771325563976053830231120783966586700776552998177481227763712000⟩]

theorem w150D7Packet0023_fast : w150D7Packet0023.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0023_checked : w150D7Packet0023.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0023_fast

theorem w150D7Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0023) 431982454579200000000000000000 656928077904000 = true := by decide +kernel

def w150D7Packet0024 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11100, 11151, 11576, 11678, 12086, 12545, 12664], 23⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 8, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3042, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨2, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430772967804360078548068448277257694692032421330576223308114785010190078312921137171736582684672⟩]

theorem w150D7Packet0024_fast : w150D7Packet0024.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0024_checked : w150D7Packet0024.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0024_fast

theorem w150D7Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0024) 431982454579200000000000000000 780102092511000 = true := by decide +kernel

def w150D7Packet0025 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14547, 14598, 15040, 15278, 15397, 16230, 16910], 30⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 9, 1, 2, 4, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0009 w150MassD7Chunk0009_checked ⟨6, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430775514107101172224579200116361025236570011125665733802456064530404648958032797047514464256000⟩]

theorem w150D7Packet0025_fast : w150D7Packet0025.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0025_checked : w150D7Packet0025.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0025_fast

theorem w150D7Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0025) 431982454579200000000000000000 574812068166000 = true := by decide +kernel


end Goldbach.DS7.Finite
