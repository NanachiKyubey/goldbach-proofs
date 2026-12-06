import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0062 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14343, 14547, 14785, 15040, 15601, 16281, 17403], 30⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 8, 1, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0033 w150MassD7Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0034 w150MassD7Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0034 w150MassD7Chunk0034_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124762572572939948204998746973482540378082714142874504740709308319087908537340118419111936⟩]

theorem w150D7Packet0062_fast : w150D7Packet0062.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0062_checked : w150D7Packet0062.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0062_fast

theorem w150D7Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0062) 431982454579200000000000000000 1445241771388800 = true := by decide +kernel

def w150D7Packet0063 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11825, 12029, 12267, 12624, 13151, 13627, 14477], 25⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0035 w150MassD7Chunk0035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0035 w150MassD7Chunk0035_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124754801897371045288716754122521943217443311203961234909541403390975361705979366560759808⟩]

theorem w150D7Packet0063_fast : w150D7Packet0063.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0063_checked : w150D7Packet0063.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0063_fast

theorem w150D7Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0063) 431982454579200000000000000000 2233555464873600 = true := by decide +kernel

def w150D7Packet0064 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7922, 8126, 8415, 8517, 9044, 9316, 9860], 17⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0036 w150MassD7Chunk0036_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742554615495807813749523721605332045888411662720057196148565727964892692735284665669875379732480⟩,
  ⟨⟨⟨![7990, 8228, 8279, 8381, 9146, 9384, 9792], 17⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0036 w150MassD7Chunk0036_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742422208157346072153916272635585442836129122076616904681495378971657730697249711026569352314880⟩]

theorem w150D7Packet0064_fast : w150D7Packet0064.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0064_checked : w150D7Packet0064.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0064_fast

theorem w150D7Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0064) 431982454579200000000000000000 3810182851843200 = true := by decide +kernel


end Goldbach.DS7.Finite
