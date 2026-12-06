import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part119
import Goldbach.DoubleSieve7Data150MassD6Part120
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0409 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6780, 7412, 8240, 8264, 9488, 10216], 14⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 6], ![0, 1, 4, 6, 8, 9], ![0, 1, 4, 6, 7, 9], ![0, 1, 4, 5, 6, 8], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 4, 6, 7], ![0, 10, 2, 4, 5, 6], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 4, 7], ![0, 10, 11, 12, 3, 4], ![0, 13, 10, 12, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨59148, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 146484⟩⟩, [6, 7, 8], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 191172⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨179136, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨113832, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 148308⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [5, 4, 2, 2, 2, 2, 2, 2, 2, 3], [4, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 3], [6, 6, 7, 8, 8, 8, 9], [10, 7, 8, 8, 8, 9], [7, 8, 8, 8, 9], [11, 11, 11, 9], [12, 13, 9], [13, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446849407924639875233640695979702717015679565824⟩]

theorem w150D6Packet0409_fast : w150D6Packet0409.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0409_checked : w150D6Packet0409.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0409_fast

theorem w150D6Packet0409_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0409) 32651735040000000000000 22129459200 = true := by decide +kernel

def w150D6Packet0410 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6890, 7820, 7840, 7856, 9480, 10514], 14⟩, [⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 4, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 2, 6, 8], ![0, 1, 9, 2, 8, 7], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 4, 7], ![0, 10, 1, 9, 2, 7], ![0, 10, 11, 9, 2, 7]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨196, 0⟩, ⟨98, 0⟩, ⟨149, 0⟩], ⟨263736, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 149⟩, ⟨0, 145⟩, ⟨0, 149⟩], ⟨0, 263736⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 204⟩, ⟨0, 196⟩, ⟨196, 0⟩, ⟨0, 0⟩, ⟨2601, 0⟩], ⟨1665252, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2358⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 149⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 3, 4, 4, 4, 4], [5, 6, 1, 2, 3, 4, 4, 4, 4], [7, 1, 2, 3, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4], [8, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [9, 9, 9, 9], [10, 11, 12], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446849582149211089717026672374048155768962678784⟩]

theorem w150D6Packet0410_fast : w150D6Packet0410.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0410_checked : w150D6Packet0410.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0410_fast

theorem w150D6Packet0410_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0410) 32651735040000000000000 447283200 = true := by decide +kernel


end Goldbach.DS7.Finite
