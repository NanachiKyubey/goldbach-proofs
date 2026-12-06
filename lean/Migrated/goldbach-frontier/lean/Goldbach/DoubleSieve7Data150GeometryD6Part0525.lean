import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part153
import Goldbach.DoubleSieve7Data150MassD6Part154
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0525 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2752, 2760, 3928, 3968, 4064, 4128], 6⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0917 w150MassD6Chunk0917_checked ⟨11, by decide⟩],
    161390602950985728260058146049066237407203956890372682141966411160593855781241143198242225951622747963457987255319134208⟩,
  ⟨⟨⟨![4576, 5138, 6102, 6616, 6776, 6792], 10⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 3, 6, 8], ![0, 9, 1, 7, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 155880⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨98, 0⟩], ⟨123540, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 176400⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨4, by decide⟩],
    161390602950985728260058146049066237407203956890372466462393073955475495522072570888993941736154516852453273518557102080⟩]

theorem w150D6Packet0525_fast : w150D6Packet0525.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0525_checked : w150D6Packet0525.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0525_fast

theorem w150D6Packet0525_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0525) 32651735040000000000000 903168000 = true := by decide +kernel

def w150D6Packet0526 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6416, 7158, 8514, 9272, 9480, 9560], 14⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 7, 8], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 1, 3, 5], ![0, 11, 9, 10, 1, 3], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 12, 2, 7], ![0, 9, 12, 2, 6, 7], ![0, 9, 12, 13, 2, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨20520, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 120996⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 144252⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨87336, 0⟩⟩, [4, 5], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7, 8, 9], [13, 14]⟩,
      ⟨⟨![⟨96, 0⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨20520, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33660, 0⟩⟩, [10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨0, 23256⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 12, 12], [13, 11, 11, 11, 12, 12], [11, 11, 11, 12, 12], [10, 14, 15, 15], [14, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0918 w150MassD6Chunk0918_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨8, by decide⟩],
    161390602950985728260058146049066237407203956890372466462393073955475498445075845550799778143485496658791644696831590400⟩]

theorem w150D6Packet0526_fast : w150D6Packet0526.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0526_checked : w150D6Packet0526.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0526_fast

theorem w150D6Packet0526_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0526) 32651735040000000000000 2702131200 = true := by decide +kernel


end Goldbach.DS7.Finite
