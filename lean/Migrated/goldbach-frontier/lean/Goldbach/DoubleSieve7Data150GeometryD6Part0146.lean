import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part036
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0146 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8294, 8440, 9043, 10837, 10978, 13608], 17⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 10, 11, 12, 13], ![0, 14, 1, 2, 3, 4], ![0, 14, 1, 6, 3, 4], ![0, 14, 1, 6, 7, 4], ![0, 14, 10, 11, 12, 13], ![0, 14, 15, 6, 3, 4], ![0, 14, 15, 6, 7, 4], ![0, 14, 15, 10, 7, 4], ![0, 14, 15, 10, 13, 4], ![0, 14, 15, 10, 11, 13]], [
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩], ⟨21300, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 4⟩], ⟨21300, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩], ⟨0, 16500⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 16500⟩⟩, [6, 9], [7, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 25⟩], ⟨0, 26544⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [9, 10], [13]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 325⟩, ⟨0, 100⟩], ⟨0, 428700⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 8⟩], ⟨0, 34296⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 8, 8, 8, 8, 8], [9, 7, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10], [9, 11, 11, 12], [11, 11, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640489425095143660870443259970954869148636305892834433731879908671488⟩]

theorem w150D6Packet0146_fast : w150D6Packet0146.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0146_checked : w150D6Packet0146.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0146_fast

theorem w150D6Packet0146_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0146) 32651735040000000000000 416973492900 = true := by decide +kernel


end Goldbach.DS7.Finite
