import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part034
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0139 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2801, 3088, 3166, 3817, 3934, 4794], 6⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240977939463792174383306307306084771569554621793777458610176⟩]

theorem w150D6Packet0139_fast : w150D6Packet0139.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0139_checked : w150D6Packet0139.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0139_fast

theorem w150D6Packet0139_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0139) 32651735040000000000000 108269038800 = true := by decide +kernel

def w150D6Packet0140 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7154, 7624, 8218, 9286, 9724, 11994], 15⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 11, 1], ![0, 6, 7, 8, 9, 11], ![0, 6, 12, 1, 2, 4], ![0, 6, 12, 8, 1, 4], ![0, 6, 12, 7, 8, 10], ![0, 6, 12, 7, 8, 1], ![0, 13, 7, 8, 9, 10], ![0, 13, 7, 8, 11, 1], ![0, 13, 7, 8, 9, 11], ![0, 13, 14, 8, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [1], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩], ⟨39978, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 22⟩], ⟨0, 60168⟩⟩, [2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 35472⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 23⟩], ⟨0, 34152⟩⟩, [5], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24252⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨8, 0⟩], ⟨19788, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨29832, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨54588, 0⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 5, 6, 6, 6, 6, 4, 4, 4, 4], [7, 6, 6, 6, 6, 4, 4, 4, 4], [6, 6, 6, 6, 4, 4, 4, 4], [8, 9, 9, 4, 4, 4, 4], [10, 10, 4, 4, 4, 4], [11, 4, 4, 4, 4], [4, 4, 4, 4], [12, 12, 13], [7, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240977939463792218984796704364795753440534708287507064160256⟩]

theorem w150D6Packet0140_fast : w150D6Packet0140.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0140_checked : w150D6Packet0140.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0140_fast

theorem w150D6Packet0140_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0140) 32651735040000000000000 1010548256400 = true := by decide +kernel


end Goldbach.DS7.Finite
