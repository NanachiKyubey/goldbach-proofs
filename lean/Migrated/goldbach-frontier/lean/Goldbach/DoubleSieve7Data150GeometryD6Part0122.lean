import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0122 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2762, 3127, 3205, 3817, 3895, 4794], 6⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119101494173174082301974043023571706754927427584⟩]

theorem w150D6Packet0122_fast : w150D6Packet0122.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0122_checked : w150D6Packet0122.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0122_fast

theorem w150D6Packet0122_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0122) 32651735040000000000000 108269038800 = true := by decide +kernel

def w150D6Packet0123 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6533, 7126, 7831, 8707, 8953, 11250], 14⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 9, 8, 10], ![0, 6, 7, 9, 8, 2], ![0, 6, 11, 12, 8, 10], ![0, 6, 11, 9, 8, 10], ![0, 6, 11, 9, 8, 2], ![0, 13, 1, 2, 3, 4], ![0, 13, 7, 8, 1, 2], ![0, 13, 7, 9, 8, 10], ![0, 13, 7, 9, 8, 2], ![0, 13, 8, 1, 2, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 10860⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨73560, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨10860, 0⟩⟩, [2, 5, 9], [3, 6, 10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 73560⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [7], [11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [6, 6, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [7, 7, 7, 8], [2, 2, 9], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119146095663571141012955914003658200484532977664⟩]

theorem w150D6Packet0123_fast : w150D6Packet0123.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0123_checked : w150D6Packet0123.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0123_fast

theorem w150D6Packet0123_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0123) 32651735040000000000000 1689873759000 = true := by decide +kernel


end Goldbach.DS7.Finite
