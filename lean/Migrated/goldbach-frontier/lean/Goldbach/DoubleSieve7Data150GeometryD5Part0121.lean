import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part014
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0121 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5100, 5676, 6660, 8808, 9756], 10⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 2, 6], ![0, 7, 8, 2, 4], ![0, 7, 5, 2, 4], ![0, 7, 5, 2, 6], ![0, 9, 1, 5, 6], ![0, 9, 7, 5, 6]], [
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩], ⟨21564, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨18192, 0⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨7848, 0⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨0, by decide⟩],
    14134775254479530674266518730466812256081963019880999892473397091795730432⟩,
  ⟨⟨⟨![4788, 6090, 6648, 8616, 9858], 10⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 4], ![0, 7, 1, 5, 6], ![0, 8, 5, 2, 6], ![0, 8, 5, 2, 4], ![0, 8, 9, 2, 6], ![0, 8, 9, 7, 6], ![0, 8, 7, 5, 6]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 16968⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2, 4, 5], [3, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨22140, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 7848⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨13020, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [3, 5, 5, 1], [5, 5, 1], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨9, by decide⟩],
    14134775254479530674266518730466812256081963019881000187620176371241713664⟩]

theorem w150D5Packet0121_fast : w150D5Packet0121.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0121_checked : w150D5Packet0121.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0121_fast

theorem w150D5Packet0121_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0121) 96745881600000000 2741382144 = true := by decide +kernel

def w150D5Packet0122 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6756, 7296, 7992, 9858, 11298], 12⟩, [⟨![621, 621, 660, 786, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 18⟩, ⟨0, 2⟩], ⟨0, 15936⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 45552⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7968⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 34⟩], ⟨0, 30528⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15264⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 45552⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 912⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨21, by decide⟩],
    14134775254479530674266518730466812256079366861548212164376089644471681024⟩,
  ⟨⟨⟨![7404, 8352, 9312, 12150, 13182], 14⟩, [⟨![564, 564, 660, 900, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 10, 9], ![0, 7, 8, 10, 11], ![0, 7, 12, 10, 11], ![0, 13, 10, 3, 4], ![0, 13, 10, 9, 4], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 8, 9, 4], ![0, 13, 8, 5, 4], ![0, 13, 8, 10, 9], ![0, 13, 8, 10, 11]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨7968, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨15936, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 11, 12], [3, 4, 5, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 11, 12], [6, 7, 8, 15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 16428⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨16992, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨33984, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1788⟩⟩, [3, 4, 5, 13, 14], [6, 7, 8, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7404⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 25020⟩⟩, [6, 15], [7, 16]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 25020⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨8, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨6900, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨0, 3240⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨32856, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨14808, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 13800⟩⟩, [9, 10], [15, 16]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15], [13, 13, 14, 14, 15, 15], [0, 2, 2, 3, 3], [2, 2, 3, 3], [5, 7, 7], [7, 7], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨8, by decide⟩],
    14134775254479530674266518730466812256079366871451732478659131843631120384⟩]

theorem w150D5Packet0122_fast : w150D5Packet0122.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0122_checked : w150D5Packet0122.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0122_fast

theorem w150D5Packet0122_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0122) 96745881600000000 2085709824 = true := by decide +kernel

def w150D5Packet0123 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6450, 7398, 7992, 9654, 11706], 12⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 3948⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 15024⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨13236, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨11076, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 10968⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 37440⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨20, by decide⟩],
    14134775254479530674266518730466812256079366861548212459522868923917664256⟩]

theorem w150D5Packet0123_fast : w150D5Packet0123.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0123_checked : w150D5Packet0123.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0123_fast

theorem w150D5Packet0123_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0123) 96745881600000000 1218779136 = true := by decide +kernel


end Goldbach.DS7.Finite
