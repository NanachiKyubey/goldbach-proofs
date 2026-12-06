import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part115
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0393 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7316, 7639, 8030, 9016, 10804, 11195], 15⟩, [⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 2, 7, 5], ![0, 1, 6, 2, 8, 7], ![0, 1, 6, 2, 9, 8], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 6, 7, 5], ![0, 10, 1, 6, 4, 5], ![0, 10, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 2688⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨786, 0⟩⟩, [0, 1, 2, 3, 4], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1368, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 2], [3, 3, 3, 1, 1, 1, 2], [4, 5, 1, 1, 1, 2], [6, 1, 1, 1, 2], [1, 1, 1, 2], [7, 7, 8], [9, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0686 w150MassD6Chunk0686_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0686 w150MassD6Chunk0686_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0686 w150MassD6Chunk0686_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0686 w150MassD6Chunk0686_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0686 w150MassD6Chunk0686_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078858490014835601697166533275588864957595256992964734410279736435539968⟩]

theorem w150D6Packet0393_fast : w150D6Packet0393.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0393_checked : w150D6Packet0393.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0393_fast

theorem w150D6Packet0393_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0393) 32651735040000000000000 2677395947760 = true := by decide +kernel

def w150D6Packet0394 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8816, 9098, 10024, 10764, 12317, 13781], 18⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 3, 4, 7, 6], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 3, 4, 6], ![0, 8, 9, 10, 11, 12], ![0, 8, 9, 3, 4, 5], ![0, 8, 9, 10, 3, 5], ![0, 8, 9, 10, 11, 3], ![0, 13, 1, 2, 3, 5], ![0, 13, 8, 2, 3, 5], ![0, 13, 14, 8, 11, 3], ![0, 13, 14, 8, 11, 12], ![0, 13, 14, 15, 8, 12], ![0, 13, 8, 10, 3, 5], ![0, 13, 8, 10, 11, 3], ![0, 13, 8, 10, 11, 12]], [
      ⟨⟨![⟨0, 8⟩, ⟨39, 0⟩, ⟨0, 4⟩, ⟨43, 0⟩, ⟨47, 0⟩], ⟨72024, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨80952, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 103464⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 112686⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 42084⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨138912, 0⟩⟩, [3, 4], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨164772, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩], ⟨0, 9636⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [7, 14], [8, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 51⟩], ⟨0, 90888⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [9], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [9], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 148116⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 33972⟩⟩, [10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [11, 14, 15], [12, 16]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 111000⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨111000, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 13, 13, 14, 14, 14], [15, 15, 15, 16, 16, 16], [17, 18, 19, 19, 19], [18, 19, 19, 19], [19, 19, 19], [11, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0687 w150MassD6Chunk0687_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0688 w150MassD6Chunk0688_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490014835601697166534033814201707633750047653670692845847144562688⟩]

theorem w150D6Packet0394_fast : w150D6Packet0394.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0394_checked : w150D6Packet0394.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0394_fast

theorem w150D6Packet0394_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0394) 32651735040000000000000 1956178575600 = true := by decide +kernel

def w150D6Packet0395 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7054, 7320, 7501, 8171, 9496, 10858], 14⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 7, 8], ![0, 1, 6, 2, 8, 3], ![0, 1, 6, 2, 3, 5], ![0, 9, 1, 6, 8, 3], ![0, 9, 1, 6, 3, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 10, 1, 6, 5], ![0, 9, 10, 1, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩], ⟨0, 9636⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [1, 2, 4], [3, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨11, by decide⟩],
    161390602950985728260060282036102158317286351912078858490014835601697166534033988426278848233433630065038284600427675648⟩,
  ⟨⟨⟨![4917, 5325, 5580, 5784, 7146, 7248], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0689 w150MassD6Chunk0689_checked ⟨12, by decide⟩],
    161390602950985728260060282036102158317286351912078851750028168814037214944232166294597070222448697249124860663378739200⟩]

theorem w150D6Packet0395_fast : w150D6Packet0395.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0395_checked : w150D6Packet0395.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0395_fast

theorem w150D6Packet0395_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0395) 32651735040000000000000 513726025440 = true := by decide +kernel


end Goldbach.DS7.Finite
