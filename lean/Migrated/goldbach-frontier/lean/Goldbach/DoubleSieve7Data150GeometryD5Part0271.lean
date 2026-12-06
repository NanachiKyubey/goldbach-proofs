import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0271 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6636, 6736, 6778, 6814, 9036], 10⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 5, 6, 4], ![0, 9, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨6756, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2016⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨6096, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨19, by decide⟩],
    7067386679429113642435490477756853783934621691061255056949846568033320960⟩,
  ⟨⟨⟨![5332, 5384, 5412, 5420, 7252], 8⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨23, by decide⟩],
    7067386679429113642435490477756853783934621691061255075378576243233390592⟩,
  ⟨⟨⟨![3304, 3364, 3382, 3386, 4564], 5⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨24, by decide⟩],
    7067386679429113642435490477756679559362758170567961827579571177909125120⟩]

theorem w150D5Packet0271_fast : w150D5Packet0271.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0271_checked : w150D5Packet0271.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0271_fast

theorem w150D5Packet0271_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0271) 96745881600000000 534528 = true := by decide +kernel

def w150D5Packet0272 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8088, 8160, 9456, 9504], 12⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 7, 6], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2248⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 9432⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3702, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 12⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨0, 2640⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨440, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 2334⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [5, 7, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [0, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨36, by decide⟩],
    7067386679429113642435467093731004938631657473090442239009041408038273024⟩,
  ⟨⟨⟨![10656, 11021, 11621, 12031, 12271], 16⟩, [⟨![660, 735, 735, 735, 735], 1⟩, ⟨![672, 732, 732, 732, 732], 1⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 718, 718, 718, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 57⟩, ⟨0, 4⟩, ⟨0, 112⟩, ⟨0, 112⟩], ⟨0, 205200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 47760⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 22680⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 4⟩, ⟨0, 110⟩, ⟨0, 114⟩], ⟨0, 205200⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 12⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 78180⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 131550⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 78180⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 22680⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5070, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨63, 0⟩], ⟨131550, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨48, by decide⟩],
    7067386626772967808156897128798885289530586649621630833317299437571145728⟩]

theorem w150D5Packet0272_fast : w150D5Packet0272.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0272_checked : w150D5Packet0272.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0272_fast

theorem w150D5Packet0272_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0272) 96745881600000000 253287168 = true := by decide +kernel

def w150D5Packet0273 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8212, 8372, 8782, 9842], 12⟩, [⟨![660, 718, 718, 718, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 10, 9, 4, 6], ![0, 10, 9, 11, 6], ![0, 10, 5, 4, 6], ![0, 10, 5, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 8, 3, 4]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 6⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 51864⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6056, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 19604⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨51864, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 57⟩, ⟨0, 0⟩], ⟨0, 5628⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 17508⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 80⟩, ⟨39, 0⟩, ⟨0, 55⟩, ⟨0, 8⟩], ⟨0, 70032⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨58812, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨17508, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [3, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨60, by decide⟩],
    7067386626772967808156897128798188391243132567648457842121279176274083840⟩,
  ⟨⟨⟨![7992, 8132, 8172, 8822, 10082], 12⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 3, 4, 7], ![0, 6, 3, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 3, 4, 7], ![0, 10, 3, 8, 7], ![0, 10, 11, 4, 7], ![0, 10, 11, 5, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 10], [1, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 74580⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 43752⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3396, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨117, 0⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 175008⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨0, 165⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 365640⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 53808⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨42588, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨13452, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨39696, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [10, 11, 11], [11, 11], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨72, by decide⟩],
    7067386626772967808156897128798188391243132572600217999262800275803471872⟩]

theorem w150D5Packet0273_fast : w150D5Packet0273.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0273_checked : w150D5Packet0273.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0273_fast

theorem w150D5Packet0273_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0273) 96745881600000000 331038720 = true := by decide +kernel


end Goldbach.DS7.Finite
