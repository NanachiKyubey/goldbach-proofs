import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0054 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5691, 5994, 6600, 8870, 16045], 12⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![524, 524, 524, 678, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 6, 4], ![0, 11, 8, 9, 4], ![0, 11, 8, 3, 4], ![0, 11, 2, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 28800⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 18⟩], ⟨0, 30828⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨34, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨59628, 0⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨30828, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12576⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12576, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 28800⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨54, 0⟩], ⟨67332, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨32, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨59628, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [4, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨15, by decide⟩],
    14134775254479536951368277501173610050781966230879571659967812111238692864⟩,
  ⟨⟨⟨![6234, 6765, 7771, 8816, 17214], 13⟩, [⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 1, 2, 8, 3], ![0, 9, 1, 2, 6], ![0, 9, 1, 7, 6], ![0, 9, 1, 2, 8], ![0, 9, 10, 7, 6], ![0, 9, 10, 11, 6], ![0, 9, 11, 2, 6], ![0, 12, 7, 6, 5], ![0, 12, 10, 7, 6], ![0, 12, 10, 11, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91950, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨3443, 0⟩, ⟨3493, 0⟩, ⟨918, 0⟩], ⟨4528800, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨135, 0⟩, ⟨137, 0⟩, ⟨34, 0⟩], ⟨175032, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨0, 0⟩], ⟨114948, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨5148, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 11, 12, 13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨405, 0⟩, ⟨411, 0⟩, ⟨102, 0⟩], ⟨528744, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1794⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30042, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91950⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57474, 0⟩⟩, [5, 6, 7], [10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨101, 0⟩, ⟨95, 0⟩, ⟨101, 0⟩], ⟨175104, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [8, 12], [9, 13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 101⟩], ⟨0, 175104⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [11], [12, 13]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5], [6, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5], [2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5], [7, 4, 4, 4, 4, 4, 4, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5], [8, 9, 5, 5, 10, 11, 11, 11], [7, 5, 5, 10, 11, 11, 11], [5, 5, 10, 11, 11, 11], [12, 13, 11, 11, 11], [13, 11, 11, 11], [11, 11, 11], [14, 14], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨29, by decide⟩],
    14134775254479536951368277501173610050781965577247230917287026964517879808⟩,
  ⟨⟨⟨![2706, 2790, 2916, 3546, 6042], 5⟩, [⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨0, by decide⟩],
    14134775254479536951368277501173610050781955436042277348544637004352061440⟩]

theorem w150D5Packet0054_fast : w150D5Packet0054.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0054_checked : w150D5Packet0054.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0054_fast

theorem w150D5Packet0054_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0054) 96745881600000000 3057160416 = true := by decide +kernel

def w150D5Packet0055 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8039, 8529, 10038, 11388, 19606], 16⟩, [⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 2], ![0, 5, 8, 7, 2], ![0, 5, 8, 9, 2], ![0, 5, 10, 1, 2], ![0, 5, 10, 9, 2], ![0, 11, 6, 1, 2], ![0, 11, 6, 7, 2], ![0, 11, 1, 2, 3], ![0, 12, 13, 14, 15], ![0, 13, 10, 1, 2], ![0, 13, 10, 9, 2], ![0, 13, 1, 2, 4], ![0, 13, 14, 9, 2], ![0, 13, 14, 2, 4], ![0, 13, 14, 15, 4]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 57600⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 6660⟩⟩, [0], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [0], [10]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 50940⟩⟩, [0], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨28056, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [1, 2], [5, 6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨42372, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨89, 0⟩], ⟨125724, 0⟩⟩, [1, 2, 3, 4, 5, 6], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15228, 0⟩⟩, [1, 2, 3, 4, 5, 6], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨18, 0⟩], ⟨12828, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨4620, 0⟩⟩, [5, 11], [6, 12]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨25, 0⟩], ⟨23796, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨0, 40944⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 35712⟩⟩, [7, 8, 9], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 38⟩], ⟨0, 91248⟩⟩, [10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨38, 0⟩], ⟨66168, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨337, 0⟩, ⟨323, 0⟩, ⟨337, 0⟩, ⟨456, 0⟩], ⟨881796, 0⟩⟩, [11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨190, 0⟩, ⟨218, 0⟩, ⟨190, 0⟩], ⟨418620, 0⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨275, 0⟩, ⟨0, 0⟩, ⟨0, 48⟩, ⟨190, 0⟩], ⟨243060, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨660, 0⟩, ⟨0, 0⟩, ⟨337, 0⟩, ⟨456, 0⟩], ⟨881796, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨275, 0⟩, ⟨0, 0⟩, ⟨218, 0⟩, ⟨190, 0⟩], ⟨418620, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [5, 5, 6, 6, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [10, 11, 11, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [11, 11, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [12, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 9, 9, 9, 9, 9, 9], [4, 13, 14, 15, 15, 15, 15, 15, 15], [13, 14, 15, 15, 15, 15, 15, 15], [14, 15, 15, 15, 15, 15, 15], [16, 16, 16, 16, 16, 16], [12, 17, 18, 18, 18], [17, 18, 18, 18], [19, 19, 19], [20, 21], [22], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨17, by decide⟩],
    14134775254479536951368277501173610050781955436042428464272086633975644160⟩,
  ⟨⟨⟨![5962, 6678, 7462, 8144, 14954], 12⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 25⟩, ⟨0, 4⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 33036⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 4⟩, ⟨0, 25⟩, ⟨0, 25⟩], ⟨0, 47232⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 49⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 63576⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 18⟩, ⟨0, 1⟩], ⟨0, 21372⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 13⟩, ⟨0, 268⟩, ⟨0, 268⟩], ⟨0, 472656⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 5⟩, ⟨0, 102⟩, ⟨0, 95⟩], ⟨0, 175620⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨34, 0⟩, ⟨0, 13⟩], ⟨31284, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 2⟩, ⟨0, 38⟩, ⟨0, 17⟩], ⟨0, 54204⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨89568, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0038 w150MassD5Chunk0038_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨4, by decide⟩],
    14134775254479536951368277501173610050781955436042429054567334042727874560⟩]

theorem w150D5Packet0055_fast : w150D5Packet0055.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0055_checked : w150D5Packet0055.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0055_fast

theorem w150D5Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0055) 96745881600000000 5913969984 = true := by decide +kernel


end Goldbach.DS7.Finite
