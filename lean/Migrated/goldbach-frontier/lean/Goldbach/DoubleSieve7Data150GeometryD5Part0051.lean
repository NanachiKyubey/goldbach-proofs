import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part006
import Goldbach.DoubleSieve7Data150MassD5Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0051 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2518, 2620, 2671, 3896, 6295], 5⟩, [⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨16, by decide⟩],
    14134775254479536951368277501173610050781966230879419917060634124698517504⟩,
  ⟨⟨⟨![4976, 5096, 5936, 7604, 12388], 10⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 6, 2, 3, 4], ![0, 6, 3, 4, 5], ![0, 6, 7, 3, 5], ![0, 6, 7, 8, 3], ![0, 6, 7, 9, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨14124, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨17316, 0⟩⟩, [0, 1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨17, 0⟩, ⟨3, 0⟩, ⟨20, 0⟩], ⟨36000, 0⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩], ⟨19674, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨121, 0⟩, ⟨72, 0⟩, ⟨100, 0⟩], ⟨243612, 0⟩⟩, [3], [6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [3, 3, 3, 3], [4, 4, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨23, by decide⟩],
    14134775254479536951368277501173610050781966211072530404221999355952889856⟩,
  ⟨⟨⟨![3362, 3464, 4025, 5366, 8983], 7⟩, [⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨26, by decide⟩],
    14134775254479536951368277501173610050781966230879571032788083754322100224⟩,
  ⟨⟨⟨![2450, 2654, 2858, 3590, 6448], 5⟩, [⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨27, by decide⟩],
    14134775254479536951368277501173610050781966211072530994517246764705120256⟩,
  ⟨⟨⟨![3311, 3566, 3872, 5264, 9187], 7⟩, [⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨1, by decide⟩],
    14134775254479536951368277501173610050781966230879571623083331163074330624⟩]

theorem w150D5Packet0051_fast : w150D5Packet0051.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0051_checked : w150D5Packet0051.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0051_fast

theorem w150D5Packet0051_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0051) 96745881600000000 9813421728 = true := by decide +kernel

def w150D5Packet0052 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4968, 5601, 5811, 7536, 12084], 10⟩, [⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 1, 7, 2, 6], ![0, 8, 1, 3, 4], ![0, 8, 1, 4, 5], ![0, 8, 1, 7, 5], ![0, 8, 9, 7, 5]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 22⟩, ⟨0, 12⟩, ⟨0, 17⟩], ⟨0, 43992⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 408⟩, ⟨0, 359⟩, ⟨0, 219⟩, ⟨0, 289⟩], ⟨0, 747864⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 10⟩], ⟨0, 35298⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43992⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨27, 0⟩, ⟨7, 0⟩, ⟨27, 0⟩], ⟨56412, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 41⟩, ⟨0, 27⟩, ⟨0, 34⟩], ⟨0, 87984⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 27⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 12⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 22878⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨17, 0⟩], ⟨17922, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 1, 2, 3, 4, 5, 5, 5], [6, 2, 3, 4, 5, 5, 5], [2, 3, 4, 5, 5, 5], [7, 4, 5, 5, 5], [4, 5, 5, 5], [8, 8, 8], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨10, by decide⟩],
    14134775254479536951368277501173610050781965577247079174379848977977704448⟩,
  ⟨⟨⟨![5778, 6414, 7374, 8964, 14670], 12⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 7, 6], ![0, 1, 2, 5, 3], ![0, 8, 1, 2, 4], ![0, 8, 1, 6, 4], ![0, 8, 9, 6, 4], ![0, 8, 10, 1, 2], ![0, 10, 1, 5, 7], ![0, 10, 1, 2, 5], ![0, 10, 11, 5, 7]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [0, 5, 6], [4, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 48600⟩⟩, [0, 1, 2, 3, 4], [9, 10, 11]⟩,
      ⟨⟨![⟨291, 0⟩, ⟨221, 0⟩, ⟨270, 0⟩, ⟨151, 0⟩], ⟨539640, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨219, 0⟩, ⟨170, 0⟩, ⟨219, 0⟩, ⟨100, 0⟩], ⟨407664, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43992⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨24, 0⟩, ⟨7, 0⟩], ⟨39384, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩], ⟨11538, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨10, 0⟩], ⟨17040, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨6372, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 24⟩], ⟨0, 34428⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 84⟩, ⟨0, 85⟩, ⟨0, 169⟩, ⟨35, 0⟩], ⟨0, 164664⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨85, 0⟩, ⟨169, 0⟩, ⟨0, 35⟩], ⟨110400, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 3, 3, 3], [4, 5, 6, 2, 2, 2, 2, 3, 3, 3], [7, 6, 2, 2, 2, 2, 3, 3, 3], [6, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3], [8, 9, 1, 10, 10, 10], [9, 1, 10, 10, 10], [11, 10, 10, 10], [10, 10, 10], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨22, by decide⟩],
    14134775254479536951368277501173610050781965577247230290107298607601287168⟩]

theorem w150D5Packet0052_fast : w150D5Packet0052.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0052_checked : w150D5Packet0052.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0052_fast

theorem w150D5Packet0052_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0052) 96745881600000000 8255172672 = true := by decide +kernel

def w150D5Packet0053 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6240, 7368, 7880, 9006, 16306], 13⟩, [⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 2, 5, 6, 7], ![0, 2, 3, 5, 7], ![0, 2, 3, 4, 5], ![0, 8, 2, 3, 7], ![0, 8, 2, 6, 7], ![0, 8, 9, 3, 7], ![0, 8, 9, 10, 3], ![0, 8, 11, 2, 3], ![0, 8, 11, 10, 3], ![0, 12, 1, 2, 3], ![0, 12, 11, 2, 3], ![0, 12, 11, 10, 3]], [
      ⟨⟨![⟨76, 0⟩, ⟨17, 0⟩, ⟨93, 0⟩, ⟨76, 0⟩], ⟨155772, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨13, 0⟩, ⟨89, 0⟩, ⟨0, 0⟩], ⟨99324, 0⟩⟩, [0], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩], ⟨0, 14112⟩⟩, [0, 4, 5], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 5⟩, ⟨0, 29⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 17⟩, ⟨0, 89⟩, ⟨0, 89⟩], ⟨0, 160200⟩⟩, [1, 2, 3], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 5⟩, ⟨0, 29⟩, ⟨0, 17⟩], ⟨0, 43992⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨95, 0⟩], ⟨67368, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 13⟩, ⟨0, 85⟩, ⟨0, 13⟩], ⟨0, 103752⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 25⟩], ⟨0, 23796⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 13⟩], ⟨0, 103752⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [8, 11], [9, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [10], [11, 12]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5], [6, 4, 4, 4, 4, 4, 4, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5], [7, 8, 8, 2, 2, 9, 9, 9], [8, 8, 2, 2, 9, 9, 9], [10, 11, 11, 9, 9, 9], [11, 11, 9, 9, 9], [12, 9, 9, 9], [9, 9, 9], [13, 13], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0035 w150MassD5Chunk0035_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨11, by decide⟩],
    14134775254479536951368277501173610050781965577247230880402546016353517568⟩,
  ⟨⟨⟨![6478, 6782, 7390, 8894, 17256], 13⟩, [⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 558, 558, 684, 1344], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![524, 524, 524, 678, 1350], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 8, 1, 2, 3], ![0, 8, 1, 5, 3], ![0, 8, 7, 2, 3], ![0, 8, 9, 1, 5], ![0, 8, 9, 10, 5]], [
      ⟨⟨![⟨0, 3808⟩, ⟨0, 3907⟩, ⟨0, 3913⟩, ⟨0, 102⟩], ⟨0, 6169776⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨112, 0⟩, ⟨115, 0⟩, ⟨115, 0⟩, ⟨3, 0⟩], ⟨181464, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨103, 0⟩, ⟨103, 0⟩, ⟨0, 0⟩], ⟨160548, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 3802⟩, ⟨0, 3913⟩, ⟨0, 3913⟩, ⟨0, 102⟩], ⟨0, 6169776⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 25⟩], ⟨0, 13752⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 27⟩], ⟨0, 18252⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [5, 6, 7, 7], [6, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0036 w150MassD5Chunk0036_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0037 w150MassD5Chunk0037_checked ⟨3, by decide⟩],
    14134775254479536951368277501173610050781966211072531031401727712869482496⟩]

theorem w150D5Packet0053_fast : w150D5Packet0053.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0053_checked : w150D5Packet0053.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0053_fast

theorem w150D5Packet0053_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0053) 96745881600000000 8202977792 = true := by decide +kernel


end Goldbach.DS7.Finite
