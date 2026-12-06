import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0053 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2801, 2918, 3635, 3752, 3856, 4638], 6⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723482139633038739530957281073898074194866973566300732784640⟩,
  ⟨⟨⟨![5360, 5549, 6608, 6674, 6859, 8550], 11⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18936, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 65484⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 42048⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 14148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056694479684371985759202373405488788089231830446024846999552⟩,
  ⟨⟨⟨![3549, 3621, 4137, 4164, 4245, 5484], 7⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056694479684371985933426944619972174065626175884778130112512⟩]

theorem w150D6Packet0053_fast : w150D6Packet0053.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0053_checked : w150D6Packet0053.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0053_fast

theorem w150D6Packet0053_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0053) 32651735040000000000000 216538077600 = true := by decide +kernel

def w150D6Packet0054 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5654, 6397, 6631, 7621, 7699, 9198], 12⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 6, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954384991101769314177126852155619912844430016512⟩,
  ⟨⟨⟨![7556, 8275, 9139, 10066, 10222, 12342], 16⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 3], ![0, 6, 7, 8, 9, 1], ![0, 6, 2, 3, 5, 10], ![0, 2, 3, 4, 11, 10], ![0, 2, 3, 4, 5, 10]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27456, 0⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨17112, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 10860⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28368, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 10860⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1], [2, 2, 2, 3, 4, 4], [5, 5, 6, 4, 4], [7, 6, 4, 4], [6, 4, 4], [4, 4], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954429592592166372888108723135706406574035566592⟩]

theorem w150D6Packet0054_fast : w150D6Packet0054.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0054_checked : w150D6Packet0054.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0054_fast

theorem w150D6Packet0054_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0054) 32651735040000000000000 1225105815960 = true := by decide +kernel

def w150D6Packet0055 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5315, 5956, 5995, 6844, 6922, 8568], 11⟩, [⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954429766816737587371494699530051845327318679552⟩,
  ⟨⟨⟨![4755, 5424, 5580, 6288, 6366, 7587], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287631219346861645767840746520476792568544231424⟩]

theorem w150D6Packet0055_fast : w150D6Packet0055.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0055_checked : w150D6Packet0055.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0055_fast

theorem w150D6Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0055) 32651735040000000000000 135336298500 = true := by decide +kernel


end Goldbach.DS7.Finite
