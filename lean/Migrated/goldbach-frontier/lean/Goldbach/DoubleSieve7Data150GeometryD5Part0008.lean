import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0008 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4030, 4216, 4588, 5094, 10872], 8⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 2, 7]], [
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨72540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨38250, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨9, by decide⟩],
    14134775254479536951368604877540366728517773101459644064804411733467725824⟩,
  ⟨⟨⟨![4437, 4770, 5328, 5661, 12204], 9⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 2, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨41292, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨34, 0⟩], ⟨35208, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨20646, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨15, by decide⟩],
    14134775254479536951368604877540366728517772467634343950689710985116123136⟩,
  ⟨⟨⟨![4074, 4110, 4872, 4908, 10836], 8⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![558, 558, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨0, 65⟩, ⟨0, 3⟩, ⟨0, 62⟩, ⟨0, 0⟩], ⟨0, 72540⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 0⟩], ⟨0, 36270⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨0, 1980⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨19, by decide⟩],
    14134775254479536951368604877540366728517762326429542124854499011490480128⟩,
  ⟨⟨⟨![3348, 3366, 3375, 3393, 8118], 6⟩, [⟨![1125, 1125, 1125, 1125, 2700], 2⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩, ⟨![558, 558, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨20, by decide⟩],
    14134775254479536951368604877540366728515166178000274711040233763325870080⟩,
  ⟨⟨⟨![2569, 2671, 2722, 2790, 7248], 5⟩, [⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![524, 524, 524, 524, 1504], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨21, by decide⟩],
    14134775254479536951368604877540364006258837734116388048207004804243783680⟩]

theorem w150D5Packet0008_fast : w150D5Packet0008.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0008_checked : w150D5Packet0008.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0008_fast

theorem w150D5Packet0008_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0008) 96745881600000000 1654452432 = true := by decide +kernel

def w150D5Packet0009 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2467, 2569, 2620, 2892, 7452], 5⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![524, 524, 524, 524, 1504], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨22, by decide⟩],
    14134775254479536951368604877540364006258837753923428676773089202612994048⟩,
  ⟨⟨⟨![2399, 2501, 2654, 2858, 7588], 5⟩, [⟨![456, 456, 558, 558, 1572], 1⟩, ⟨![524, 524, 524, 524, 1504], 1⟩, ⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨0, by decide⟩],
    14134775254479536951368604877540364006258837753923730908227991760395042816⟩,
  ⟨⟨⟨![2501, 2603, 2858, 2926, 7112], 5⟩, [⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨1, by decide⟩],
    14134775254479536951368604877540364006258837734116350269275141847082074112⟩,
  ⟨⟨⟨![2399, 2501, 2756, 3028, 7316], 5⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨2, by decide⟩],
    14134775254479536951368604877540364006258837753923390897841226245451284480⟩,
  ⟨⟨⟨![2331, 2433, 2790, 2994, 7452], 5⟩, [⟨![456, 456, 558, 558, 1572], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![507, 507, 558, 558, 1470], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨3, by decide⟩],
    14134775254479536951368604877540364006258837753923693129296128803233333248⟩,
  ⟨⟨⟨![2348, 2518, 2620, 2824, 7690], 5⟩, [⟨![456, 524, 524, 524, 1572], 1⟩, ⟨![456, 456, 558, 558, 1572], 1⟩, ⟨![524, 524, 524, 524, 1504], 1⟩, ⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨4, by decide⟩],
    14134775254479536951368604877540364006258837753923732088819331002829635584⟩,
  ⟨⟨⟨![2450, 2654, 2858, 3028, 7010], 5⟩, [⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨5, by decide⟩],
    14134775254479536951368604877540364006258837734106678862718224813684424704⟩]

theorem w150D5Packet0009_fast : w150D5Packet0009.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0009_checked : w150D5Packet0009.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0009_fast

theorem w150D5Packet0009_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0009) 96745881600000000 9525403008 = true := by decide +kernel


end Goldbach.DS7.Finite
