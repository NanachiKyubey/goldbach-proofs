import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part014
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0118 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3657, 3667, 5290, 5418, 10768], 8⟩, [⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 3780⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨4, by decide⟩],
    14134775254479530674266542114492846214992532228376012989096370526857723904⟩,
  ⟨⟨⟨![2281, 2283, 3302, 3382, 6752], 5⟩, [⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨5, by decide⟩],
    14134775254479530674266542114492840770474661493360597575102651618566340608⟩,
  ⟨⟨⟨![7146, 7662, 7992, 9930, 10470], 12⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨21720, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15480⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨32, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨46800, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨11, 0⟩], ⟨990, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨35, 0⟩, ⟨168, 0⟩, ⟨32, 0⟩], ⟨170460, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 19740⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15480⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 27⟩, ⟨0, 8⟩, ⟨22, 0⟩], ⟨1980, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [6, 10, 10], [10, 10], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨17, by decide⟩],
    14134775254479530674266518730467334929794957423028016349909383324167569408⟩]

theorem w150D5Packet0118_fast : w150D5Packet0118.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0118_checked : w150D5Packet0118.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0118_fast

theorem w150D5Packet0118_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0118) 96745881600000000 1638781440 = true := by decide +kernel

def w150D5Packet0119 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6759, 7533, 7968, 10092, 10848], 12⟩, [⟨![594, 660, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 8, 3, 5, 4], ![0, 8, 3, 6, 5], ![0, 8, 10, 6, 5], ![0, 8, 10, 11, 5], ![0, 8, 11, 5, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 28620⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 8⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨19800, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 22308⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨21, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩], ⟨58692, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 145⟩, ⟨26, 0⟩, ⟨0, 247⟩], ⟨0, 403956⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 221⟩, ⟨0, 60⟩], ⟨0, 237900⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 7, 7, 5, 5], [7, 7, 5, 5], [5, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨29, by decide⟩],
    14134775254479530674266518730466986480651230382041429854311373193519038464⟩,
  ⟨⟨⟨![4164, 4908, 5304, 7176, 7248], 8⟩, [⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨28800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨15, 0⟩], ⟨1620, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨2, by decide⟩],
    14134775254479530674266518730466986480651230391944950168594415392678477824⟩]

theorem w150D5Packet0119_fast : w150D5Packet0119.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0119_checked : w150D5Packet0119.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0119_fast

theorem w150D5Packet0119_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0119) 96745881600000000 309671424 = true := by decide +kernel

def w150D5Packet0120 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6705, 7515, 8016, 10068, 10896], 12⟩, [⟨![615, 615, 672, 786, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 10, 1, 5, 4], ![0, 10, 1, 6, 5], ![0, 10, 9, 5, 4], ![0, 10, 9, 11, 4], ![0, 10, 8, 6, 5], ![0, 10, 8, 9, 5]], [
      ⟨⟨![⟨287, 0⟩, ⟨321, 0⟩, ⟨32, 0⟩, ⟨272, 0⟩], ⟨609216, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨287, 0⟩, ⟨321, 0⟩, ⟨287, 0⟩, ⟨272, 0⟩], ⟨780576, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨49440, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨27780, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨10080, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨0, 32⟩], ⟨0, 16416⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 34⟩, ⟨0, 221⟩, ⟨0, 26⟩], ⟨0, 168948⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨7164, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨14, by decide⟩],
    14134775254479530674266518730466986480651230382041505412175094709795946496⟩,
  ⟨⟨⟨![5160, 6120, 6672, 8952, 9096], 10⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 5], ![0, 9, 1, 2, 4], ![0, 9, 1, 4, 5], ![0, 9, 8, 1, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 22164⟩⟩, [0, 5], [1, 2, 6]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 34248⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 30828⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨22, by decide⟩],
    14134775254479530674266518730466986480651230391945025726458136908955385856⟩]

theorem w150D5Packet0120_fast : w150D5Packet0120.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0120_checked : w150D5Packet0120.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0120_fast

theorem w150D5Packet0120_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0120) 96745881600000000 328582656 = true := by decide +kernel


end Goldbach.DS7.Finite
