import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part026
import Goldbach.DoubleSieve7Data150MassD6Part027
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0113 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2796, 3108, 3198, 3378, 3810, 5310], 6⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488351378539552250864115014428705504339591295571323172375494656⟩,
  ⟨⟨⟨![4771, 5089, 5356, 5692, 6221, 8871], 10⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949644028487503295229523905620213688960744823158949143379968⟩]

theorem w150D6Packet0113_fast : w150D6Packet0113.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0113_checked : w150D6Packet0113.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0113_fast

theorem w150D6Packet0113_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0113) 32651735040000000000000 2519373844800 = true := by decide +kernel

def w150D6Packet0114 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5831, 6221, 6308, 6916, 7309, 10615], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 3, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 2, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609195912125660543949995785807127539753221061307195719680⟩]

theorem w150D6Packet0114_fast : w150D6Packet0114.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0114_checked : w150D6Packet0114.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0114_fast

theorem w150D6Packet0114_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0114) 32651735040000000000000 1063396771200 = true := by decide +kernel

def w150D6Packet0115 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5993, 6461, 6536, 6628, 7057, 10525], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 10, 1, 4, 8, 9], ![0, 10, 1, 4, 5, 9], ![0, 10, 1, 2, 4, 5], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [0, 3, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 0, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [4, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438821535963458906772195088117397841434118077941031309934592⟩]

theorem w150D6Packet0115_fast : w150D6Packet0115.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0115_checked : w150D6Packet0115.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0115_fast

theorem w150D6Packet0115_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0115) 32651735040000000000000 550659384000 = true := by decide +kernel


end Goldbach.DS7.Finite
