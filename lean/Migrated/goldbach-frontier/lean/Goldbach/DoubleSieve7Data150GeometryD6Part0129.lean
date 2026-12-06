import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part030
import Goldbach.DoubleSieve7Data150MassD6Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0129 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4792, 5058, 5232, 5580, 6484, 8854], 10⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17604⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488351366279587923937004147561929287137117826621410194906677248⟩,
  ⟨⟨⟨![2962, 3018, 3102, 3270, 3904, 5344], 6⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488376474686529470660059490719622117802782236038684451417358336⟩]

theorem w150D6Packet0129_fast : w150D6Packet0129.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0129_checked : w150D6Packet0129.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0129_fast

theorem w150D6Packet0129_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0129) 32651735040000000000000 1525536115200 = true := by decide +kernel

def w150D6Packet0130 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7262, 7400, 7892, 8576, 9645, 13225], 15⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 7], ![0, 1, 2, 6, 3, 4], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 9, 10, 2, 6, 7], ![0, 9, 10, 11, 2, 6], ![0, 9, 10, 11, 12, 2], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 7], ![0, 10, 2, 6, 3, 4], ![0, 10, 13, 2, 3, 5], ![0, 10, 13, 2, 6, 3], ![0, 10, 13, 14, 2, 5], ![0, 10, 11, 14, 12, 2], ![0, 10, 11, 13, 2, 6], ![0, 10, 11, 13, 14, 2]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨50304, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 50304⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨18312, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [5, 9], [6, 7, 10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 15], [7, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨256, 0⟩, ⟨16, 0⟩, ⟨240, 0⟩, ⟨256, 0⟩, ⟨45, 0⟩], ⟨432132, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨13, 0⟩, ⟨240, 0⟩, ⟨253, 0⟩, ⟨0, 0⟩], ⟨377196, 0⟩⟩, [8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨120, 0⟩, ⟨0, 120⟩, ⟨104, 0⟩, ⟨120, 0⟩, ⟨0, 91⟩], ⟨64932, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 13⟩], ⟨9276, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨30, 0⟩], ⟨36624, 0⟩⟩, [14], [15, 16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 11, 11, 11], [7, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [9, 12, 13, 13, 13], [12, 13, 13, 13], [13, 13, 13], [14, 14], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949631768523176368118657038843996486487275873245971674562560⟩]

theorem w150D6Packet0130_fast : w150D6Packet0130.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0130_checked : w150D6Packet0130.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0130_fast

theorem w150D6Packet0130_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0130) 32651735040000000000000 1889385847200 = true := by decide +kernel


end Goldbach.DS7.Finite
