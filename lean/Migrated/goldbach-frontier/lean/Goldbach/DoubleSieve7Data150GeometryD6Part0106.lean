import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0106 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5085, 5184, 6550, 6808, 6937, 9036], 11⟩, [⟨![456, 456, 634, 634, 634, 786], 1⟩, ⟨![456, 456, 600, 600, 600, 888], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨64, 0⟩], ⟨103572, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨30, 0⟩], ⟨103572, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨34524, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨17262, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140464608594349693545186699115357180176964387343408562176⟩,
  ⟨⟨⟨![4638, 4794, 5606, 5978, 6164, 8820], 10⟩, [⟨![456, 456, 596, 596, 596, 900], 1⟩, ⟨![456, 456, 600, 600, 600, 888], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 13⟩], ⟨0, 24084⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 24084⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8028⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8028⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140464608594349867769757913598743156571309826096691675136⟩]

theorem w150D6Packet0106_fast : w150D6Packet0106.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0106_checked : w150D6Packet0106.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0106_fast

theorem w150D6Packet0106_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0106) 32651735040000000000000 2419050833100 = true := by decide +kernel

def w150D6Packet0107 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5147, 5246, 6512, 6770, 6961, 8964], 11⟩, [⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 25⟩, ⟨0, 25⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 12⟩], ⟨0, 15900⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨0, 12⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩], ⟨12516, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 2⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 2⟩], ⟨6258, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140440663351523664031774849943057961318336827414269657088⟩]

theorem w150D6Packet0107_fast : w150D6Packet0107.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0107_checked : w150D6Packet0107.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0107_fast

theorem w150D6Packet0107_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0107) 32651735040000000000000 445324740300 = true := by decide +kernel

def w150D6Packet0108 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6636, 6870, 7710, 8238, 8637, 12309], 14⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 10, 9, 3, 4, 5], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 12, 2, 7], ![0, 10, 11, 12, 13, 2], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩], ⟨0, 26892⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩], ⟨80676, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6516, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩], ⟨0, 26892⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 7⟩, ⟨0, 13⟩], ⟨0, 13968⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 32⟩, ⟨0, 38⟩], ⟨0, 81468⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 42⟩], ⟨0, 63612⟩⟩, [5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 22320⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨22320, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 112⟩, ⟨0, 112⟩, ⟨0, 85⟩, ⟨0, 75⟩, ⟨0, 224⟩], ⟨0, 339264⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 214⟩, ⟨0, 85⟩, ⟨0, 75⟩, ⟨0, 224⟩], ⟨0, 339264⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7], [8, 8, 9, 9, 9], [10, 9, 9, 9], [9, 9, 9], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140440663351523838256346064426443937712682266167552770048⟩]

theorem w150D6Packet0108_fast : w150D6Packet0108.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0108_checked : w150D6Packet0108.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0108_fast

theorem w150D6Packet0108_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0108) 32651735040000000000000 1757188015200 = true := by decide +kernel


end Goldbach.DS7.Finite
