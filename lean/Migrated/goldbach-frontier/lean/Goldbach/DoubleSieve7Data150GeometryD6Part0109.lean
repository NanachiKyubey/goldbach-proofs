import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part025
import Goldbach.DoubleSieve7Data150MassD6Part026
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0109 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5231, 5330, 6473, 6815, 6877, 8874], 11⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 12⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨11, 0⟩], ⟨16884, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250105608087973888978457865015536496540326734729772321996800⟩]

theorem w150D6Packet0109_fast : w150D6Packet0109.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0109_checked : w150D6Packet0109.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0109_fast

theorem w150D6Packet0109_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0109) 32651735040000000000000 209128740300 = true := by decide +kernel

def w150D6Packet0110 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7727, 8045, 8684, 9529, 9652, 13963], 16⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 11, 10], ![0, 6, 1, 3, 4, 5], ![0, 6, 12, 7, 11, 10], ![0, 6, 12, 7, 9, 10], ![0, 6, 12, 13, 9, 10], ![0, 14, 7, 3, 4, 5], ![0, 14, 7, 8, 4, 5], ![0, 14, 7, 8, 9, 10], ![0, 14, 7, 8, 9, 5], ![0, 14, 7, 8, 11, 10], ![0, 14, 2, 3, 4, 5], ![0, 14, 8, 11, 10, 15]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 20484⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 321⟩, ⟨0, 120⟩, ⟨0, 320⟩, ⟨0, 136⟩], ⟨0, 508896⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 168⟩, ⟨0, 193⟩, ⟨0, 17⟩], ⟨0, 234360⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨17, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [1, 2, 3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 269⟩, ⟨0, 280⟩, ⟨0, 280⟩, ⟨0, 304⟩], ⟨0, 651744⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 107⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 112⟩], ⟨0, 169632⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩], ⟨11160, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 34⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82584⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 51⟩, ⟨0, 15⟩, ⟨0, 50⟩, ⟨0, 16⟩], ⟨0, 80676⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 56700⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨15, 0⟩, ⟨50, 0⟩, ⟨16, 0⟩], ⟨80676, 0⟩⟩, [10, 11, 12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [10, 11, 12, 13, 14], [16]⟩,
      ⟨⟨![⟨0, 595⟩, ⟨0, 1063⟩, ⟨0, 595⟩, ⟨0, 1050⟩, ⟨0, 608⟩], ⟨0, 2128788⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 289⟩, ⟨0, 85⟩, ⟨0, 150⟩, ⟨0, 224⟩], ⟨0, 457164⟩⟩, [11], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩], ⟨45900, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 7632⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [7, 8, 9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [10, 9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 6, 6, 6, 6, 6, 6, 6], [12, 13, 6, 6, 6, 6, 6, 6, 6], [13, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6], [14, 14, 14, 15, 16, 17], [18, 19, 20, 16, 17], [21, 20, 16, 17], [20, 16, 17], [16, 17], [22], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250105608087973889152682436230019882516721080168525605109760⟩]

theorem w150D6Packet0110_fast : w150D6Packet0110.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0110_checked : w150D6Packet0110.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0110_fast

theorem w150D6Packet0110_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0110) 32651735040000000000000 1388362420800 = true := by decide +kernel

def w150D6Packet0111 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6845, 6962, 8384, 8495, 8584, 11130], 14⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 3], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 7, 3, 4]], [
      ⟨⟨![⟨30, 0⟩, ⟨0, 12⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 21⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1, 4, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 55⟩], ⟨0, 84420⟩⟩, [1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨55, 0⟩], ⟨70272, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 30⟩], ⟨0, 70272⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [5, 5], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317948139307135206702957347127210434691591609496436211712⟩]

theorem w150D6Packet0111_fast : w150D6Packet0111.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0111_checked : w150D6Packet0111.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0111_fast

theorem w150D6Packet0111_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0111) 32651735040000000000000 52143037200 = true := by decide +kernel


end Goldbach.DS7.Finite
