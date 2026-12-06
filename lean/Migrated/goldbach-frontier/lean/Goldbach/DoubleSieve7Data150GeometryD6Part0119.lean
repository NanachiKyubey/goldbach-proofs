import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part027
import Goldbach.DoubleSieve7Data150MassD6Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0119 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7544, 8168, 8564, 9577, 9904, 13843], 16⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 10, 9, 11], ![0, 6, 7, 10, 8, 9], ![0, 6, 1, 3, 4, 5], ![0, 6, 12, 7, 10, 11], ![0, 13, 7, 3, 4, 5], ![0, 13, 7, 8, 4, 5], ![0, 13, 7, 8, 9, 5], ![0, 13, 7, 10, 9, 11], ![0, 13, 7, 10, 8, 9], ![0, 13, 2, 3, 4, 5], ![0, 13, 14, 10, 9, 11], ![0, 13, 14, 10, 8, 9], ![0, 13, 14, 9, 11, 15]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 20484⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [0], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 168⟩, ⟨0, 120⟩, ⟨0, 320⟩, ⟨17, 0⟩], ⟨0, 338148⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 168⟩, ⟨0, 193⟩, ⟨0, 17⟩], ⟨0, 234360⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨17, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [1, 2, 3, 4, 5], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 40⟩, ⟨0, 24⟩, ⟨0, 64⟩, ⟨0, 3⟩], ⟨0, 74772⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 1⟩], ⟨0, 10044⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨36828, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 34⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82584⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 33⟩, ⟨0, 15⟩, ⟨0, 50⟩, ⟨2, 0⟩], ⟨0, 60588⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 56700⟩⟩, [8], [11, 12]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨15, 0⟩, ⟨50, 0⟩, ⟨16, 0⟩], ⟨80676, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [8, 9, 10, 11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 125⟩, ⟨0, 51⟩, ⟨0, 170⟩, ⟨0, 6⟩], ⟨0, 220284⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 2⟩], ⟨0, 43668⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩], ⟨60408, 0⟩⟩, [11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 7632⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 58176⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 12, 12, 13, 14, 14, 14], [15, 16, 16, 13, 14, 14, 14], [16, 16, 13, 14, 14, 14], [17, 13, 14, 14, 14], [13, 14, 14, 14], [18, 18, 18], [17, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250104841840203456208253257056506307362129270798964513308672⟩]

theorem w150D6Packet0119_fast : w150D6Packet0119.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0119_checked : w150D6Packet0119.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0119_fast

theorem w150D6Packet0119_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0119) 32651735040000000000000 2599455369600 = true := by decide +kernel

def w150D6Packet0120 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6293, 6632, 7676, 7787, 8098, 10314], 13⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 6, 7, 8, 4], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 2, 4, 5], ![0, 9, 10, 11, 8, 4], ![0, 9, 10, 7, 8, 4], ![0, 9, 10, 7, 4, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18936, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1, 4, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨42372, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 30⟩], ⟨0, 70272⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [5, 5], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317181891536702262273778173613635280099782239935344410624⟩]

theorem w150D6Packet0120_fast : w150D6Packet0120.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0120_checked : w150D6Packet0120.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0120_fast

theorem w150D6Packet0120_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0120) 32651735040000000000000 130796742600 = true := by decide +kernel


end Goldbach.DS7.Finite
