import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0133 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4706, 4874, 5753, 6011, 6538, 8118], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨46674, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094127414451254163608735728900212280333257577544875709038592⟩]

theorem w150D6Packet0133_fast : w150D6Packet0133.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0133_checked : w150D6Packet0133.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0133_fast

theorem w150D6Packet0133_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0133) 32651735040000000000000 954612961200 = true := by decide +kernel

def w150D6Packet0134 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7515, 7731, 8574, 9462, 10449, 13869], 16⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 9, 10, 11], ![0, 6, 7, 9, 11, 12], ![0, 6, 13, 7, 8, 9], ![0, 6, 13, 7, 9, 12], ![0, 6, 13, 14, 9, 12], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 7, 8, 9, 10], ![0, 15, 7, 9, 10, 11], ![0, 15, 7, 9, 11, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 15⟩], ⟨0, 27240⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 54480⟩⟩, [2, 4, 12], [3, 5, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 30⟩], ⟨0, 54480⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 272⟩], ⟨0, 436152⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩], ⟨25656, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [7, 8, 9], [11, 12, 13]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨128, 0⟩], ⟨0, 172152⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [11], [12, 13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 6, 4, 4, 4, 4, 4, 4, 4], [6, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 9, 9, 9], [10, 8, 9, 9, 9], [8, 9, 9, 9], [0, 0, 0], [11, 11], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094127414451254163782960300114695666309651922983628992151552⟩]

theorem w150D6Packet0134_fast : w150D6Packet0134.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0134_checked : w150D6Packet0134.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0134_fast

theorem w150D6Packet0134_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0134) 32651735040000000000000 1419172293600 = true := by decide +kernel

def w150D6Packet0135 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6791, 7013, 7919, 8438, 9067, 11172], 14⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 5, 6], ![0, 1, 7, 2, 4, 5], ![0, 1, 7, 8, 9, 6], ![0, 1, 7, 8, 4, 6], ![0, 1, 7, 4, 5, 6], ![0, 10, 1, 8, 9, 6], ![0, 10, 1, 8, 4, 6], ![0, 10, 1, 3, 4, 6], ![0, 10, 11, 8, 9, 6], ![0, 10, 11, 8, 4, 6], ![0, 10, 11, 12, 9, 6], ![0, 10, 3, 4, 5, 6], ![0, 10, 11, 4, 5, 6], ![0, 10, 11, 13, 5, 6], ![0, 10, 11, 13, 12, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨21, 0⟩], ⟨19752, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨36768, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28680, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨208, 0⟩, ⟨19, 0⟩, ⟨0, 45⟩, ⟨0, 117⟩], ⟨116376, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨65448, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩], ⟨56520, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [3, 6, 9], [4, 7, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨46674, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [7, 8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [7, 8, 9, 9, 9, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10], [7, 11, 10, 10, 10, 10], [11, 10, 10, 10, 10], [10, 10, 10, 10], [12, 12, 12], [13, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250092581875876528923161819065805718912265975447233761378304⟩]

theorem w150D6Packet0135_fast : w150D6Packet0135.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0135_checked : w150D6Packet0135.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0135_fast

theorem w150D6Packet0135_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0135) 32651735040000000000000 992709189000 = true := by decide +kernel


end Goldbach.DS7.Finite
