import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part037
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0148 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3012, 3036, 3408, 3696, 3720, 4728], 6⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722005001921163633749438428356000921776506199199961480227019787199290611604022886400⟩]

theorem w150D6Packet0148_fast : w150D6Packet0148.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0148_checked : w150D6Packet0148.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0148_fast

theorem w150D6Packet0148_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0148) 32651735040000000000000 447897600 = true := by decide +kernel

def w150D6Packet0149 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7821, 7956, 8289, 8972, 9078, 11884], 15⟩, [⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 10, 6, 3, 4, 5], ![0, 10, 6, 7, 4, 5], ![0, 10, 6, 7, 8, 5], ![0, 10, 9, 3, 4, 5], ![0, 10, 11, 7, 4, 5], ![0, 10, 11, 7, 8, 5], ![0, 10, 11, 9, 4, 5], ![0, 10, 11, 12, 8, 5], ![0, 10, 11, 12, 9, 5], ![0, 10, 11, 12, 13, 8]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 63⟩, ⟨0, 29⟩], ⟨0, 129444⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15828⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 46⟩, ⟨0, 46⟩], ⟨0, 129444⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22572⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 31656⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 45144⟩⟩, [8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16182, 0⟩⟩, [9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨13950, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨32364, 0⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨51, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨27900, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 1, 6, 6, 6, 6, 6, 6], [4, 1, 6, 6, 6, 6, 6, 6], [1, 6, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7, 7], [4, 8, 9, 9, 9], [8, 9, 9, 9], [10, 10, 10], [11, 12], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558722005001921163633749438428356000921776506373424532694710405763593636050357305999360⟩]

theorem w150D6Packet0149_fast : w150D6Packet0149.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0149_checked : w150D6Packet0149.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0149_fast

theorem w150D6Packet0149_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0149) 32651735040000000000000 162109228500 = true := by decide +kernel

def w150D6Packet0150 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3292, 3332, 3380, 3416, 3440, 4740], 6⟩, [⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163418069865091150882564440385677267487305613250383269056201528424005632⟩,
  ⟨⟨⟨![3316, 3332, 3388, 3400, 3424, 4740], 6⟩, [⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558722005001921159967196691695868988847062454538754761080058764298075778620266312105984⟩,
  ⟨⟨⟨![5596, 5612, 5620, 5632, 5656, 7884], 10⟩, [⟨![2814, 2814, 2814, 2814, 2814, 3930], 5⟩, ⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722005001920276543664302503704197198312083079496847338110326488596717817165665796096⟩]

theorem w150D6Packet0150_fast : w150D6Packet0150.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0150_checked : w150D6Packet0150.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0150_fast

theorem w150D6Packet0150_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0150) 32651735040000000000000 1672151040 = true := by decide +kernel


end Goldbach.DS7.Finite
