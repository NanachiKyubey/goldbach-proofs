import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0056 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8658, 9438, 10389, 11124, 11334, 13857], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 4], ![0, 6, 8, 7, 1, 2], ![0, 6, 8, 9, 10, 7], ![0, 6, 8, 9, 7, 2], ![0, 11, 8, 7, 1, 2], ![0, 11, 8, 9, 10, 7], ![0, 11, 8, 9, 7, 2], ![0, 11, 12, 13, 10, 7], ![0, 11, 12, 9, 10, 7], ![0, 11, 12, 9, 7, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63612⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 103788⟩⟩, [1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 23436⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨23436, 0⟩⟩, [4, 7, 10], [5, 8, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 37584⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨37584, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4, 4], [6, 6, 4, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 6, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [9, 9], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287675820837258704478822617500563286298149781504⟩]

theorem w150D6Packet0056_fast : w150D6Packet0056.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0056_checked : w150D6Packet0056.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0056_fast

theorem w150D6Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0056) 32651735040000000000000 738547363080 = true := by decide +kernel

def w150D6Packet0057 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8397, 9147, 9525, 10386, 10518, 13227], 17⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 9], ![0, 1, 6, 7, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 11, 1, 6, 8, 9]], [
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨25, 0⟩], ⟨45144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨45144, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 13950⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8220, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 0, 0, 0, 1, 2], [3, 3, 3, 1, 2], [4, 5, 1, 2], [6, 1, 2], [1, 2], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287675995061829918962208593894908725051432894464⟩]

theorem w150D6Packet0057_fast : w150D6Packet0057.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0057_checked : w150D6Packet0057.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0057_fast

theorem w150D6Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0057) 32651735040000000000000 199645500060 = true := by decide +kernel

def w150D6Packet0058 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6616, 8145, 8497, 8673, 8905, 9564], 14⟩, [⟨![456, 617, 617, 617, 617, 676], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩], ⟨134316, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨134316, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨134316, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨44772, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748697820515441255145720856431573848021554184856690832573464576⟩,
  ⟨⟨⟨![2796, 3420, 3600, 3690, 3840, 4254], 6⟩, [⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718912028507248528010420263354386389558572561387749376⟩]

theorem w150D6Packet0058_fast : w150D6Packet0058.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0058_checked : w150D6Packet0058.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0058_fast

theorem w150D6Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0058) 32651735040000000000000 1421105964800 = true := by decide +kernel


end Goldbach.DS7.Finite
