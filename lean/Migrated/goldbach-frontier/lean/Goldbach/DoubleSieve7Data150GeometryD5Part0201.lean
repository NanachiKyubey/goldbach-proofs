import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0201 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3668, 5300, 5320, 5392, 9120], 8⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨61, by decide⟩],
    14134775043854947337152215486709196325578195430102032486343468628330938368⟩,
  ⟨⟨⟨![5706, 5976, 6012, 6840, 7866], 9⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨2892, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨67, by decide⟩],
    14134775043854947337152168718657476856900784044195149009339475310466301952⟩,
  ⟨⟨⟨![4968, 5304, 5328, 5976, 7224], 8⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 23880⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23880⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33780, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨71, by decide⟩],
    14134775043854947337152168718657128407757057003208562513741465179817771008⟩,
  ⟨⟨⟨![4944, 5304, 5352, 5952, 7248], 8⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨28848, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨7416, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨75, by decide⟩],
    14134775043854947337152168718657128407757057003208638071605186696094679040⟩]

theorem w150D5Packet0201_fast : w150D5Packet0201.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0201_checked : w150D5Packet0201.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0201_fast

theorem w150D5Packet0201_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0201) 96745881600000000 153928704 = true := by decide +kernel

def w150D5Packet0202 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4920, 5328, 5352, 5928, 7272], 8⟩, [⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨32904, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 7416⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨79, by decide⟩],
    14134775043854947337152168718657128407757057003208638366751965975540662272⟩,
  ⟨⟨⟨![6768, 7968, 8016, 8892, 11556], 12⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 8, 6, 5, 4], ![0, 8, 11, 6, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 5376⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16596⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨858, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1902⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5376, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 26958⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 281⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨0, 189024⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 1, 1, 1], [4, 4, 5, 5, 1, 1, 1], [5, 6, 6, 1, 1, 1], [6, 6, 1, 1, 1], [7, 1, 1, 1], [1, 1, 1], [8, 8], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨4, by decide⟩],
    14134775043854947337152168718656954183185193482715345118952960910216396800⟩]

theorem w150D5Packet0202_fast : w150D5Packet0202.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0202_checked : w150D5Packet0202.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0202_fast

theorem w150D5Packet0202_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0202) 96745881600000000 395642880 = true := by decide +kernel


end Goldbach.DS7.Finite
