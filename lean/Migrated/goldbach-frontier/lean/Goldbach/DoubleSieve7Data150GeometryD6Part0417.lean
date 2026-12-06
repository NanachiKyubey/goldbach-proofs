import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part123
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0417 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8684, 8724, 9720, 10320, 11516, 12236], 17⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 8, 6, 4], ![0, 1, 9, 2, 6, 7], ![0, 1, 9, 2, 8, 6], ![0, 1, 9, 6, 7, 10], ![0, 11, 9, 2, 6, 7], ![0, 11, 9, 2, 8, 6], ![0, 11, 9, 6, 7, 10], ![0, 11, 12, 6, 7, 10]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 893⟩, ⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 215088⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 50628⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [4, 5, 7, 8], [6, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 3, 3, 3, 3], [4, 5, 2, 2, 2, 3, 3, 3, 3], [5, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [6, 7, 3, 3, 3, 3], [7, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212434011090239850048171348528604008010217406070784⟩]

theorem w150D6Packet0417_fast : w150D6Packet0417.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0417_checked : w150D6Packet0417.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0417_fast

theorem w150D6Packet0417_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0417) 32651735040000000000000 15042969600 = true := by decide +kernel

def w150D6Packet0418 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7470, 7502, 7534, 8170, 9480, 10244], 14⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212434011264464421262654734504998353448970689183744⟩]

theorem w150D6Packet0418_fast : w150D6Packet0418.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0418_checked : w150D6Packet0418.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0418_fast

theorem w150D6Packet0418_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0418) 32651735040000000000000 305971200 = true := by decide +kernel

def w150D6Packet0419 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5880, 6360, 7128, 7536, 8136, 8160], 12⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 1, 4, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 8, 3, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 123540⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 123540⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [0, 1, 2, 7, 8], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 89064⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997852174842517930601763955880297493003296480644038656⟩]

theorem w150D6Packet0419_fast : w150D6Packet0419.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0419_checked : w150D6Packet0419.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0419_fast

theorem w150D6Packet0419_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0419) 32651735040000000000000 21242880000 = true := by decide +kernel


end Goldbach.DS7.Finite
