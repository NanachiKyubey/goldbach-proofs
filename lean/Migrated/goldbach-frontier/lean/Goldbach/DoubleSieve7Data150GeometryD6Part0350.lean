import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part105
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0350 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5560, 5580, 5610, 5630, 6740, 6880], 10⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316784944921607742850353620584400419947712348160⟩,
  ⟨⟨⟨![5546, 5630, 5646, 5662, 6740, 6776], 10⟩, [⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 1, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨15, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195700643365435286919891300216983924569313185902886912⟩]

theorem w150D6Packet0350_fast : w150D6Packet0350.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0350_checked : w150D6Packet0350.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0350_fast

theorem w150D6Packet0350_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0350) 32651735040000000000000 42739200 = true := by decide +kernel

def w150D6Packet0351 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7238, 7294, 7318, 7374, 8756, 8820], 13⟩, [⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 6, 3, 5], ![0, 9, 10, 6, 5, 7], ![0, 9, 10, 11, 5, 7], ![0, 9, 12, 8, 6, 7], ![0, 9, 12, 10, 6, 7], ![0, 9, 12, 10, 11, 7], ![0, 9, 2, 6, 3, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 2, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [0, 4], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1, 5, 11], [2, 6, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [1, 2, 5, 6, 7, 11, 12], [3, 8, 9, 10, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1132, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1132⟩⟩, [5, 6, 7], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨7404, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 5, 4, 4, 4, 6, 6, 6], [5, 4, 4, 4, 6, 6, 6], [4, 4, 4, 6, 6, 6], [7, 7, 8, 8, 8], [9, 8, 8, 8], [8, 8, 8], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨29, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566368709948725727707547963730907684364177375232⟩]

theorem w150D6Packet0351_fast : w150D6Packet0351.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0351_checked : w150D6Packet0351.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0351_fast

theorem w150D6Packet0351_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0351) 32651735040000000000000 36864000 = true := by decide +kernel

def w150D6Packet0352 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 5696, 6740, 6776], 10⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 3, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨34, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703565655086102372747925475145774711611983073902592⟩]

theorem w150D6Packet0352_fast : w150D6Packet0352.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0352_checked : w150D6Packet0352.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0352_fast

theorem w150D6Packet0352_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0352) 32651735040000000000000 18432000 = true := by decide +kernel


end Goldbach.DS7.Finite
