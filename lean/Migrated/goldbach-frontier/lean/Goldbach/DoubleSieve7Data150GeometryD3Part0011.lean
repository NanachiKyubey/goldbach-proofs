import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0011 : List (ChamberPacket 2) := [
  ⟨⟨⟨![5082, 7674, 8844], 6⟩, [⟨![900, 1200, 1500], 1⟩, ⟨![828, 1200, 1572], 1⟩, ⟨![786, 1242, 1572], 1⟩, ⟨![786, 1350, 1464], 1⟩, ⟨![882, 1350, 1368], 1⟩, ⟨![900, 1332, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4], ![0, 5, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨19, 0⟩], ⟨29100, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨37, 0⟩], ⟨66900, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨2100, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨19, 0⟩], ⟨45300, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨19, 0⟩], ⟨59700, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨3, 0⟩], ⟨26100, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨274, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨275, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨276, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨277, by decide⟩],
    9903501429428233823445255936⟩,
  ⟨⟨⟨![2400, 3642, 4758], 3⟩, [⟨![786, 1200, 1614], 1⟩, ⟨![828, 1200, 1572], 1⟩, ⟨![786, 1242, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨278, by decide⟩],
    9903501429428233806265389824⟩,
  ⟨⟨⟨![2646, 4068, 4086], 3⟩, [⟨![900, 1350, 1350], 1⟩, ⟨![864, 1368, 1368], 1⟩, ⟨![882, 1350, 1368], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨279, by decide⟩],
    9903501427122390848591300352⟩,
  ⟨⟨⟨![3318, 5436, 5646], 4⟩, [⟨![786, 1350, 1464], 1⟩, ⟨![864, 1368, 1368], 1⟩, ⟨![882, 1350, 1368], 1⟩, ⟨![786, 1368, 1446], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨0, 3⟩, ⟨13, 0⟩], ⟨15192, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨280, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨281, by decide⟩],
    9903501427122390814231561984⟩,
  ⟨⟨⟨![2436, 4143, 4221], 3⟩, [⟨![786, 1407, 1407], 1⟩, ⟨![864, 1368, 1368], 1⟩, ⟨![786, 1368, 1446], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨282, by decide⟩],
    9903501425969469309624715008⟩,
  ⟨⟨⟨![2712, 2724, 5364], 3⟩, [⟨![900, 900, 1800], 1⟩, ⟨![912, 912, 1776], 1⟩, ⟨![900, 912, 1788], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨283, by decide⟩],
    4951741415248979261812314880⟩,
  ⟨⟨⟨![2724, 3030, 5046], 3⟩, [⟨![912, 1014, 1674], 1⟩, ⟨![900, 1014, 1686], 1⟩, ⟨![912, 1002, 1686], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨284, by decide⟩],
    4951741341462002974490301184⟩,
  ⟨⟨⟨![3624, 3918, 6858], 4⟩, [⟨![900, 1014, 1686], 1⟩, ⟨![912, 945, 1743], 1⟩, ⟨![900, 957, 1743], 1⟩, ⟨![912, 1002, 1686], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨23, 0⟩, ⟨4, 0⟩], ⟨24756, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨285, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨286, by decide⟩],
    4951741341462002970195333888⟩,
  ⟨⟨⟨![3624, 3738, 7038], 4⟩, [⟨![912, 945, 1743], 1⟩, ⟨![900, 957, 1743], 1⟩, ⟨![900, 924, 1776], 1⟩, ⟨![912, 912, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 4⟩], ⟨2604, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨287, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨288, by decide⟩],
    4951741341462002968047850240⟩,
  ⟨⟨⟨![2712, 2748, 5340], 3⟩, [⟨![900, 912, 1788], 1⟩, ⟨![912, 912, 1776], 1⟩, ⟨![900, 924, 1776], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨289, by decide⟩],
    4951741341462002966974108416⟩,
  ⟨⟨⟨![3624, 4362, 6414], 4⟩, [⟨![900, 1116, 1584], 1⟩, ⟨![912, 1116, 1572], 1⟩, ⟨![912, 1059, 1629], 1⟩, ⟨![900, 1071, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 21564⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨290, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨291, by decide⟩],
    4951741304568514835661132544⟩,
  ⟨⟨⟨![3624, 4158, 6618], 4⟩, [⟨![900, 1014, 1686], 1⟩, ⟨![912, 1014, 1674], 1⟩, ⟨![912, 1059, 1629], 1⟩, ⟨![900, 1071, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 9444⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨292, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨293, by decide⟩],
    4951741304568514827071197952⟩,
  ⟨⟨⟨![2724, 3372, 4704], 3⟩, [⟨![912, 1128, 1560], 1⟩, ⟨![912, 1116, 1572], 1⟩, ⟨![900, 1128, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨294, by decide⟩],
    4951741286121770779130922752⟩,
  ⟨⟨⟨![2712, 3360, 4728], 3⟩, [⟨![900, 1116, 1584], 1⟩, ⟨![912, 1116, 1572], 1⟩, ⟨![900, 1128, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨295, by decide⟩],
    4951741286121770761951056640⟩,
  ⟨⟨⟨![3624, 4656, 6120], 4⟩, [⟨![900, 1128, 1572], 1⟩, ⟨![912, 1128, 1560], 1⟩, ⟨![912, 1200, 1488], 1⟩, ⟨![900, 1200, 1500], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 6⟩, ⟨1, 0⟩], ⟨0, 4272⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨296, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨297, by decide⟩],
    4951741276898398742276146944⟩,
  ⟨⟨⟨![2724, 4032, 4044], 3⟩, [⟨![912, 1344, 1344], 1⟩, ⟨![900, 1350, 1350], 1⟩, ⟨![912, 1338, 1350], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨298, by decide⟩],
    4951741272286712826927974144⟩]

theorem w150D3Packet0011_checked : w150D3Packet0011.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0011_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0011) 51840000 95004 = true := by decide +kernel


end Goldbach.DS7.Finite
