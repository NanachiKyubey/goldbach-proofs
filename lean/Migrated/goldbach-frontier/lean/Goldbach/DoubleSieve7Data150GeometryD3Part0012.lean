import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0012 : List (ChamberPacket 2) := [
  ⟨⟨⟨![3624, 5340, 5436], 4⟩, [⟨![900, 1350, 1350], 1⟩, ⟨![912, 1338, 1350], 1⟩, ⟨![912, 1320, 1368], 1⟩, ⟨![900, 1332, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩], ⟨0, 7200⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨299, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨300, by decide⟩],
    4951741272286712758208497408⟩,
  ⟨⟨⟨![3624, 5052, 5724], 4⟩, [⟨![900, 1200, 1500], 1⟩, ⟨![912, 1200, 1488], 1⟩, ⟨![912, 1320, 1368], 1⟩, ⟨![900, 1332, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 10⟩, ⟨1, 0⟩], ⟨0, 7800⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨301, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨302, by decide⟩],
    4951741272286712723848759040⟩,
  ⟨⟨⟨![3942, 3999, 6459], 4⟩, [⟨![1014, 1014, 1572], 1⟩, ⟨![1971, 1971, 3258], 2⟩, ⟨![957, 1014, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨303, by decide⟩],
    2475861262891242433281987328⟩,
  ⟨⟨⟨![5709, 5958, 9933], 6⟩, [⟨![912, 1014, 1674], 1⟩, ⟨![912, 1002, 1686], 1⟩, ⟨![957, 957, 1686], 1⟩, ⟨![1971, 1971, 3258], 2⟩, ⟨![957, 1014, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩], ⟨32538, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1926, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨49, 0⟩], ⟨67014, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨304, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨305, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨306, by decide⟩],
    2475861262891242424692052736⟩,
  ⟨⟨⟨![4638, 4761, 8601], 5⟩, [⟨![912, 1002, 1686], 1⟩, ⟨![957, 957, 1686], 1⟩, ⟨![1857, 1857, 3486], 2⟩, ⟨![912, 945, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 11⟩], ⟨0, 55710⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨307, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨308, by decide⟩],
    2475861262891242420397085440⟩,
  ⟨⟨⟨![3681, 3714, 7005], 4⟩, [⟨![912, 912, 1776], 1⟩, ⟨![912, 945, 1743], 1⟩, ⟨![1857, 1857, 3486], 2⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨309, by decide⟩],
    2475861262891242418249601792⟩,
  ⟨⟨⟨![2940, 3246, 4614], 3⟩, [⟨![1014, 1116, 1470], 1⟩, ⟨![1014, 1014, 1572], 1⟩, ⟨![912, 1116, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨310, by decide⟩],
    2475861225997754303042750208⟩,
  ⟨⟨⟨![3795, 4203, 6402], 4⟩, [⟨![1014, 1014, 1572], 1⟩, ⟨![912, 1116, 1572], 1⟩, ⟨![912, 1059, 1629], 1⟩, ⟨![957, 1014, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩], ⟨0, 49686⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨311, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨312, by decide⟩],
    2475861225997754285862884096⟩,
  ⟨⟨⟨![2781, 3087, 4932], 3⟩, [⟨![912, 1014, 1674], 1⟩, ⟨![957, 1014, 1629], 1⟩, ⟨![912, 1059, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨313, by decide⟩],
    2475861225997754277272949504⟩,
  ⟨⟨⟨![3852, 4488, 6060], 4⟩, [⟨![912, 1116, 1572], 1⟩, ⟨![1014, 1116, 1470], 1⟩, ⟨![1014, 1128, 1458], 1⟩, ⟨![912, 1128, 1560], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩], ⟨17148, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨314, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨315, by decide⟩],
    2475861207551010229332674304⟩,
  ⟨⟨⟨![3852, 4656, 5892], 4⟩, [⟨![912, 1128, 1560], 1⟩, ⟨![1014, 1128, 1458], 1⟩, ⟨![1014, 1200, 1386], 1⟩, ⟨![912, 1200, 1488], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 12⟩, ⟨17, 0⟩], ⟨8232, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨316, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨317, by decide⟩],
    2475861198327638192477898496⟩,
  ⟨⟨⟨![3852, 5211, 5337], 4⟩, [⟨![912, 1344, 1344], 1⟩, ⟨![1014, 1293, 1293], 1⟩, ⟨![1014, 1236, 1350], 1⟩, ⟨![912, 1338, 1350], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39264⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨318, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨319, by decide⟩],
    2475861193715952277129725696⟩,
  ⟨⟨⟨![3852, 5112, 5436], 4⟩, [⟨![912, 1338, 1350], 1⟩, ⟨![1014, 1236, 1350], 1⟩, ⟨![1014, 1218, 1368], 1⟩, ⟨![912, 1320, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 40986⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨320, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨321, by decide⟩],
    2475861193715952208410248960⟩,
  ⟨⟨⟨![3852, 4938, 5610], 4⟩, [⟨![912, 1200, 1488], 1⟩, ⟨![1014, 1200, 1386], 1⟩, ⟨![1014, 1218, 1368], 1⟩, ⟨![912, 1320, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨17, 0⟩], ⟨17664, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨322, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨323, by decide⟩],
    2475861193715952174050510592⟩,
  ⟨⟨⟨![3144, 3246, 4410], 3⟩, [⟨![1014, 1014, 1572], 1⟩, ⟨![1116, 1116, 1368], 1⟩, ⟨![1014, 1116, 1470], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨324, by decide⟩],
    1237921186712374028143625984⟩,
  ⟨⟨⟨![3336, 3372, 4092], 3⟩, [⟨![1116, 1128, 1356], 1⟩, ⟨![1116, 1116, 1368], 1⟩, ⟨![1104, 1128, 1368], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨325, by decide⟩],
    1237921168265629988793288448⟩]

theorem w150D3Packet0012_checked : w150D3Packet0012.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0012_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0012) 51840000 173052 = true := by decide +kernel


end Goldbach.DS7.Finite
