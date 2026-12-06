import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0008 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2843, 4195, 7362], 4⟩, [⟨![676, 1100, 1824], 1⟩, ⟨![762, 1014, 1824], 1⟩, ⟨![729, 1014, 1857], 1⟩, ⟨![676, 1067, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 86⟩, ⟨0, 53⟩], ⟨0, 116436⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨194, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨195, by decide⟩],
    19807021775993078117539197184⟩,
  ⟨⟨⟨![2081, 3095, 5624], 3⟩, [⟨![676, 1014, 1910], 1⟩, ⟨![676, 1067, 1857], 1⟩, ⟨![729, 1014, 1857], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨196, by decide⟩],
    19807021775993078117404979456⟩,
  ⟨⟨⟨![3042, 4488, 6870], 4⟩, [⟨![786, 1116, 1698], 1⟩, ⟨![786, 1128, 1686], 1⟩, ⟨![729, 1128, 1743], 1⟩, ⟨![741, 1116, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩], ⟨0, 24348⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨198, by decide⟩],
    19807021757546334047855645440⟩,
  ⟨⟨⟨![2874, 4488, 7038], 4⟩, [⟨![741, 1116, 1743], 1⟩, ⟨![729, 1128, 1743], 1⟩, ⟨![696, 1128, 1776], 1⟩, ⟨![708, 1116, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 19704⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨200, by decide⟩],
    19807021757546334045708161792⟩,
  ⟨⟨⟨![3440, 5612, 8948], 5⟩, [⟨![676, 1128, 1796], 1⟩, ⟨![676, 1124, 1800], 1⟩, ⟨![684, 1116, 1800], 1⟩, ⟨![708, 1116, 1776], 1⟩, ⟨![696, 1128, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩], ⟨4284, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩], ⟨11052, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨203, by decide⟩],
    19807021757546334044634419968⟩,
  ⟨⟨⟨![2036, 3356, 5408], 3⟩, [⟨![676, 1116, 1808], 1⟩, ⟨![676, 1124, 1800], 1⟩, ⟨![684, 1116, 1800], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨204, by decide⟩],
    19807021757546334044097556736⟩,
  ⟨⟨⟨![2343, 3585, 4872], 3⟩, [⟨![786, 1200, 1614], 1⟩, ⟨![786, 1185, 1629], 1⟩, ⟨![771, 1200, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨205, by decide⟩],
    19807021748322962023885771520⟩,
  ⟨⟨⟨![3057, 4713, 6630], 4⟩, [⟨![786, 1185, 1629], 1⟩, ⟨![771, 1200, 1629], 1⟩, ⟨![714, 1200, 1686], 1⟩, ⟨![786, 1128, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 24⟩], ⟨0, 32370⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨206, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨207, by decide⟩],
    19807021748322962015295836928⟩,
  ⟨⟨⟨![3581, 5837, 8582], 5⟩, [⟨![676, 1200, 1724], 1⟩, ⟨![676, 1181, 1743], 1⟩, ⟨![729, 1128, 1743], 1⟩, ⟨![786, 1128, 1686], 1⟩, ⟨![714, 1200, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨72, 0⟩, ⟨53, 0⟩], ⟨112272, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1876, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨55, 0⟩], ⟨90336, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨208, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨209, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨210, by decide⟩],
    19807021748322962011000869632⟩,
  ⟨⟨⟨![2777, 4585, 7038], 4⟩, [⟨![676, 1181, 1743], 1⟩, ⟨![729, 1128, 1743], 1⟩, ⟨![696, 1128, 1776], 1⟩, ⟨![676, 1148, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 53⟩, ⟨0, 20⟩], ⟨0, 59448⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨212, by decide⟩],
    19807021748322962008853385984⟩,
  ⟨⟨⟨![2048, 3404, 5348], 3⟩, [⟨![676, 1128, 1796], 1⟩, ⟨![676, 1148, 1776], 1⟩, ⟨![696, 1128, 1776], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨213, by decide⟩],
    19807021748322962007779644160⟩,
  ⟨⟨⟨![2250, 3942, 4608], 3⟩, [⟨![786, 1350, 1464], 1⟩, ⟨![786, 1242, 1572], 1⟩, ⟨![678, 1350, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨214, by decide⟩],
    19807021743711276022638249728⟩,
  ⟨⟨⟨![4373, 7637, 9590], 6⟩, [⟨![786, 1200, 1614], 1⟩, ⟨![771, 1200, 1629], 1⟩, ⟨![676, 1295, 1629], 1⟩, ⟨![676, 1350, 1574], 1⟩, ⟨![678, 1350, 1572], 1⟩, ⟨![786, 1242, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4], ![0, 5, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨22, 0⟩], ⟨41334, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩], ⟨21060, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1986, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩], ⟨24990, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨55, 0⟩], ⟨125736, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨18, 0⟩], ⟨41250, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨215, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨216, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨217, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨218, by decide⟩],
    19807021743711276005458383616⟩,
  ⟨⟨⟨![2837, 4933, 6630], 4⟩, [⟨![771, 1200, 1629], 1⟩, ⟨![676, 1295, 1629], 1⟩, ⟨![676, 1238, 1686], 1⟩, ⟨![714, 1200, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 7542⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨219, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨220, by decide⟩],
    19807021743711275996868449024⟩,
  ⟨⟨⟨![2066, 3638, 5096], 3⟩, [⟨![676, 1200, 1724], 1⟩, ⟨![714, 1200, 1686], 1⟩, ⟨![676, 1238, 1686], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨221, by decide⟩],
    19807021743711275992573481728⟩]

theorem w150D3Packet0008_checked : w150D3Packet0008.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0008_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0008) 51840000 117752 = true := by decide +kernel


end Goldbach.DS7.Finite
