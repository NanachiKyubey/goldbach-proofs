import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0023 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4688, 5392, 6736, 11984], 8⟩, [⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34932, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 62112⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨116472, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨109, by decide⟩],
    22835960531177526327903867453364654157105987584⟩,
  ⟨⟨⟨![3982, 5392, 6622, 12804], 8⟩, [⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨33792, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨61, 0⟩, ⟨4, 0⟩], ⟨46416, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨3355, 0⟩, ⟨220, 0⟩], ⟨2500896, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨115, by decide⟩],
    22835960531177526327903867379577677862469107712⟩,
  ⟨⟨⟨![2846, 4044, 4826, 9884], 6⟩, [⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 676, 786, 1682], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 30648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 33792⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨118, by decide⟩],
    22835960531177526327903867342684189715050004480⟩,
  ⟨⟨⟨![4588, 4720, 6348, 9544], 7⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 2, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 5580⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1560, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7608, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩], ⟨13692, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨121, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨123, by decide⟩],
    22835960531177525694078567486823905981251977216⟩,
  ⟨⟨⟨![4432, 5392, 7248, 11728], 8⟩, [⟨![456, 672, 900, 1572], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![456, 676, 900, 1568], 1⟩, ⟨![456, 676, 912, 1556], 1⟩, ⟨![456, 672, 912, 1560], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨50, 0⟩, ⟨0, 1⟩], ⟨32244, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨16, 0⟩], ⟨13272, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 40932⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 31128⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨3, by decide⟩],
    22835960531177525694078567339249953391575564288⟩,
  ⟨⟨⟨![3764, 4044, 5888, 7904], 6⟩, [⟨![660, 672, 1014, 1254], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 1⟩], ⟨0, 18474⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨6, by decide⟩],
    22835960531177525377165917724914460511551160320⟩,
  ⟨⟨⟨![4816, 5392, 7704, 10888], 8⟩, [⟨![648, 672, 912, 1368], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 24696⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨43, 0⟩], ⟨106536, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨12, by decide⟩],
    22835960531177525377165917429766555607076175872⟩]

theorem w150D4Packet0023_checked : w150D4Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0023) 1679616000000 4539840 = true := by decide +kernel

def w150D4Packet0024 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4880, 5392, 7712, 10816], 8⟩, [⟨![660, 672, 918, 1350], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35592⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨26166, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 114090⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 24⟩, ⟨1, 0⟩], ⟨0, 15210⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨18, by decide⟩],
    22835960531177525377165917429766555332198334464⟩,
  ⟨⟨⟨![4204, 5392, 7704, 11500], 8⟩, [⟨![456, 672, 912, 1560], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![456, 676, 912, 1556], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨47, 0⟩, ⟨0, 1⟩], ⟨30216, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 5496⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 15960⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27984⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨24, by decide⟩],
    22835960531177525377165917282192603017399762944⟩,
  ⟨⟨⟨![3860, 4044, 6596, 7100], 6⟩, [⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10512⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨27, by decide⟩],
    22835960531177525218709593286681595683168911360⟩,
  ⟨⟨⟨![5904, 6740, 10652, 12704], 10⟩, [⟨![660, 672, 1014, 1254], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨25, 0⟩, ⟨1, 0⟩], ⟨18474, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨33, 0⟩], ⟨56106, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2346, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨101, 0⟩], ⟨136074, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1674, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 25⟩, ⟨2, 0⟩], ⟨0, 13452⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨60024, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨1309, 0⟩, ⟨16, 0⟩], ⟨918312, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨8, 0⟩], ⟨30756, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨36, by decide⟩],
    22835960531177525218709592696385785324463259648⟩,
  ⟨⟨⟨![4028, 5392, 8492, 10888], 8⟩, [⟨![456, 672, 1104, 1368], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 25608⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨110184, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨42, by decide⟩],
    22835960531177525218709592401237880419988275200⟩,
  ⟨⟨⟨![4072, 5392, 8520, 10816], 8⟩, [⟨![564, 672, 1014, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨34, 0⟩, ⟨51, 0⟩, ⟨36, 0⟩], ⟨89952, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨18, 0⟩], ⟨27840, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨52, 0⟩], ⟨115764, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨48, by decide⟩],
    22835960531177525218709592401237880145110433792⟩,
  ⟨⟨⟨![2912, 4044, 6260, 8384], 6⟩, [⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 25956⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27984, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨51, by decide⟩],
    22835960531177525218709592253663927830311862272⟩]

theorem w150D4Packet0024_checked : w150D4Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0024) 1679616000000 5095488 = true := by decide +kernel


end Goldbach.DS7.Finite
