import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0019 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3630, 4008, 5778, 8184], 6⟩, [⟨![648, 672, 912, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨24696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 13248⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨58, by decide⟩],
    22835960701318708837635149161453859322960281600⟩,
  ⟨⟨⟨![4896, 5328, 7728, 10848], 8⟩, [⟨![660, 660, 930, 1350], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 3, 4], ![0, 7, 6, 4]], [
      ⟨⟨![⟨28, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨83760, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25050, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 37590⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨1, 0⟩], ⟨0, 3690⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨64, by decide⟩],
    22835960701318708837635149161453859048082440192⟩,
  ⟨⟨⟨![4236, 5328, 7704, 11532], 8⟩, [⟨![456, 660, 912, 1572], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![456, 672, 912, 1560], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 660, 1014, 1470], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9396⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨16, 0⟩, ⟨0, 1⟩], ⟨9192, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 204⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 5928⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8988⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨70, by decide⟩],
    22835960701318708837635149013879906733283868672⟩,
  ⟨⟨⟨![3876, 3996, 6612, 7116], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4416⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3300⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨73, by decide⟩],
    22835960701318708679178825018368899399053017088⟩,
  ⟨⟨⟨![5952, 6660, 10668, 12720], 10⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9192⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩], ⟨6954, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩], ⟨53874, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2334, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨44682, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1674, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨2, 0⟩], ⟨0, 2592⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨19332, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨459, 0⟩, ⟨12, 0⟩], ⟨337548, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨28524, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3300⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨82, by decide⟩],
    22835960701318708679178824428073089040347365376⟩,
  ⟨⟨⟨![3030, 4008, 6378, 8184], 6⟩, [⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25608, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨85, by decide⟩],
    22835960701318708679178824132925184135872380928⟩,
  ⟨⟨⟨![4104, 5328, 8520, 10848], 8⟩, [⟨![576, 660, 1014, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 1, 2], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨9192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩], ⟨30072, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9192⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨3, by decide⟩],
    22835960701318708679178824132925183860994539520⟩]

theorem w150D4Packet0019_checked : w150D4Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0019) 1679616000000 14232672 = true := by decide +kernel

def w150D4Packet0020 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2928, 3996, 6276, 8400], 6⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6960⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨8988, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨6, by decide⟩],
    22835960701318708679178823985351231546195968000⟩,
  ⟨⟨⟨![5088, 5328, 8976, 9408], 8⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 660, 1128, 1152], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4416, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5784, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 6240⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨12, by decide⟩],
    22835960701318708599950662504104553009416044544⟩,
  ⟨⟨⟨![5214, 6666, 11226, 12894], 10⟩, [⟨![456, 672, 1128, 1344], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 2, 5], ![0, 6, 1, 4], ![0, 6, 7, 4], ![0, 6, 1, 5], ![0, 6, 8, 5], ![0, 6, 7, 9], ![0, 6, 8, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4296, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3840, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3384, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [1, 3, 4, 7], [2, 5, 6, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨27, 0⟩], ⟨32040, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨10320, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨27, 0⟩, ⟨1, 0⟩], ⟨20184, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨15792, 0⟩⟩, [5, 6], [7, 8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨21, by decide⟩],
    22835960701318708599950661913808742650710392832⟩,
  ⟨⟨⟨![3678, 5322, 8970, 10830], 8⟩, [⟨![456, 660, 1116, 1368], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 4, 2], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨204, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨26, by decide⟩],
    22835960701318708599950661618660837471357566976⟩,
  ⟨⟨⟨![4248, 4668, 8070, 8214], 7⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 10⟩], ⟨0, 14040⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨17400, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨9, 0⟩, ⟨0, 2⟩], ⟨2460, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨65, 0⟩, ⟨10, 0⟩], ⟨54360, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨31, by decide⟩],
    22835960701318708560336581246972384204056231936⟩,
  ⟨⟨⟨![3792, 3984, 6792, 7032], 6⟩, [⟨![660, 660, 1128, 1152], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨3960, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨34, by decide⟩],
    22835960701318708560336581246972384212644069376⟩,
  ⟨⟨⟨![4092, 5328, 9336, 10044], 8⟩, [⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 2], ![0, 7, 6, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨72, 0⟩, ⟨12, 0⟩], ⟨64200, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨24600, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 6⟩, ⟨1, 0⟩], ⟨0, 2304⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨40, by decide⟩],
    22835960701318708560336580656676573845350580224⟩]

theorem w150D4Packet0020_checked : w150D4Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0020) 1679616000000 7296480 = true := by decide +kernel


end Goldbach.DS7.Finite
