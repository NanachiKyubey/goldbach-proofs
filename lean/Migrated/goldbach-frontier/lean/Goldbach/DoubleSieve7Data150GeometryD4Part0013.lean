import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0013 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3834, 3918, 6732, 7116], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 660, 1128, 1152], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![642, 642, 1116, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 5784⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨4464, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨72, by decide⟩],
    22835961041601075520889125967479160441184256000⟩,
  ⟨⟨⟨![4578, 5046, 8976, 10200], 8⟩, [⟨![642, 642, 1116, 1200], 1⟩, ⟨![567, 567, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨33, 0⟩], ⟨36828, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨28, 0⟩, ⟨3, 0⟩], ⟨23250, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨27, 0⟩], ⟨32700, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 27⟩], ⟨0, 32700⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨2064, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 58⟩, ⟨0, 33⟩], ⟨0, 79200⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨78, by decide⟩],
    22835961041601075520889125377183350082478604288⟩,
  ⟨⟨⟨![3036, 3636, 6744, 8184], 6⟩, [⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20088⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨81, by decide⟩],
    22835961041601075520889125082035585640614133760⟩,
  ⟨⟨⟨![4092, 4884, 8976, 10848], 8⟩, [⟨![567, 567, 1116, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨38556, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5616, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨31, 0⟩], ⟨32328, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨87, by decide⟩],
    22835961041601075520889125082035444903125778432⟩,
  ⟨⟨⟨![2934, 3330, 6732, 8604], 6⟩, [⟨![456, 456, 1116, 1572], 1⟩, ⟨![456, 456, 1128, 1560], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 16944⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨8472, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨1, by decide⟩],
    22835961041601075520889124934461633050937720832⟩,
  ⟨⟨⟨![2400, 2580, 4680, 4740], 4⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨2, by decide⟩],
    22835961041601075481275044710346991635824443392⟩,
  ⟨⟨⟨![3768, 3876, 6864, 7092], 6⟩, [⟨![660, 660, 1128, 1152], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 5640⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨5, by decide⟩],
    22835961041601075481275044710346991644412280832⟩,
  ⟨⟨⟨![1884, 2520, 4740, 5256], 4⟩, [⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨6, by decide⟩],
    22835961041601075481275044120051322014607147008⟩,
  ⟨⟨⟨![3981, 4755, 9408, 10656], 8⟩, [⟨![456, 594, 1200, 1350], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 5, 6], ![0, 7, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 24⟩, ⟨0, 23⟩], ⟨0, 41400⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 10⟩, ⟨0, 11⟩], ⟨0, 18684⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30042⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 17484⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33234, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨11, by decide⟩],
    22835961041601075481275044120051322023194984448⟩]

theorem w150D4Packet0013_checked : w150D4Packet0013.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0013_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0013) 1679616000000 18384408 = true := by decide +kernel

def w150D4Packet0014 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3168, 3840, 7080, 7512], 6⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 2⟩, ⟨0, 7⟩], ⟨0, 7020⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 7⟩], ⟨0, 2400⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨14, by decide⟩],
    22835961041601075481275044120051181277118791680⟩,
  ⟨⟨⟨![6015, 6813, 12660, 14112], 11⟩, [⟨![636, 636, 1128, 1200], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 2, 4, 3], ![0, 2, 5, 4], ![0, 6, 1, 3], ![0, 6, 4, 3], ![0, 6, 1, 7], ![0, 8, 5, 4], ![0, 8, 6, 4], ![0, 8, 9, 6], ![0, 10, 6, 7], ![0, 10, 9, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2400, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨0, 22296⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨780, 0⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 37⟩], ⟨0, 57000⟩⟩, [0], [9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨29, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 16⟩, ⟨0, 13⟩], ⟨0, 26748⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1620⟩⟩, [1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 31⟩], ⟨0, 58500⟩⟩, [1, 2], [9, 10]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨170, 0⟩, ⟨130, 0⟩], ⟨271932, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 61⟩, ⟨0, 347⟩, ⟨0, 442⟩], ⟨0, 758064⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨10812, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 26⟩], ⟨0, 30600⟩⟩, [3, 4, 5, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 89⟩, ⟨0, 557⟩, ⟨0, 442⟩], ⟨0, 909432⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 15936⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 27⟩], ⟨0, 33000⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 29⟩, ⟨0, 4⟩], ⟨0, 25500⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩], ⟨0, 38352⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3], [4, 5, 5, 5, 6, 6, 6, 7, 7], [5, 5, 5, 6, 6, 6, 7, 7], [8, 9, 10, 10, 10, 11, 11], [12, 10, 10, 10, 11, 11], [10, 10, 10, 11, 11], [13, 14, 15, 15], [11, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨25, by decide⟩],
    22835961041601075481275044120051181285706629120⟩,
  ⟨⟨⟨![4989, 5847, 11580, 13584], 10⟩, [⟨![456, 594, 1200, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 193⟩, ⟨0, 204⟩, ⟨0, 187⟩], ⟨0, 433584⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 25800⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 11⟩], ⟨0, 27900⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨12, 0⟩, ⟨0, 23⟩], ⟨0, 25944⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 20⟩, ⟨0, 23⟩], ⟨0, 51336⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 7800⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 68⟩, ⟨0, 51⟩], ⟨0, 128952⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 20⟩, ⟨0, 15⟩], ⟨0, 41736⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨34, by decide⟩],
    22835961041601075481275043824903416843842158592⟩,
  ⟨⟨⟨![3051, 3657, 6780, 8112], 6⟩, [⟨![561, 561, 1128, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨38148, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨37, by decide⟩],
    22835961041601075481275043824903276106353803264⟩,
  ⟨⟨⟨![2892, 3204, 6984, 8520], 6⟩, [⟨![456, 456, 1128, 1560], 1⟩, ⟨![456, 456, 1200, 1488], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩], ⟨0, 2904⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨2904, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨40, by decide⟩],
    22835961041601075481275043677329464254165745664⟩,
  ⟨⟨⟨![2898, 3534, 7428, 7740], 6⟩, [⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 456, 1344, 1344], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨10, 0⟩], ⟨7800, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 5⟩, ⟨0, 10⟩], ⟨0, 21192⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨43, by decide⟩],
    22835961041601075461468003491485237616221159424⟩,
  ⟨⟨⟨![3981, 4347, 9924, 10548], 8⟩, [⟨![456, 456, 1338, 1350], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 456, 1344, 1344], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![456, 594, 1200, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 3], ![0, 6, 7, 5], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨33, 0⟩, ⟨34, 0⟩], ⟨60084, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 34⟩], ⟨0, 66468⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 3192⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 24⟩], ⟨0, 42600⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 23⟩, ⟨0, 34⟩], ⟨0, 76500⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 31500⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], ⟨54000, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨49, by decide⟩],
    22835961041601075461468003491485237624808996864⟩]

theorem w150D4Packet0014_checked : w150D4Packet0014.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0014_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0014) 1679616000000 62528112 = true := by decide +kernel


end Goldbach.DS7.Finite
