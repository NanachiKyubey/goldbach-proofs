import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0061 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4512, 5160, 5436, 6492], 6⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 18900⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨11, by decide⟩],
    2854492705688199763910644542984003331785031936⟩,
  ⟨⟨⟨![2712, 3568, 3640, 4480], 4⟩, [⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨12, by decide⟩],
    2854492705688199763910642181800832256984547328⟩,
  ⟨⟨⟨![5734, 6810, 7264, 8992], 8⟩, [⟨![774, 786, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3], ![0, 6, 2, 3], ![0, 6, 7, 5], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 122676⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨23124, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81084, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 18900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 53304⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54876, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨18, by decide⟩],
    2854492705688199763910642181800832265572384768⟩,
  ⟨⟨⟨![4072, 5380, 5436, 6712], 6⟩, [⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![684, 900, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1344, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3828, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨21, by decide⟩],
    2854492705688199763910642181800761888240369920⟩,
  ⟨⟨⟨![5754, 6850, 7228, 8968], 8⟩, [⟨![786, 798, 900, 1116], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 6, 3, 4], ![0, 6, 7, 5], ![0, 6, 5, 4]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 21⟩], ⟨0, 102876⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 3], [2, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 30324⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨0, 82404⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨131904, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨27, by decide⟩],
    2854492705688199763910642181800761896828207360⟩,
  ⟨⟨⟨![5680, 6560, 7248, 9312], 8⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨13, 0⟩], ⟨6984, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨107664, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7872⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 49⟩, ⟨0, 13⟩], ⟨0, 60432⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨33, by decide⟩],
    2854492705688199763910641001209211548161081344⟩,
  ⟨⟨⟨![4120, 4780, 5436, 7264], 6⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩], ⟨0, 2928⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨13, 0⟩], ⟨6984, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨36, by decide⟩],
    2854492705688199763910640410913401189455429632⟩,
  ⟨⟨⟨![5946, 7070, 7743, 8041], 8⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![786, 900, 912, 1002], 1⟩, ⟨![786, 900, 957, 957], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 2, 3], ![0, 7, 1, 2], ![0, 7, 6, 2]], [
      ⟨⟨![⟨0, 2801⟩, ⟨0, 2750⟩, ⟨0, 2695⟩], ⟨0, 7095816⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 950⟩, ⟨0, 933⟩, ⟨0, 931⟩], ⟨0, 2424072⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩], ⟨128388, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨143016, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨88032, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨17892, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨8100, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 3, 3], [4, 2, 3, 3], [2, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨42, by decide⟩],
    2854492705688199446997999208293135818666606848⟩]

theorem w150D4Packet0061_checked : w150D4Packet0061.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0061) 1679616000000 9576984 = true := by decide +kernel

def w150D4Packet0062 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4182, 5046, 5880, 6492], 6⟩, [⟨![676, 794, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨45, by decide⟩],
    2854492705688199446997994485926723317765570560⟩,
  ⟨⟨⟨![2940, 3246, 3852, 4362], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨46, by decide⟩],
    2854492705688199446997994485926723326353408000⟩,
  ⟨⟨⟨![5734, 7054, 7598, 8414], 8⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 2], ![0, 4, 5, 2], ![0, 4, 6, 1], ![0, 5, 2, 3], ![0, 5, 7, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 2916⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨0, 88032⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨53556, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 82200⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1576, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 153⟩, ⟨0, 102⟩, ⟨0, 4⟩], ⟨0, 198876⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 1, 1], [2, 3, 4, 4], [5, 4, 4], [4, 4], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨52, by decide⟩],
    2854492705688199446997994485926652949021393152⟩,
  ⟨⟨⟨![3042, 3348, 3750, 4260], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨53, by decide⟩],
    2854492705688199446997994485926652957609230592⟩,
  ⟨⟨⟨![4072, 5038, 5778, 6712], 6⟩, [⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨95856, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨56, by decide⟩],
    2854492705688199446997992124743481882808745984⟩,
  ⟨⟨⟨![5632, 6590, 7598, 8980], 8⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨2499, 0⟩, ⟨2695, 0⟩, ⟨2805, 0⟩], ⟨6640644, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨61, by decide⟩],
    2854492705688199446997992124743481891396583424⟩,
  ⟨⟨⟨![4180, 4840, 5596, 6984], 6⟩, [⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![774, 786, 912, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩], ⟨84768, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩], ⟨60432, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨64, by decide⟩],
    2854492705688199446997990944151861173985280000⟩,
  ⟨⟨⟨![2730, 3170, 3674, 4826], 4⟩, [⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨65, by decide⟩],
    2854492705688199446997990353856050815279628288⟩,
  ⟨⟨⟨![4174, 4834, 6147, 6445], 6⟩, [⟨![676, 786, 1069, 1069], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨88962, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨54486, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨68, by decide⟩],
    2854492705688199288541669457398048130677669888⟩,
  ⟨⟨⟨![2712, 3152, 4064, 4472], 4⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨69, by decide⟩],
    2854492705688199288541667096214806695720845312⟩]

theorem w150D4Packet0062_checked : w150D4Packet0062.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0062) 1679616000000 41161368 = true := by decide +kernel


end Goldbach.DS7.Finite
