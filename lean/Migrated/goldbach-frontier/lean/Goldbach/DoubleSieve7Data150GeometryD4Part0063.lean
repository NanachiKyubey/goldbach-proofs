import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0063 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3894, 4524, 4548, 5034], 5⟩, [⟨![786, 912, 912, 990], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![786, 900, 912, 1002], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨786, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨71, by decide⟩],
    2854492684420551831351995298889573228356894976⟩,
  ⟨⟨⟨![5710, 7228, 7260, 8602], 8⟩, [⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 900, 912, 1112], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 4, 3], ![0, 7, 4, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2500, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨3852, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 6⟩], ⟨0, 54216⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3852, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1588, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨76, by decide⟩],
    2854492684420551831351990576523090358711681280⟩,
  ⟨⟨⟨![2712, 3604, 3612, 4472], 4⟩, [⟨![676, 900, 900, 1124], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨77, by decide⟩],
    2854492684420551831351988215339848923754856704⟩,
  ⟨⟨⟨![7384, 9060, 9582, 9974], 10⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩, ⟨![786, 900, 957, 957], 1⟩, ⟨![786, 912, 912, 990], 1⟩, ⟨![786, 900, 912, 1002], 1⟩, ⟨![786, 912, 951, 951], 1⟩, ⟨![676, 912, 1006, 1006], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 7], ![0, 5, 8, 6], ![0, 9, 1, 4], ![0, 9, 8, 6], ![0, 9, 6, 4], ![0, 6, 4, 3], ![0, 6, 7, 3]], [
      ⟨⟨![⟨300, 0⟩, ⟨343, 0⟩, ⟨294, 0⟩], ⟨809028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨143016, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨16428, 0⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩], ⟨128388, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨18900, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨45444, 0⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 17892⟩⟩, [2, 3], [7, 8]⟩,
      ⟨⟨![⟨118, 0⟩, ⟨55, 0⟩, ⟨110, 0⟩], ⟨240588, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨189276, 0⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 25⟩, ⟨0, 3⟩], ⟨0, 25536⟩⟩, [4, 5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 110⟩], ⟨0, 224364⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨0, 50⟩, ⟨49, 0⟩], ⟨38388, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 3, 3], [4, 5, 5, 5, 6, 6], [5, 5, 5, 6, 6], [7, 8, 9, 9], [10, 9, 9], [9, 9], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨86, by decide⟩],
    2854492684420551514439345241832222854181093632⟩,
  ⟨⟨⟨![4240, 5436, 5656, 6268], 6⟩, [⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 900, 912, 1112], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨49, 0⟩, ⟨6, 0⟩], ⟨54216, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 48744⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨89, by decide⟩],
    2854492684420551514439340519465739984535879936⟩,
  ⟨⟨⟨![7176, 9377, 9596, 9851], 10⟩, [⟨![2028, 2924, 2924, 2924], 3⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩, ⟨![786, 938, 938, 938], 1⟩, ⟨![786, 912, 951, 951], 1⟩, ⟨![786, 912, 912, 990], 1⟩, ⟨![676, 912, 1006, 1006], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 5, 6], ![0, 7, 6, 3]], [
      ⟨⟨![⟨224, 0⟩, ⟨165, 0⟩, ⟨165, 0⟩], ⟨473064, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨35, 0⟩, ⟨94, 0⟩], ⟨189276, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 165⟩, ⟨0, 0⟩], ⟨0, 224364⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨118, 0⟩, ⟨55, 0⟩, ⟨110, 0⟩], ⟨240588, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨189276, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 110⟩], ⟨0, 224364⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨94, by decide⟩],
    2854492673786727548160018258601766371938337024⟩,
  ⟨⟨⟨![2790, 3691, 3777, 4142], 4⟩, [⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![762, 912, 912, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨95, by decide⟩],
    2854492673786727548160013536235283502293123328⟩,
  ⟨⟨⟨![3578, 3590, 3596, 3636], 4⟩, [⟨![900, 900, 900, 900], 1⟩, ⟨![896, 896, 896, 912], 1⟩, ⟨![888, 900, 900, 912], 1⟩, ⟨![894, 894, 900, 912], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨96, by decide⟩],
    1427245012982240516677672854748657552689529088⟩,
  ⟨⟨⟨![5169, 5295, 5358, 5778], 6⟩, [⟨![896, 896, 896, 912], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![862, 862, 862, 1014], 1⟩, ⟨![843, 843, 900, 1014], 1⟩, ⟨![888, 900, 900, 912], 1⟩, ⟨![894, 894, 900, 912], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨51072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 15⟩, ⟨53, 0⟩], ⟨51072, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨99, by decide⟩],
    1427245012982240516677663410015691813399101696⟩]

theorem w150D4Packet0063_checked : w150D4Packet0063.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0063) 1679616000000 11239424 = true := by decide +kernel

def w150D4Packet0064 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5683, 5872, 6139, 7506], 7⟩, [⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 849, 849, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩, ⟨![792, 792, 900, 1116], 1⟩, ⟨![828, 828, 828, 1116], 1⟩, ⟨![862, 862, 862, 1014], 1⟩, ⟨![843, 843, 900, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨14148, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨47196, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨35, 0⟩], ⟨46548, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨103, by decide⟩],
    1427245012982240516677658687649208943753888000⟩,
  ⟨⟨⟨![5588, 5720, 6044, 7848], 7⟩, [⟨![786, 849, 849, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 843, 843, 1128], 1⟩, ⟨![824, 824, 824, 1128], 1⟩, ⟨![828, 828, 828, 1116], 1⟩, ⟨![792, 792, 900, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨25, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨51912, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨45624, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨47196, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨18900, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨107, by decide⟩],
    1427245012982240516677656326465967508797063424⟩,
  ⟨⟨⟨![4768, 4846, 5002, 6984], 6⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![786, 807, 807, 1200], 1⟩, ⟨![800, 800, 800, 1200], 1⟩, ⟨![786, 843, 843, 1128], 1⟩, ⟨![824, 824, 824, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨31, 0⟩, ⟨7, 0⟩], ⟨45600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨45600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨110, by decide⟩],
    1427245012982240516677655145874346791385760000⟩,
  ⟨⟨⟨![3158, 3179, 3221, 4842], 4⟩, [⟨![786, 786, 786, 1242], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![786, 807, 807, 1200], 1⟩, ⟨![800, 800, 800, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨111, by decide⟩],
    1427245012982240516677654555578536432680108288⟩,
  ⟨⟨⟨![3552, 3588, 3624, 3636], 4⟩, [⟨![876, 900, 912, 912], 1⟩, ⟨![900, 900, 900, 900], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![888, 900, 900, 912], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨112, by decide⟩],
    1427245012982239882852372740633956795750088960⟩,
  ⟨⟨⟨![3570, 3582, 3612, 3636], 4⟩, [⟨![894, 894, 900, 912], 1⟩, ⟨![900, 900, 900, 900], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![888, 900, 900, 912], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨113, by decide⟩],
    1427245012982239882852372740633956804337926400⟩,
  ⟨⟨⟨![5010, 5376, 5448, 5766], 6⟩, [⟨![786, 900, 912, 1002], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![888, 900, 900, 912], 1⟩, ⟨![876, 900, 912, 912], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨16872, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨32376, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨116, by decide⟩],
    1427245012982239882852363295900991056459661568⟩,
  ⟨⟨⟨![5922, 6150, 6336, 6792], 7⟩, [⟨![894, 894, 900, 912], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![888, 900, 900, 912], 1⟩, ⟨![837, 837, 912, 1014], 1⟩, ⟨![843, 843, 900, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 6, 2, 3], ![0, 6, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨36, 0⟩, ⟨19, 0⟩], ⟨51072, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 33186⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20676⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨121, by decide⟩],
    1427245012982239882852363295900991065047499008⟩,
  ⟨⟨⟨![5616, 5844, 6336, 7404], 7⟩, [⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩, ⟨![792, 792, 900, 1116], 1⟩, ⟨![843, 843, 900, 1014], 1⟩, ⟨![837, 837, 912, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨47196, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20472, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨17328, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨125, by decide⟩],
    1427245012982239882852358573534508195402285312⟩,
  ⟨⟨⟨![3150, 3162, 3612, 4476], 4⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩, ⟨![792, 792, 900, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨126, by decide⟩],
    1427245012982239882852356212351266760445460736⟩]

theorem w150D4Packet0064_checked : w150D4Packet0064.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0064) 1679616000000 10194120 = true := by decide +kernel


end Goldbach.DS7.Finite
