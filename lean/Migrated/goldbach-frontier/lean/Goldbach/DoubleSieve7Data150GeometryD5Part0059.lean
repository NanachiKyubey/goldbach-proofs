import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0059 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4774, 4907, 5173, 7200, 13946], 10⟩, [⟨![456, 456, 456, 676, 1556], 1⟩, ⟨![456, 456, 456, 786, 1446], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 39⟩], ⟨48876, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨48876, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨16292, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨3, by decide⟩],
    14134775254479536951368277501173601884005160128356448538977233748801617920⟩,
  ⟨⟨⟨![4829, 5075, 5198, 6654, 7044], 8⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩, ⟨![638, 638, 638, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![600, 600, 600, 900, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨11, 0⟩], ⟨990, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨49, 0⟩, ⟨22, 0⟩], ⟨39600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 27⟩, ⟨49, 0⟩, ⟨22, 0⟩], ⟨39600, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨7, by decide⟩],
    14134775254479536951368254117148098765584380630694432452264827788202082304⟩,
  ⟨⟨⟨![6996, 7500, 7752, 10080, 10872], 12⟩, [⟨![638, 638, 638, 786, 900], 1⟩, ⟨![600, 600, 600, 900, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![600, 600, 600, 888, 912], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![634, 634, 634, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40500⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40500⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨68, 0⟩, ⟨0, 0⟩], ⟨57420, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [0, 1, 2, 3, 4, 7], [5, 6, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 4⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨28710, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 17⟩, ⟨0, 11⟩], ⟨0, 33528⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 15⟩], ⟨0, 11790⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨11, 0⟩], ⟨33528, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨34, 0⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 3, 3, 4, 4, 5, 5, 5], [3, 3, 4, 4, 5, 5, 5], [6, 7, 7, 5, 5, 5], [7, 7, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨19, by decide⟩],
    14134775254479536951368254117147750316440653589707845956666817657553551360⟩]

theorem w150D5Packet0059_fast : w150D5Packet0059.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0059_checked : w150D5Packet0059.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0059_fast

theorem w150D5Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0059) 96745881600000000 7919936896 = true := by decide +kernel

def w150D5Packet0060 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4928, 5480, 5756, 8064, 8172], 9⟩, [⟨![596, 596, 596, 900, 912], 1⟩, ⟨![600, 600, 600, 900, 900], 1⟩, ⟨![600, 600, 600, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨13500, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 26820⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨13500, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 26820⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0041 w150MassD5Chunk0041_checked ⟨25, by decide⟩],
    14134775254479536951368254117147750316440653599611366270949859856712990720⟩,
  ⟨⟨⟨![2370, 3075, 3165, 4410, 4980], 5⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨0, by decide⟩],
    14134775254479536951368254117147576091871396368752218115810832808901869568⟩,
  ⟨⟨⟨![3123, 3393, 3870, 5310, 5904], 6⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨2, by decide⟩],
    14134775254479536951368254117147576091871386227547415994828841555830243328⟩,
  ⟨⟨⟨![3966, 4782, 5100, 7020, 7932], 8⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 7, 2], ![0, 5, 6, 1, 2]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨6, by decide⟩],
    14134775254479536951368254117147576091871386227547416289975620835276226560⟩]

theorem w150D5Packet0060_fast : w150D5Packet0060.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0060_checked : w150D5Packet0060.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0060_fast

theorem w150D5Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0060) 96745881600000000 5680761984 = true := by decide +kernel

def w150D5Packet0061 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4708, 4966, 5095, 6636, 7395], 8⟩, [⟨![634, 634, 634, 786, 912], 1⟩, ⟨![600, 600, 600, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 38⟩, ⟨0, 38⟩, ⟨13, 0⟩, ⟨0, 51⟩], ⟨0, 80028⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 51⟩], ⟨0, 80028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨17, 0⟩], ⟨26676, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨10, by decide⟩],
    14134775254479536951368254117147576091868790069214552708867812592229285888⟩,
  ⟨⟨⟨![4442, 4814, 5000, 7092, 7452], 8⟩, [⟨![596, 596, 596, 900, 912], 1⟩, ⟨![600, 600, 600, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 16⟩, ⟨0, 3⟩], ⟨0, 34884⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 18⟩, ⟨0, 3⟩], ⟨0, 34884⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩], ⟨11628, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨14, by decide⟩],
    14134775254479536951368254117147576091868790079118073023150854791388725248⟩,
  ⟨⟨⟨![4626, 4884, 5181, 6546, 7563], 8⟩, [⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![600, 600, 600, 828, 972], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩], ⟨31512, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 30⟩], ⟨0, 37440⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 12480⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0042 w150MassD5Chunk0042_checked ⟨18, by decide⟩],
    14134775254479536951368254117147576091868790069214628266731534108506193920⟩]

theorem w150D5Packet0061_fast : w150D5Packet0061.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0061_checked : w150D5Packet0061.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0061_fast

theorem w150D5Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0061) 96745881600000000 4521308544 = true := by decide +kernel


end Goldbach.DS7.Finite
