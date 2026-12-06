import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part044
import Goldbach.DoubleSieve7Data150MassD6Part045
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0200 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5832, 6768, 7200, 7416, 7968, 8016], 12⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 7, 6, 5], ![0, 10, 1, 8, 6, 5], ![0, 10, 1, 8, 9, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 43200⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 24⟩], ⟨0, 43200⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨4416, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨13248, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901349404544622273694172350757558712846325979058724882655908026443297280291848866234368⟩]

theorem w150D6Packet0200_fast : w150D6Packet0200.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0200_checked : w150D6Packet0200.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0200_fast

theorem w150D6Packet0200_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0200) 32651735040000000000000 166281984000 = true := by decide +kernel

def w150D6Packet0201 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6234, 6432, 6828, 7722, 7968, 8016], 12⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 11, 7, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨39600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨31020, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9900⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨31020, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩], ⟨38280, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901349404544622273909799267948929552613235430391855545685470992437771727883847763755008⟩]

theorem w150D6Packet0201_fast : w150D6Packet0201.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0201_checked : w150D6Packet0201.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0201_fast

theorem w150D6Packet0201_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0201) 32651735040000000000000 126251136000 = true := by decide +kernel

def w150D6Packet0202 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6528, 7530, 8574, 9168, 9264, 9336], 14⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 7, 2, 6, 5], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 3, 6, 5], ![0, 8, 3, 9, 4, 5], ![0, 8, 3, 9, 10, 5], ![0, 8, 3, 6, 10, 5], ![0, 8, 3, 6, 11, 10], ![0, 8, 3, 12, 9, 10], ![0, 8, 3, 12, 11, 10], ![0, 13, 7, 2, 6, 5], ![0, 13, 8, 2, 6, 5], ![0, 13, 8, 6, 10, 5], ![0, 13, 8, 6, 11, 10]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [0, 3, 5, 6, 9], [1, 4, 7, 8, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 27864⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 40296⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 47664⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 48⟩], ⟨0, 74124⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨11, 0⟩, ⟨0, 30⟩], ⟨0, 31824⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨44616, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨16488, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨6588, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [5, 0, 0, 6, 6, 1, 1, 1, 1], [0, 0, 6, 6, 1, 1, 1, 1], [7, 8, 8, 1, 1, 1, 1], [8, 8, 1, 1, 1, 1], [0, 1, 1, 1, 1], [1, 1, 1, 1], [9, 9, 9], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨16, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694599170230782203658517211468593333246063392303854492896460800⟩]

theorem w150D6Packet0202_fast : w150D6Packet0202.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0202_checked : w150D6Packet0202.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0202_fast

theorem w150D6Packet0202_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0202) 32651735040000000000000 24354432000 = true := by decide +kernel


end Goldbach.DS7.Finite
