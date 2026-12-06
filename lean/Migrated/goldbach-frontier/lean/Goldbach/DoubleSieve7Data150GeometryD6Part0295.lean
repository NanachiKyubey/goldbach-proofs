import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part082
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0295 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5796, 6174, 6930, 7956, 10836], 12⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 6, 5, 7], ![0, 9, 10, 5, 7, 11]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 9432⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [0, 0, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611821610097833118993195175431933960518388844979702878087151616⟩]

theorem w150D6Packet0295_fast : w150D6Packet0295.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0295_checked : w150D6Packet0295.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0295_fast

theorem w150D6Packet0295_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0295) 32651735040000000000000 46357401600 = true := by decide +kernel

def w150D6Packet0296 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5664, 5856, 6144, 6720, 7968, 10848], 12⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 5, 7, 9], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 6, 4], ![0, 10, 1, 8, 6, 4], ![0, 10, 11, 8, 6, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 17340⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34680, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34680, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611846718504774665716250518589626791184053254396977134597832704⟩]

theorem w150D6Packet0296_fast : w150D6Packet0296.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0296_checked : w150D6Packet0296.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0296_fast

theorem w150D6Packet0296_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0296) 32651735040000000000000 192213388800 = true := by decide +kernel

def w150D6Packet0297 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4596, 4620, 5100, 6036, 6624, 9024], 10⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 50304⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611419875586768371424309684908848669867758294231538654855036928⟩,
  ⟨⟨⟨![2760, 2772, 2778, 3906, 3972, 5412], 6⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347625978131588739833508575840754192993789624110999014263306337302629441012907376640⟩]

theorem w150D6Packet0297_fast : w150D6Packet0297.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0297_checked : w150D6Packet0297.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0297_fast

theorem w150D6Packet0297_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0297) 32651735040000000000000 2211494400 = true := by decide +kernel


end Goldbach.DS7.Finite
