import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7Data150MassD6Part075
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0273 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6100, 6524, 6800, 7352, 8640, 11384], 13⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 4, 5, 7, 8], ![0, 9, 1, 2, 3, 6], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 4, 5, 7], ![0, 10, 9, 2, 3, 6], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 3, 4, 6], ![0, 10, 11, 12, 4, 6], ![0, 10, 11, 12, 9, 6], ![0, 10, 11, 9, 3, 6]], [
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨39516, 0⟩⟩, [0, 5, 9], [1, 6, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 1, 5, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2244, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7, 9, 10], [4, 8, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 1788⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 15⟩], ⟨0, 5364⟩⟩, [8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9852, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨5364, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 3, 6, 6, 6, 6, 6], [1, 3, 6, 6, 6, 6, 6], [3, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7], [0, 8, 8, 3], [8, 8, 3], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725558298746729536634943639729549898094793411003805922838446080⟩]

theorem w150D6Packet0273_fast : w150D6Packet0273.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0273_checked : w150D6Packet0273.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0273_fast

theorem w150D6Packet0273_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0273) 32651735040000000000000 1252561190400 = true := by decide +kernel

def w150D6Packet0274 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4837, 4961, 5147, 5519, 6660, 8876], 10⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 8], ![0, 1, 6, 7, 2, 3], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨1560, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725583407153671083357998982887242728760457820421080179349127168⟩]

theorem w150D6Packet0274_fast : w150D6Packet0274.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0274_checked : w150D6Packet0274.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0274_fast

theorem w150D6Packet0274_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0274) 32651735040000000000000 457245907200 = true := by decide +kernel

def w150D6Packet0275 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6658, 6886, 7366, 8098, 9300, 12092], 14⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 6, 8], ![0, 1, 9, 2, 7, 8], ![0, 1, 10, 2, 4, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 3, 6], ![0, 11, 2, 7, 6, 8], ![0, 11, 12, 7, 3, 6], ![0, 11, 12, 7, 6, 8], ![0, 11, 12, 6, 8, 13], ![0, 10, 11, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨6936, 0⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12336, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 17⟩], ⟨0, 64872⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3816, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [8, 10], [9, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [6, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [7, 4, 4, 4, 4, 4, 4, 4, 5], [4, 4, 4, 4, 4, 4, 4, 5], [8, 9, 9, 10, 10, 10, 11], [9, 9, 10, 10, 10, 11], [12, 10, 10, 10, 11], [10, 10, 10, 11], [12, 13, 11], [13, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725156564235664789066058149206464607444162860255641699606331392⟩]

theorem w150D6Packet0275_fast : w150D6Packet0275.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0275_checked : w150D6Packet0275.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0275_fast

theorem w150D6Packet0275_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0275) 32651735040000000000000 972005443200 = true := by decide +kernel


end Goldbach.DS7.Finite
