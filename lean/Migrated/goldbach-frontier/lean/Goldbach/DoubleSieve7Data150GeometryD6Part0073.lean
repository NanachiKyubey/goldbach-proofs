import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part016
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0073 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7612, 9198, 9706, 9960, 10276, 10848], 16⟩, [⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 3, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 4, 5, 8], ![0, 9, 10, 1, 2, 5], ![0, 9, 10, 1, 5, 8], ![0, 9, 10, 11, 1, 8]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨42540, 0⟩⟩, [0, 1, 2, 4, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28032, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748697808255476928218609989564797630819080715906777855104647168⟩]

theorem w150D6Packet0073_fast : w150D6Packet0073.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0073_checked : w150D6Packet0073.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0073_fast

theorem w150D6Packet0073_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0073) 32651735040000000000000 77888512000 = true := by decide +kernel

def w150D6Packet0074 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5336, 6234, 6570, 6738, 7148, 7574], 11⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 3], ![0, 1, 6, 7, 2, 8], ![0, 9, 1, 6, 7, 8], ![0, 9, 10, 1, 6, 7]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 39⟩], ⟨0, 120924⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 72936⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 1, 2], [3, 3, 1, 2], [4, 1, 2], [1, 2], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458947701580137661143644046151912920608659583918931968⟩]

theorem w150D6Packet0074_fast : w150D6Packet0074.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0074_checked : w150D6Packet0074.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0074_fast

theorem w150D6Packet0074_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0074) 32651735040000000000000 1583343417600 = true := by decide +kernel

def w150D6Packet0075 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4827, 5502, 5838, 6165, 6501, 7167], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624583412322949480453482892726947030762193420288⟩]

theorem w150D6Packet0075_fast : w150D6Packet0075.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0075_checked : w150D6Packet0075.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0075_fast

theorem w150D6Packet0075_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0075) 32651735040000000000000 2243711534400 = true := by decide +kernel


end Goldbach.DS7.Finite
