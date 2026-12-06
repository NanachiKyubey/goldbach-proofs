import Goldbach.DoubleSieve7Data150GeometryD6Part0042Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0042Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0042Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0042Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0042 : List (ChamberPacket 5) := [w150D6Packet0042Packet]

theorem w150D6Packet0042_checked : w150D6Packet0042.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0042_misc w150D6Packet0042_vertices_all_standard w150D6Packet0042_planes_all w150D6Packet0042_pairs_all w150D6Packet0042_volumes_all, rfl⟩

theorem w150D6Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0042) 32651735040000000000000 113982105600 = true := by decide +kernel


end Goldbach.DS7.Finite
