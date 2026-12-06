import Goldbach.DoubleSieve7Data150GeometryD6Part0505Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0505Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0505Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0505Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0505 : List (ChamberPacket 5) := [w150D6Packet0505Packet]

theorem w150D6Packet0505_checked : w150D6Packet0505.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0505_misc w150D6Packet0505_vertices_all_standard w150D6Packet0505_planes_all w150D6Packet0505_pairs_all w150D6Packet0505_volumes_all, rfl⟩

theorem w150D6Packet0505_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0505) 32651735040000000000000 449056857600 = true := by decide +kernel


end Goldbach.DS7.Finite
