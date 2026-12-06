import Goldbach.DoubleSieve7Data150GeometryD6Part0472Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0472Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0472Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0472Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0472 : List (ChamberPacket 5) := [w150D6Packet0472Packet]

theorem w150D6Packet0472_checked : w150D6Packet0472.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0472_misc w150D6Packet0472_vertices_all_standard w150D6Packet0472_planes_all w150D6Packet0472_pairs_all w150D6Packet0472_volumes_all, rfl⟩

theorem w150D6Packet0472_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0472) 32651735040000000000000 12814848000 = true := by decide +kernel


end Goldbach.DS7.Finite
