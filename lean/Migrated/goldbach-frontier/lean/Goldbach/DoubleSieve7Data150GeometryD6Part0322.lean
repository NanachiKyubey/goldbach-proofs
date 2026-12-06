import Goldbach.DoubleSieve7Data150GeometryD6Part0322Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0322Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0322Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0322Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0322 : List (ChamberPacket 5) := [w150D6Packet0322Packet]

theorem w150D6Packet0322_checked : w150D6Packet0322.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0322_misc w150D6Packet0322_vertices_all_standard w150D6Packet0322_planes_all w150D6Packet0322_pairs_all w150D6Packet0322_volumes_all, rfl⟩

theorem w150D6Packet0322_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0322) 32651735040000000000000 56175283200 = true := by decide +kernel


end Goldbach.DS7.Finite
