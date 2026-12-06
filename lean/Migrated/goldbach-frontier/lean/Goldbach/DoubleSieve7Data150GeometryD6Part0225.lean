import Goldbach.DoubleSieve7Data150GeometryD6Part0225Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0225Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0225Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0225Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0225 : List (ChamberPacket 5) := [w150D6Packet0225Packet]

theorem w150D6Packet0225_checked : w150D6Packet0225.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0225_misc w150D6Packet0225_vertices_all_standard w150D6Packet0225_planes_all w150D6Packet0225_pairs_all w150D6Packet0225_volumes_all, rfl⟩

theorem w150D6Packet0225_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0225) 32651735040000000000000 10357632000 = true := by decide +kernel


end Goldbach.DS7.Finite
