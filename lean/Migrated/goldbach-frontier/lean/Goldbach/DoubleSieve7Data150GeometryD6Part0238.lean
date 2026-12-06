import Goldbach.DoubleSieve7Data150GeometryD6Part0238Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0238Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0238Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0238Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0238 : List (ChamberPacket 5) := [w150D6Packet0238Packet]

theorem w150D6Packet0238_checked : w150D6Packet0238.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0238_misc w150D6Packet0238_vertices_all_standard w150D6Packet0238_planes_all w150D6Packet0238_pairs_all w150D6Packet0238_volumes_all, rfl⟩

theorem w150D6Packet0238_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0238) 32651735040000000000000 252483609600 = true := by decide +kernel


end Goldbach.DS7.Finite
