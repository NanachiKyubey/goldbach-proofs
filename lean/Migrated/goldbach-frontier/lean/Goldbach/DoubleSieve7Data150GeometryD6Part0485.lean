import Goldbach.DoubleSieve7Data150GeometryD6Part0485Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0485Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0485Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0485Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0485 : List (ChamberPacket 5) := [w150D6Packet0485Packet]

theorem w150D6Packet0485_checked : w150D6Packet0485.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0485_misc w150D6Packet0485_vertices_all_standard w150D6Packet0485_planes_all w150D6Packet0485_pairs_all w150D6Packet0485_volumes_all, rfl⟩

theorem w150D6Packet0485_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0485) 32651735040000000000000 58357094400 = true := by decide +kernel


end Goldbach.DS7.Finite
