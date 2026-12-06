import Goldbach.DoubleSieve7Data150GeometryD6Part0223Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0223Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0223Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0223Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0223 : List (ChamberPacket 5) := [w150D6Packet0223Packet]

theorem w150D6Packet0223_checked : w150D6Packet0223.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0223_misc w150D6Packet0223_vertices_all_standard w150D6Packet0223_planes_all w150D6Packet0223_pairs_all w150D6Packet0223_volumes_all, rfl⟩

theorem w150D6Packet0223_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0223) 32651735040000000000000 11217715200 = true := by decide +kernel


end Goldbach.DS7.Finite
