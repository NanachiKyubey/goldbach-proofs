import Goldbach.DoubleSieve7Data150GeometryD6Part0049Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0049Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0049Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0049Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0049 : List (ChamberPacket 5) := [w150D6Packet0049Packet]

theorem w150D6Packet0049_checked : w150D6Packet0049.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0049_misc w150D6Packet0049_vertices_all_standard w150D6Packet0049_planes_all w150D6Packet0049_pairs_all w150D6Packet0049_volumes_all, rfl⟩

theorem w150D6Packet0049_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0049) 32651735040000000000000 25176620800 = true := by decide +kernel


end Goldbach.DS7.Finite
