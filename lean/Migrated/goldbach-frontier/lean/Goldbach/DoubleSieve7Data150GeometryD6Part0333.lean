import Goldbach.DoubleSieve7Data150GeometryD6Part0333Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0333Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0333Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0333Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0333 : List (ChamberPacket 5) := [w150D6Packet0333Packet]

theorem w150D6Packet0333_checked : w150D6Packet0333.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0333_misc w150D6Packet0333_vertices_all_standard w150D6Packet0333_planes_all w150D6Packet0333_pairs_all w150D6Packet0333_volumes_all, rfl⟩

theorem w150D6Packet0333_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0333) 32651735040000000000000 283614672000 = true := by decide +kernel


end Goldbach.DS7.Finite
