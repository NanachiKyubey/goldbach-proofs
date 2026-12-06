import Goldbach.DoubleSieve7Data150GeometryD6Part0342Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0342Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0342Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0342Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0342 : List (ChamberPacket 5) := [w150D6Packet0342Packet]

theorem w150D6Packet0342_checked : w150D6Packet0342.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0342_misc w150D6Packet0342_vertices_all_standard w150D6Packet0342_planes_all w150D6Packet0342_pairs_all w150D6Packet0342_volumes_all, rfl⟩

theorem w150D6Packet0342_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0342) 32651735040000000000000 91698278400 = true := by decide +kernel


end Goldbach.DS7.Finite
