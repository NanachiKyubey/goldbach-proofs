import Goldbach.DoubleSieve7Data150GeometryD6Part0265Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0265Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0265Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0265Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0265 : List (ChamberPacket 5) := [w150D6Packet0265Packet]

theorem w150D6Packet0265_checked : w150D6Packet0265.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0265_misc w150D6Packet0265_vertices_all_standard w150D6Packet0265_planes_all w150D6Packet0265_pairs_all w150D6Packet0265_volumes_all, rfl⟩

theorem w150D6Packet0265_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0265) 32651735040000000000000 22394880000 = true := by decide +kernel


end Goldbach.DS7.Finite
