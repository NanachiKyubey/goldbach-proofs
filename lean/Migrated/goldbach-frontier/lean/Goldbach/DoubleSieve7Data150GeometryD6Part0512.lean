import Goldbach.DoubleSieve7Data150GeometryD6Part0512Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0512Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0512Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0512Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0512 : List (ChamberPacket 5) := [w150D6Packet0512Packet]

theorem w150D6Packet0512_checked : w150D6Packet0512.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0512_misc w150D6Packet0512_vertices_all_standard w150D6Packet0512_planes_all w150D6Packet0512_pairs_all w150D6Packet0512_volumes_all, rfl⟩

theorem w150D6Packet0512_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0512) 32651735040000000000000 7388467200 = true := by decide +kernel


end Goldbach.DS7.Finite
