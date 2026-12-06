import Goldbach.DoubleSieve7Data150GeometryD6Part0224Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0224Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0224Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0224Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0224 : List (ChamberPacket 5) := [w150D6Packet0224Packet]

theorem w150D6Packet0224_checked : w150D6Packet0224.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0224_misc w150D6Packet0224_vertices_all_standard w150D6Packet0224_planes_all w150D6Packet0224_pairs_all w150D6Packet0224_volumes_all, rfl⟩

theorem w150D6Packet0224_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0224) 32651735040000000000000 16796160000 = true := by decide +kernel


end Goldbach.DS7.Finite
