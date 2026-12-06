import Goldbach.DoubleSieve7Data150GeometryD6Part0335Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0335Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0335Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0335Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0335 : List (ChamberPacket 5) := [w150D6Packet0335Packet]

theorem w150D6Packet0335_checked : w150D6Packet0335.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0335_misc w150D6Packet0335_vertices_all_standard w150D6Packet0335_planes_all w150D6Packet0335_pairs_all w150D6Packet0335_volumes_all, rfl⟩

theorem w150D6Packet0335_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0335) 32651735040000000000000 38364979200 = true := by decide +kernel


end Goldbach.DS7.Finite
