import Goldbach.DoubleSieve7Data150GeometryD6Part0085Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0085Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0085Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0085Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0085 : List (ChamberPacket 5) := [w150D6Packet0085Packet]

theorem w150D6Packet0085_checked : w150D6Packet0085.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0085_misc w150D6Packet0085_vertices_all_standard w150D6Packet0085_planes_all w150D6Packet0085_pairs_all w150D6Packet0085_volumes_all, rfl⟩

theorem w150D6Packet0085_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0085) 32651735040000000000000 1528829158860 = true := by decide +kernel


end Goldbach.DS7.Finite
