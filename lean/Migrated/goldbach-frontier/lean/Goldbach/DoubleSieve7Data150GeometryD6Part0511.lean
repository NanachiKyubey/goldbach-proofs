import Goldbach.DoubleSieve7Data150GeometryD6Part0511Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0511Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0511Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0511Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0511 : List (ChamberPacket 5) := [w150D6Packet0511Packet]

theorem w150D6Packet0511_checked : w150D6Packet0511.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0511_misc w150D6Packet0511_vertices_all_standard w150D6Packet0511_planes_all w150D6Packet0511_pairs_all w150D6Packet0511_volumes_all, rfl⟩

theorem w150D6Packet0511_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0511) 32651735040000000000000 10149120000 = true := by decide +kernel


end Goldbach.DS7.Finite
