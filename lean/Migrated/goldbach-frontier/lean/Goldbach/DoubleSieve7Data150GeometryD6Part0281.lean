import Goldbach.DoubleSieve7Data150GeometryD6Part0281Vertices
import Goldbach.DoubleSieve7Data150GeometryD6Part0281Planes
import Goldbach.DoubleSieve7Data150GeometryD6Part0281Pairs
import Goldbach.DoubleSieve7Data150GeometryD6Part0281Volumes

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0281 : List (ChamberPacket 5) := [w150D6Packet0281Packet]

theorem w150D6Packet0281_checked : w150D6Packet0281.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0281_misc w150D6Packet0281_vertices_all_standard w150D6Packet0281_planes_all w150D6Packet0281_pairs_all w150D6Packet0281_volumes_all, rfl⟩

theorem w150D6Packet0281_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0281) 32651735040000000000000 568878940800 = true := by decide +kernel


end Goldbach.DS7.Finite
