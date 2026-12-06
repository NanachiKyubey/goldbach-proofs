import Goldbach.DoubleSieve6Data225GeometryD6Part54CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part54CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk268 : List (ChamberPacket 5) := [geometryD6Chunk268Packet]

theorem geometryD6Chunk268_checked : geometryD6Chunk268.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk268_misc
    geometryD6Chunk268_vertices_all geometryD6Chunk268_planes_all geometryD6Chunk268_pairs_all geometryD6Chunk268_rows_all, rfl⟩

end Goldbach.DS6.Finite
