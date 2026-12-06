import Goldbach.DoubleSieve6Data225GeometryD7Part34ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part34EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk170 : List (ChamberPacket 6) := [geometryD7Chunk170Packet]

theorem geometryD7Chunk170_checked : geometryD7Chunk170.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk170_misc
    geometryD7Chunk170_vertices_all geometryD7Chunk170_planes_all geometryD7Chunk170_pairs_all geometryD7Chunk170_rows_all, rfl⟩

end Goldbach.DS6.Finite
