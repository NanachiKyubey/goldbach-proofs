import Goldbach.DoubleSieve6Data225GeometryD7Part28CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part28CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk138 : List (ChamberPacket 6) := [geometryD7Chunk138Packet]

theorem geometryD7Chunk138_checked : geometryD7Chunk138.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk138_misc
    geometryD7Chunk138_vertices_all geometryD7Chunk138_planes_all geometryD7Chunk138_pairs_all geometryD7Chunk138_rows_all, rfl⟩

end Goldbach.DS6.Finite
