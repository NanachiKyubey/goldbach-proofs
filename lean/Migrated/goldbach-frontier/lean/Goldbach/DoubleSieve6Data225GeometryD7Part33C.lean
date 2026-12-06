import Goldbach.DoubleSieve6Data225GeometryD7Part33CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part33CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk163 : List (ChamberPacket 6) := [geometryD7Chunk163Packet]

theorem geometryD7Chunk163_checked : geometryD7Chunk163.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk163_misc
    geometryD7Chunk163_vertices_all geometryD7Chunk163_planes_all geometryD7Chunk163_pairs_all geometryD7Chunk163_rows_all, rfl⟩

end Goldbach.DS6.Finite
