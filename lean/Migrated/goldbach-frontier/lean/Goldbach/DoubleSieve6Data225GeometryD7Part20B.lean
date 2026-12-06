import Goldbach.DoubleSieve6Data225GeometryD7Part20BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part20BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk097 : List (ChamberPacket 6) := [geometryD7Chunk097Packet]

theorem geometryD7Chunk097_checked : geometryD7Chunk097.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk097_misc
    geometryD7Chunk097_vertices_all geometryD7Chunk097_planes_all geometryD7Chunk097_pairs_all geometryD7Chunk097_rows_all, rfl⟩

end Goldbach.DS6.Finite
