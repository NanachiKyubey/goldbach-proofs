import Goldbach.DoubleSieve6Data225GeometryD7Part15CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part15CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk073 : List (ChamberPacket 6) := [geometryD7Chunk073Packet]

theorem geometryD7Chunk073_checked : geometryD7Chunk073.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk073_misc
    geometryD7Chunk073_vertices_all geometryD7Chunk073_planes_all geometryD7Chunk073_pairs_all geometryD7Chunk073_rows_all, rfl⟩

end Goldbach.DS6.Finite
