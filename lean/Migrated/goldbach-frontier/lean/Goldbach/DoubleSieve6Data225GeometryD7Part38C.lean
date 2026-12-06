import Goldbach.DoubleSieve6Data225GeometryD7Part38CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part38CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk188 : List (ChamberPacket 6) := [geometryD7Chunk188Packet]

theorem geometryD7Chunk188_checked : geometryD7Chunk188.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk188_misc
    geometryD7Chunk188_vertices_all geometryD7Chunk188_planes_all geometryD7Chunk188_pairs_all geometryD7Chunk188_rows_all, rfl⟩

end Goldbach.DS6.Finite
