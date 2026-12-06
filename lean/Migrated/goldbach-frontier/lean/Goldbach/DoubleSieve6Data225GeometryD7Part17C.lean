import Goldbach.DoubleSieve6Data225GeometryD7Part17CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part17CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk083 : List (ChamberPacket 6) := [geometryD7Chunk083Packet]

theorem geometryD7Chunk083_checked : geometryD7Chunk083.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk083_misc
    geometryD7Chunk083_vertices_all geometryD7Chunk083_planes_all geometryD7Chunk083_pairs_all geometryD7Chunk083_rows_all, rfl⟩

end Goldbach.DS6.Finite
