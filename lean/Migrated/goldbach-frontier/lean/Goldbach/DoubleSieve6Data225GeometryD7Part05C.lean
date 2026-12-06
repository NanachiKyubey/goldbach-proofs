import Goldbach.DoubleSieve6Data225GeometryD7Part05CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part05CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk023 : List (ChamberPacket 6) := [geometryD7Chunk023Packet]

theorem geometryD7Chunk023_checked : geometryD7Chunk023.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk023_misc
    geometryD7Chunk023_vertices_all geometryD7Chunk023_planes_all geometryD7Chunk023_pairs_all geometryD7Chunk023_rows_all, rfl⟩

end Goldbach.DS6.Finite
