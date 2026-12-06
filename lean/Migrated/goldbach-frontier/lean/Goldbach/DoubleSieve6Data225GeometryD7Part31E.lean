import Goldbach.DoubleSieve6Data225GeometryD7Part31ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part31EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk155 : List (ChamberPacket 6) := [geometryD7Chunk155Packet]

theorem geometryD7Chunk155_checked : geometryD7Chunk155.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk155_misc
    geometryD7Chunk155_vertices_all geometryD7Chunk155_planes_all geometryD7Chunk155_pairs_all geometryD7Chunk155_rows_all, rfl⟩

end Goldbach.DS6.Finite
