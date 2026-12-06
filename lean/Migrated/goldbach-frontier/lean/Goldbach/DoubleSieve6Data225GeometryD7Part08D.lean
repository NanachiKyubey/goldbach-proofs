import Goldbach.DoubleSieve6Data225GeometryD7Part08DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part08DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk039 : List (ChamberPacket 6) := [geometryD7Chunk039Packet]

theorem geometryD7Chunk039_checked : geometryD7Chunk039.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk039_misc
    geometryD7Chunk039_vertices_all geometryD7Chunk039_planes_all geometryD7Chunk039_pairs_all geometryD7Chunk039_rows_all, rfl⟩

end Goldbach.DS6.Finite
