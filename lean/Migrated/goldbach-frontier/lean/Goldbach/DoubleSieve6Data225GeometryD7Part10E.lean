import Goldbach.DoubleSieve6Data225GeometryD7Part10ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part10EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk050 : List (ChamberPacket 6) := [geometryD7Chunk050Packet]

theorem geometryD7Chunk050_checked : geometryD7Chunk050.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk050_misc
    geometryD7Chunk050_vertices_all geometryD7Chunk050_planes_all geometryD7Chunk050_pairs_all geometryD7Chunk050_rows_all, rfl⟩

end Goldbach.DS6.Finite
