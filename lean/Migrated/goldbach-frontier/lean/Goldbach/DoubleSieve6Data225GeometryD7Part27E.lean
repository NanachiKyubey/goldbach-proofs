import Goldbach.DoubleSieve6Data225GeometryD7Part27ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part27EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk135 : List (ChamberPacket 6) := [geometryD7Chunk135Packet]

theorem geometryD7Chunk135_checked : geometryD7Chunk135.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk135_misc
    geometryD7Chunk135_vertices_all geometryD7Chunk135_planes_all geometryD7Chunk135_pairs_all geometryD7Chunk135_rows_all, rfl⟩

end Goldbach.DS6.Finite
