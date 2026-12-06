import Goldbach.DoubleSieve6Data225GeometryD7Part10BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part10BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk047 : List (ChamberPacket 6) := [geometryD7Chunk047Packet]

theorem geometryD7Chunk047_checked : geometryD7Chunk047.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk047_misc
    geometryD7Chunk047_vertices_all geometryD7Chunk047_planes_all geometryD7Chunk047_pairs_all geometryD7Chunk047_rows_all, rfl⟩

end Goldbach.DS6.Finite
