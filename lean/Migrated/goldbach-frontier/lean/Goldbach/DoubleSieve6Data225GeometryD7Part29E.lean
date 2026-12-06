import Goldbach.DoubleSieve6Data225GeometryD7Part29ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part29EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk145 : List (ChamberPacket 6) := [geometryD7Chunk145Packet]

theorem geometryD7Chunk145_checked : geometryD7Chunk145.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk145_misc
    geometryD7Chunk145_vertices_all geometryD7Chunk145_planes_all geometryD7Chunk145_pairs_all geometryD7Chunk145_rows_all, rfl⟩

end Goldbach.DS6.Finite
