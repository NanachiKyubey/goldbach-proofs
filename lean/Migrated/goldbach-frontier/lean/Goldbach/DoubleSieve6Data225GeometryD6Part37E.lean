import Goldbach.DoubleSieve6Data225GeometryD6Part37ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part37EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk185 : List (ChamberPacket 5) := [geometryD6Chunk185Packet]

theorem geometryD6Chunk185_checked : geometryD6Chunk185.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk185_misc
    geometryD6Chunk185_vertices_all geometryD6Chunk185_planes_all geometryD6Chunk185_pairs_all geometryD6Chunk185_rows_all, rfl⟩

end Goldbach.DS6.Finite
