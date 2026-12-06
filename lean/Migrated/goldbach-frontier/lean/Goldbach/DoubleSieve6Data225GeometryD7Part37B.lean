import Goldbach.DoubleSieve6Data225GeometryD7Part37BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part37BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk184 : List (ChamberPacket 6) := [geometryD7Chunk184Packet]

theorem geometryD7Chunk184_checked : geometryD7Chunk184.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk184_misc
    geometryD7Chunk184_vertices_all geometryD7Chunk184_planes_all geometryD7Chunk184_pairs_all geometryD7Chunk184_rows_all, rfl⟩

end Goldbach.DS6.Finite
