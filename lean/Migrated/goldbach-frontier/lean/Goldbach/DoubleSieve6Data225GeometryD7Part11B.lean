import Goldbach.DoubleSieve6Data225GeometryD7Part11BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part11BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk052 : List (ChamberPacket 6) := [geometryD7Chunk052Packet]

theorem geometryD7Chunk052_checked : geometryD7Chunk052.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk052_misc
    geometryD7Chunk052_vertices_all geometryD7Chunk052_planes_all geometryD7Chunk052_pairs_all geometryD7Chunk052_rows_all, rfl⟩

end Goldbach.DS6.Finite
