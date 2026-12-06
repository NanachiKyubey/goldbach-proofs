import Goldbach.DoubleSieve6Data225GeometryD7Part08Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part08Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk036 : List (ChamberPacket 6) := [geometryD7Chunk036Packet]

theorem geometryD7Chunk036_checked : geometryD7Chunk036.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk036_misc
    geometryD7Chunk036_vertices_all geometryD7Chunk036_planes_all geometryD7Chunk036_pairs_all geometryD7Chunk036_rows_all, rfl⟩

end Goldbach.DS6.Finite
