import Goldbach.DoubleSieve6Data225GeometryD7Part33ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part33EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk165 : List (ChamberPacket 6) := [geometryD7Chunk165Packet]

theorem geometryD7Chunk165_checked : geometryD7Chunk165.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk165_misc
    geometryD7Chunk165_vertices_all geometryD7Chunk165_planes_all geometryD7Chunk165_pairs_all geometryD7Chunk165_rows_all, rfl⟩

end Goldbach.DS6.Finite
