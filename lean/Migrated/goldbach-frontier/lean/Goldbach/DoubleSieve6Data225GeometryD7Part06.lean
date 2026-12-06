import Goldbach.DoubleSieve6Data225GeometryD7Part06Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part06Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk026 : List (ChamberPacket 6) := [geometryD7Chunk026Packet]

theorem geometryD7Chunk026_checked : geometryD7Chunk026.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk026_misc
    geometryD7Chunk026_vertices_all geometryD7Chunk026_planes_all geometryD7Chunk026_pairs_all geometryD7Chunk026_rows_all, rfl⟩

end Goldbach.DS6.Finite
