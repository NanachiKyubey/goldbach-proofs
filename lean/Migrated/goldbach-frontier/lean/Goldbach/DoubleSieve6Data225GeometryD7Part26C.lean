import Goldbach.DoubleSieve6Data225GeometryD7Part26CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part26CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk128 : List (ChamberPacket 6) := [geometryD7Chunk128Packet]

theorem geometryD7Chunk128_checked : geometryD7Chunk128.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk128_misc
    geometryD7Chunk128_vertices_all geometryD7Chunk128_planes_all geometryD7Chunk128_pairs_all geometryD7Chunk128_rows_all, rfl⟩

end Goldbach.DS6.Finite
