import Goldbach.DoubleSieve6Data225GeometryD7Part11Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part11Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk051 : List (ChamberPacket 6) := [geometryD7Chunk051Packet]

theorem geometryD7Chunk051_checked : geometryD7Chunk051.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk051_misc
    geometryD7Chunk051_vertices_all geometryD7Chunk051_planes_all geometryD7Chunk051_pairs_all geometryD7Chunk051_rows_all, rfl⟩

end Goldbach.DS6.Finite
