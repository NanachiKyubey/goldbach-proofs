import Goldbach.DoubleSieve6Data225GeometryD7Part25Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part25Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk121 : List (ChamberPacket 6) := [geometryD7Chunk121Packet]

theorem geometryD7Chunk121_checked : geometryD7Chunk121.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk121_misc
    geometryD7Chunk121_vertices_all geometryD7Chunk121_planes_all geometryD7Chunk121_pairs_all geometryD7Chunk121_rows_all, rfl⟩

end Goldbach.DS6.Finite
