import Goldbach.DoubleSieve6Data225GeometryD7Part34Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part34Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk166 : List (ChamberPacket 6) := [geometryD7Chunk166Packet]

theorem geometryD7Chunk166_checked : geometryD7Chunk166.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk166_misc
    geometryD7Chunk166_vertices_all geometryD7Chunk166_planes_all geometryD7Chunk166_pairs_all geometryD7Chunk166_rows_all, rfl⟩

end Goldbach.DS6.Finite
