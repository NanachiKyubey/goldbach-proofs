import Goldbach.DoubleSieve6Data225GeometryD7Part35Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part35Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk171 : List (ChamberPacket 6) := [geometryD7Chunk171Packet]

theorem geometryD7Chunk171_checked : geometryD7Chunk171.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk171_misc
    geometryD7Chunk171_vertices_all geometryD7Chunk171_planes_all geometryD7Chunk171_pairs_all geometryD7Chunk171_rows_all, rfl⟩

end Goldbach.DS6.Finite
