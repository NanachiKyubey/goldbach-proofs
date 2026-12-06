import Goldbach.DoubleSieve6Data225GeometryD7Part40Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part40Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk196 : List (ChamberPacket 6) := [geometryD7Chunk196Packet]

theorem geometryD7Chunk196_checked : geometryD7Chunk196.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk196_misc
    geometryD7Chunk196_vertices_all geometryD7Chunk196_planes_all geometryD7Chunk196_pairs_all geometryD7Chunk196_rows_all, rfl⟩

end Goldbach.DS6.Finite
