import Goldbach.DoubleSieve6Data225GeometryD6Part40Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part40Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk196 : List (ChamberPacket 5) := [geometryD6Chunk196Packet]

theorem geometryD6Chunk196_checked : geometryD6Chunk196.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk196_misc
    geometryD6Chunk196_vertices_all geometryD6Chunk196_planes_all geometryD6Chunk196_pairs_all geometryD6Chunk196_rows_all, rfl⟩

end Goldbach.DS6.Finite
