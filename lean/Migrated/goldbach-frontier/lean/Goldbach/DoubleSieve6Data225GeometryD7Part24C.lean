import Goldbach.DoubleSieve6Data225GeometryD7Part24CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part24CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk118 : List (ChamberPacket 6) := [geometryD7Chunk118Packet]

theorem geometryD7Chunk118_checked : geometryD7Chunk118.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk118_misc
    geometryD7Chunk118_vertices_all geometryD7Chunk118_planes_all geometryD7Chunk118_pairs_all geometryD7Chunk118_rows_all, rfl⟩

end Goldbach.DS6.Finite
