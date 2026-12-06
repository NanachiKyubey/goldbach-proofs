import Goldbach.DoubleSieve6Data225GeometryD7Part17ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part17EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk085 : List (ChamberPacket 6) := [geometryD7Chunk085Packet]

theorem geometryD7Chunk085_checked : geometryD7Chunk085.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk085_misc
    geometryD7Chunk085_vertices_all geometryD7Chunk085_planes_all geometryD7Chunk085_pairs_all geometryD7Chunk085_rows_all, rfl⟩

end Goldbach.DS6.Finite
