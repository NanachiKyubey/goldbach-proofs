import Goldbach.DoubleSieve6Data225GeometryD7Part11CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part11CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk053 : List (ChamberPacket 6) := [geometryD7Chunk053Packet]

theorem geometryD7Chunk053_checked : geometryD7Chunk053.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk053_misc
    geometryD7Chunk053_vertices_all geometryD7Chunk053_planes_all geometryD7Chunk053_pairs_all geometryD7Chunk053_rows_all, rfl⟩

end Goldbach.DS6.Finite
