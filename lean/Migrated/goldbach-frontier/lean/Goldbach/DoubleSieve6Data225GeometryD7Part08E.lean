import Goldbach.DoubleSieve6Data225GeometryD7Part08ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part08EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk040 : List (ChamberPacket 6) := [geometryD7Chunk040Packet]

theorem geometryD7Chunk040_checked : geometryD7Chunk040.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk040_misc
    geometryD7Chunk040_vertices_all geometryD7Chunk040_planes_all geometryD7Chunk040_pairs_all geometryD7Chunk040_rows_all, rfl⟩

end Goldbach.DS6.Finite
