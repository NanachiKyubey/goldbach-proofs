import Goldbach.DoubleSieve6Data225GeometryD7Part16CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part16CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk078 : List (ChamberPacket 6) := [geometryD7Chunk078Packet]

theorem geometryD7Chunk078_checked : geometryD7Chunk078.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk078_misc
    geometryD7Chunk078_vertices_all geometryD7Chunk078_planes_all geometryD7Chunk078_pairs_all geometryD7Chunk078_rows_all, rfl⟩

end Goldbach.DS6.Finite
