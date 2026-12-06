import Goldbach.DoubleSieve6Data225GeometryD7Part21BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part21BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk102 : List (ChamberPacket 6) := [geometryD7Chunk102Packet]

theorem geometryD7Chunk102_checked : geometryD7Chunk102.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk102_misc
    geometryD7Chunk102_vertices_all geometryD7Chunk102_planes_all geometryD7Chunk102_pairs_all geometryD7Chunk102_rows_all, rfl⟩

end Goldbach.DS6.Finite
