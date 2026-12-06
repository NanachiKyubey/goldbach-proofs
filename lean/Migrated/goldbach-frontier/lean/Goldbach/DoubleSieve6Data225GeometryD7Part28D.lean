import Goldbach.DoubleSieve6Data225GeometryD7Part28DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part28DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk139 : List (ChamberPacket 6) := [geometryD7Chunk139Packet]

theorem geometryD7Chunk139_checked : geometryD7Chunk139.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk139_misc
    geometryD7Chunk139_vertices_all geometryD7Chunk139_planes_all geometryD7Chunk139_pairs_all geometryD7Chunk139_rows_all, rfl⟩

end Goldbach.DS6.Finite
