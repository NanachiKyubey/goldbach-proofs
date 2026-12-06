import Goldbach.DoubleSieve6Data225GeometryD7Part12ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part12EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk060 : List (ChamberPacket 6) := [geometryD7Chunk060Packet]

theorem geometryD7Chunk060_checked : geometryD7Chunk060.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk060_misc
    geometryD7Chunk060_vertices_all geometryD7Chunk060_planes_all geometryD7Chunk060_pairs_all geometryD7Chunk060_rows_all, rfl⟩

end Goldbach.DS6.Finite
