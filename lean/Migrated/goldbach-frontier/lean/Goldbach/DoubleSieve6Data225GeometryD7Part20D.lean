import Goldbach.DoubleSieve6Data225GeometryD7Part20DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part20DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk100 : List (ChamberPacket 6) := [geometryD7Chunk100Packet]

theorem geometryD7Chunk100_checked : geometryD7Chunk100.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk100_misc
    geometryD7Chunk100_vertices_all geometryD7Chunk100_planes_all geometryD7Chunk100_pairs_all geometryD7Chunk100_rows_all, rfl⟩

end Goldbach.DS6.Finite
