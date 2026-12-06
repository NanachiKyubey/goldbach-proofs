import Goldbach.DoubleSieve6Data225GeometryD7Part18DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part18DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk089 : List (ChamberPacket 6) := [geometryD7Chunk089Packet]

theorem geometryD7Chunk089_checked : geometryD7Chunk089.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk089_misc
    geometryD7Chunk089_vertices_all geometryD7Chunk089_planes_all geometryD7Chunk089_pairs_all geometryD7Chunk089_rows_all, rfl⟩

end Goldbach.DS6.Finite
