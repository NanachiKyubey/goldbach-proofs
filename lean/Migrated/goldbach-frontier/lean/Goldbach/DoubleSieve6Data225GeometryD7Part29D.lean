import Goldbach.DoubleSieve6Data225GeometryD7Part29DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part29DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk144 : List (ChamberPacket 6) := [geometryD7Chunk144Packet]

theorem geometryD7Chunk144_checked : geometryD7Chunk144.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk144_misc
    geometryD7Chunk144_vertices_all geometryD7Chunk144_planes_all geometryD7Chunk144_pairs_all geometryD7Chunk144_rows_all, rfl⟩

end Goldbach.DS6.Finite
