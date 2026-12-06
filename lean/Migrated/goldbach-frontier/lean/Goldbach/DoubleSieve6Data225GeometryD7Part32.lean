import Goldbach.DoubleSieve6Data225GeometryD7Part32Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part32Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk156 : List (ChamberPacket 6) := [geometryD7Chunk156Packet]

theorem geometryD7Chunk156_checked : geometryD7Chunk156.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk156_misc
    geometryD7Chunk156_vertices_all geometryD7Chunk156_planes_all geometryD7Chunk156_pairs_all geometryD7Chunk156_rows_all, rfl⟩

end Goldbach.DS6.Finite
