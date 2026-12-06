import Goldbach.DoubleSieve6Data225GeometryD7Part15Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part15Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk071 : List (ChamberPacket 6) := [geometryD7Chunk071Packet]

theorem geometryD7Chunk071_checked : geometryD7Chunk071.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk071_misc
    geometryD7Chunk071_vertices_all geometryD7Chunk071_planes_all geometryD7Chunk071_pairs_all geometryD7Chunk071_rows_all, rfl⟩

end Goldbach.DS6.Finite
