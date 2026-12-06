import Goldbach.DoubleSieve6Data225GeometryD7Part14Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part14Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk066 : List (ChamberPacket 6) := [geometryD7Chunk066Packet]

theorem geometryD7Chunk066_checked : geometryD7Chunk066.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk066_misc
    geometryD7Chunk066_vertices_all geometryD7Chunk066_planes_all geometryD7Chunk066_pairs_all geometryD7Chunk066_rows_all, rfl⟩

end Goldbach.DS6.Finite
