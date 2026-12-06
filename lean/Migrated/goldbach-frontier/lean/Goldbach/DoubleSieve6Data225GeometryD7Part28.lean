import Goldbach.DoubleSieve6Data225GeometryD7Part28Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part28Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk136 : List (ChamberPacket 6) := [geometryD7Chunk136Packet]

theorem geometryD7Chunk136_checked : geometryD7Chunk136.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk136_misc
    geometryD7Chunk136_vertices_all geometryD7Chunk136_planes_all geometryD7Chunk136_pairs_all geometryD7Chunk136_rows_all, rfl⟩

end Goldbach.DS6.Finite
