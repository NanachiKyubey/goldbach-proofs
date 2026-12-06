import Goldbach.DoubleSieve6Data225GeometryD7Part06CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part06CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk028 : List (ChamberPacket 6) := [geometryD7Chunk028Packet]

theorem geometryD7Chunk028_checked : geometryD7Chunk028.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk028_misc
    geometryD7Chunk028_vertices_all geometryD7Chunk028_planes_all geometryD7Chunk028_pairs_all geometryD7Chunk028_rows_all, rfl⟩

end Goldbach.DS6.Finite
