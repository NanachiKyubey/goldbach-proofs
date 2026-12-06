import Goldbach.DoubleSieve6Data225GeometryD6Part37DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part37DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk184 : List (ChamberPacket 5) := [geometryD6Chunk184Packet]

theorem geometryD6Chunk184_checked : geometryD6Chunk184.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk184_misc
    geometryD6Chunk184_vertices_all geometryD6Chunk184_planes_all geometryD6Chunk184_pairs_all geometryD6Chunk184_rows_all, rfl⟩

end Goldbach.DS6.Finite
