import Goldbach.DoubleSieve6Data225GeometryD6Part56BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part56BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk279 : List (ChamberPacket 5) := [geometryD6Chunk279Packet]

theorem geometryD6Chunk279_checked : geometryD6Chunk279.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk279_misc
    geometryD6Chunk279_vertices_all geometryD6Chunk279_planes_all geometryD6Chunk279_pairs_all geometryD6Chunk279_rows_all, rfl⟩

end Goldbach.DS6.Finite
