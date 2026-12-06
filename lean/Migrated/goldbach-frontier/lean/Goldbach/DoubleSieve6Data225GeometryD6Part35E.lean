import Goldbach.DoubleSieve6Data225GeometryD6Part35ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part35EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk175 : List (ChamberPacket 5) := [geometryD6Chunk175Packet]

theorem geometryD6Chunk175_checked : geometryD6Chunk175.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk175_misc
    geometryD6Chunk175_vertices_all geometryD6Chunk175_planes_all geometryD6Chunk175_pairs_all geometryD6Chunk175_rows_all, rfl⟩

end Goldbach.DS6.Finite
