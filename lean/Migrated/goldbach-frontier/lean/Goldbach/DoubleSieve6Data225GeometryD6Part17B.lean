import Goldbach.DoubleSieve6Data225GeometryD6Part17BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part17BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk082 : List (ChamberPacket 5) := [geometryD6Chunk082Packet]

theorem geometryD6Chunk082_checked : geometryD6Chunk082.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk082_misc
    geometryD6Chunk082_vertices_all geometryD6Chunk082_planes_all geometryD6Chunk082_pairs_all geometryD6Chunk082_rows_all, rfl⟩

end Goldbach.DS6.Finite
