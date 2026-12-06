import Goldbach.DoubleSieve6Data225GeometryD6Part35Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part35Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk171 : List (ChamberPacket 5) := [geometryD6Chunk171Packet]

theorem geometryD6Chunk171_checked : geometryD6Chunk171.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk171_misc
    geometryD6Chunk171_vertices_all geometryD6Chunk171_planes_all geometryD6Chunk171_pairs_all geometryD6Chunk171_rows_all, rfl⟩

end Goldbach.DS6.Finite
