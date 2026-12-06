import Goldbach.DoubleSieve6Data225GeometryD6Part35CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part35CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk173 : List (ChamberPacket 5) := [geometryD6Chunk173Packet]

theorem geometryD6Chunk173_checked : geometryD6Chunk173.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk173_misc
    geometryD6Chunk173_vertices_all geometryD6Chunk173_planes_all geometryD6Chunk173_pairs_all geometryD6Chunk173_rows_all, rfl⟩

end Goldbach.DS6.Finite
