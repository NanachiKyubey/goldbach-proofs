import Goldbach.DoubleSieve6Data225GeometryD7Part35CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part35CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk173 : List (ChamberPacket 6) := [geometryD7Chunk173Packet]

theorem geometryD7Chunk173_checked : geometryD7Chunk173.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk173_misc
    geometryD7Chunk173_vertices_all geometryD7Chunk173_planes_all geometryD7Chunk173_pairs_all geometryD7Chunk173_rows_all, rfl⟩

end Goldbach.DS6.Finite
