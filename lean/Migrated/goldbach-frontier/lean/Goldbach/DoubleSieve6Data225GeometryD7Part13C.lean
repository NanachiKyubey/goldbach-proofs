import Goldbach.DoubleSieve6Data225GeometryD7Part13CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part13CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk064 : List (ChamberPacket 6) := [geometryD7Chunk064Packet]

theorem geometryD7Chunk064_checked : geometryD7Chunk064.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk064_misc
    geometryD7Chunk064_vertices_all geometryD7Chunk064_planes_all geometryD7Chunk064_pairs_all geometryD7Chunk064_rows_all, rfl⟩

end Goldbach.DS6.Finite
