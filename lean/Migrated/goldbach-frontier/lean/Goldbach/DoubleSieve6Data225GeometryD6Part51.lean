import Goldbach.DoubleSieve6Data225GeometryD6Part51Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part51Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk251 : List (ChamberPacket 5) := [geometryD6Chunk251Packet]

theorem geometryD6Chunk251_checked : geometryD6Chunk251.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk251_misc
    geometryD6Chunk251_vertices_all geometryD6Chunk251_planes_all geometryD6Chunk251_pairs_all geometryD6Chunk251_rows_all, rfl⟩

end Goldbach.DS6.Finite
