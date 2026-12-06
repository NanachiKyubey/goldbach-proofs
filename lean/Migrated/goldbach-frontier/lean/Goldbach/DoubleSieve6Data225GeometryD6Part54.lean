import Goldbach.DoubleSieve6Data225GeometryD6Part54Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part54Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk266 : List (ChamberPacket 5) := [geometryD6Chunk266Packet]

theorem geometryD6Chunk266_checked : geometryD6Chunk266.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk266_misc
    geometryD6Chunk266_vertices_all geometryD6Chunk266_planes_all geometryD6Chunk266_pairs_all geometryD6Chunk266_rows_all, rfl⟩

end Goldbach.DS6.Finite
