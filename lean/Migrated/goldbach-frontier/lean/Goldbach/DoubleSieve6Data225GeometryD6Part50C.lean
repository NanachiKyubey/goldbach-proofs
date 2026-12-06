import Goldbach.DoubleSieve6Data225GeometryD6Part50CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part50CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk250 : List (ChamberPacket 5) := [geometryD6Chunk250Packet]

theorem geometryD6Chunk250_checked : geometryD6Chunk250.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk250_misc
    geometryD6Chunk250_vertices_all geometryD6Chunk250_planes_all geometryD6Chunk250_pairs_all geometryD6Chunk250_rows_all, rfl⟩

end Goldbach.DS6.Finite
