import Goldbach.DoubleSieve6Data225GeometryD6Part18CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part18CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk090 : List (ChamberPacket 5) := [geometryD6Chunk090Packet]

theorem geometryD6Chunk090_checked : geometryD6Chunk090.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk090_misc
    geometryD6Chunk090_vertices_all geometryD6Chunk090_planes_all geometryD6Chunk090_pairs_all geometryD6Chunk090_rows_all, rfl⟩

end Goldbach.DS6.Finite
