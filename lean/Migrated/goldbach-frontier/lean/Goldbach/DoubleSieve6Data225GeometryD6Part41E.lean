import Goldbach.DoubleSieve6Data225GeometryD6Part41ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part41EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk205 : List (ChamberPacket 5) := [geometryD6Chunk205Packet]

theorem geometryD6Chunk205_checked : geometryD6Chunk205.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk205_misc
    geometryD6Chunk205_vertices_all geometryD6Chunk205_planes_all geometryD6Chunk205_pairs_all geometryD6Chunk205_rows_all, rfl⟩

end Goldbach.DS6.Finite
