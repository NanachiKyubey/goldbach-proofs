import Goldbach.DoubleSieve6Data225GeometryD6Part38BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part38BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk187 : List (ChamberPacket 5) := [geometryD6Chunk187Packet]

theorem geometryD6Chunk187_checked : geometryD6Chunk187.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk187_misc
    geometryD6Chunk187_vertices_all geometryD6Chunk187_planes_all geometryD6Chunk187_pairs_all geometryD6Chunk187_rows_all, rfl⟩

end Goldbach.DS6.Finite
