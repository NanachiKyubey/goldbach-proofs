import Goldbach.DoubleSieve6Data225GeometryD6Part15BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part15BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk072 : List (ChamberPacket 5) := [geometryD6Chunk072Packet]

theorem geometryD6Chunk072_checked : geometryD6Chunk072.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk072_misc
    geometryD6Chunk072_vertices_all geometryD6Chunk072_planes_all geometryD6Chunk072_pairs_all geometryD6Chunk072_rows_all, rfl⟩

end Goldbach.DS6.Finite
