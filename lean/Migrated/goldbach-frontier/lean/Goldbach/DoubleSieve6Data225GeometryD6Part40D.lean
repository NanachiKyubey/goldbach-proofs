import Goldbach.DoubleSieve6Data225GeometryD6Part40DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part40DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk199 : List (ChamberPacket 5) := [geometryD6Chunk199Packet]

theorem geometryD6Chunk199_checked : geometryD6Chunk199.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk199_misc
    geometryD6Chunk199_vertices_all geometryD6Chunk199_planes_all geometryD6Chunk199_pairs_all geometryD6Chunk199_rows_all, rfl⟩

end Goldbach.DS6.Finite
