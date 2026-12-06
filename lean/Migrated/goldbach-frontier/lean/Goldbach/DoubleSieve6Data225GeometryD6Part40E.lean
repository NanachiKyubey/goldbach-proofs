import Goldbach.DoubleSieve6Data225GeometryD6Part40ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part40EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk200 : List (ChamberPacket 5) := [geometryD6Chunk200Packet]

theorem geometryD6Chunk200_checked : geometryD6Chunk200.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk200_misc
    geometryD6Chunk200_vertices_all geometryD6Chunk200_planes_all geometryD6Chunk200_pairs_all geometryD6Chunk200_rows_all, rfl⟩

end Goldbach.DS6.Finite
