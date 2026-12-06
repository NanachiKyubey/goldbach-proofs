import Goldbach.DoubleSieve6Data225GeometryD6Part40BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part40BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk197 : List (ChamberPacket 5) := [geometryD6Chunk197Packet]

theorem geometryD6Chunk197_checked : geometryD6Chunk197.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk197_misc
    geometryD6Chunk197_vertices_all geometryD6Chunk197_planes_all geometryD6Chunk197_pairs_all geometryD6Chunk197_rows_all, rfl⟩

end Goldbach.DS6.Finite
