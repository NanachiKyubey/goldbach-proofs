import Goldbach.DoubleSieve6Data225GeometryD6Part39BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part39BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk192 : List (ChamberPacket 5) := [geometryD6Chunk192Packet]

theorem geometryD6Chunk192_checked : geometryD6Chunk192.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk192_misc
    geometryD6Chunk192_vertices_all geometryD6Chunk192_planes_all geometryD6Chunk192_pairs_all geometryD6Chunk192_rows_all, rfl⟩

end Goldbach.DS6.Finite
